"""Run TtsPlayer's production lifecycle with in-memory AudioTrack on JDK 11+.
python3 tests/r1_tts_resource.py [--baseline 965feee]
"""
import argparse
from pathlib import Path
import shutil
import subprocess as sp
import tempfile

p = argparse.ArgumentParser()
p.add_argument('--baseline')
baseline = p.parse_args().baseline
root = Path(__file__).resolve().parents[1]
f = '04-build-scripts/device/v2src/cn/workbuddy/r1client/TtsPlayer.java'
source = sp.check_output(['git', '-C', str(root), 'show', baseline+':'+f],
                         text=True) if baseline else (root/f).read_text(encoding='utf-8')
pkg = 'package cn.workbuddy.r1client;\n'
with tempfile.TemporaryDirectory() as tmp:
    d = Path(tmp)
    def put(name, text):
        f = d/name
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(text, encoding='utf-8')
    put('TtsPlayer.java', source)
    put('Stubs.java', pkg+'''
        class AudioCapture { static final int SAMPLE_RATE=16000; }
        class SessionLog { static void i(String s){} }
        class MusicResume { static void onTtsAudioStart(){} }
    ''')
    put('android/util/Log.java', '''package android.util; public class Log{
        public static int i(String x,String y){return 0;}
        public static int e(String x,String y){return 0;}
        public static int e(String x,String y,Throwable t){return 0;}
        public static int w(String x,String y,Throwable t){return 0;}
    }''')
    put('android/media/AudioManager.java', 'package android.media; public class AudioManager {public static final int STREAM_MUSIC=3;}')
    put('android/media/AudioFormat.java', 'package android.media; public class AudioFormat {public static final int CHANNEL_OUT_MONO=4, ENCODING_PCM_16BIT=2;}')
    put('android/media/AudioTrack.java', '''package android.media; import java.util.*;
        public class AudioTrack {
            public static final int MODE_STREAM=1,STATE_INITIALIZED=1;
            private static final Set<byte[]> zero=Collections.newSetFromMap(new IdentityHashMap<byte[],Boolean>());
            private static int real=0, silent=0, release=0, flush=0;
            public AudioTrack(int a,int rate,int channels,int d,int e,int f){
                if(rate!=16000||channels!=4)throw new AssertionError("audio config changed");}
            public int getState(){return STATE_INITIALIZED;}public void play(){}public void pause(){}
            public void stop(){}public void flush(){synchronized(AudioTrack.class){flush++;}}
            public void release(){synchronized(AudioTrack.class){release++;}}
            public static synchronized int real(){return real;} public static synchronized int silent(){return silent;}
            public static synchronized int[] silenceStats(){return new int[]{silent,zero.size()};}
            public static synchronized int released(){return release;} public static synchronized int flushed(){return flush;}
            public int write(byte[] b,int off,int len){
                synchronized(AudioTrack.class){
                    boolean allZero=true;
                    for(int i=off;i<off+len;i++)if(b[i]!=0){allZero=false;break;}
                    if(allZero){if(len!=1920||off!=0)throw new AssertionError("wrong silence length");zero.add(b);silent++;}
                    else {if(len!=1920&&len!=5760)throw new AssertionError("real PCM length");real++;}
                }
                return len;
            }
        }
    ''')
    put('TtsResourceTest.java', pkg+'''
        import java.lang.management.*;
        import java.lang.reflect.*;
        import java.util.function.BooleanSupplier;
        import android.media.AudioTrack;
        public class TtsResourceTest {
            static final long NS=1_000_000;
            static void check(boolean b,String s){if(!b)throw new AssertionError(s);}
            static void await(BooleanSupplier b,String s)throws Exception{
                long end=System.nanoTime()+1600*NS;
                while(!b.getAsBoolean()&&System.nanoTime()<end)Thread.sleep(3);
                check(b.getAsBoolean(),s);
            }
            static Thread worker(TtsPlayer p)throws Exception{
                Field f=TtsPlayer.class.getDeclaredField("player");f.setAccessible(true);return (Thread)f.get(p);}
            static void push(TtsPlayer p,int len){byte[] b=new byte[len]; b[0]=1;p.push(b);}
            public static void main(String[] a)throws Exception {
                boolean baseline=a[0].equals("base");
                check(TtsPlayer.holdSilenceMs==4000,"default silence hold changed");
                final TtsPlayer t=new TtsPlayer(); t.start();
                Thread th=worker(t);
                try {
                    await(()->th.getState()==(baseline?Thread.State.TIMED_WAITING:Thread.State.WAITING),"empty wait state");
                    ThreadMXBean mx=ManagementFactory.getThreadMXBean();
                    long count=mx.getThreadInfo(th.getId()).getWaitedCount();
                    Thread.sleep(1120);
                    long waits=mx.getThreadInfo(th.getId()).getWaitedCount()-count;
                    check(baseline?waits>=4:waits==0,"unexpected idle waits "+waits);
                    check(AudioTrack.real()==0&&AudioTrack.silent()==0,"idle emitted PCM");
                    t.onTtsStart();
                    t.onTtsEnd();     // No PCM from the server: do not busy-spin or submit silence.
                    await(()->th.getState()==(baseline?Thread.State.TIMED_WAITING:Thread.State.WAITING),"end/start reset while waiting");
                    check(AudioTrack.real()==0&&AudioTrack.silent()==0,"empty utterance generated audio");
                    t.onTtsStart();   // Next utterance still has to wake from the same wait.
                    push(t,1920);push(t,1920);Thread.sleep(100);
                    check(AudioTrack.real()==0&&AudioTrack.silent()==0,"less than 180ms played");
                    long fire=System.nanoTime();
                    push(t,1920);
                    await(()->AudioTrack.real()==3,"notification/three frames after watermark");
                    long wakeMs=(System.nanoTime()-fire)/NS;
                    await(()->AudioTrack.silent()>=5,"short starvation no longer filled");
                    int[] stats=AudioTrack.silenceStats();
                    int blocks=stats[0], unique=stats[1];
                    check(baseline?unique==blocks:unique==1,"silence allocations "+unique+" across "+blocks);
                    t.abort();await(()->AudioTrack.flushed()==1,"abort did not flush");
                    t.onTtsStart();push(t,5760);
                    await(()->AudioTrack.real()==4,"no playback after interruption");
                    System.out.printf("idle waits in 1120ms=%d; %d silence writes, %d distinct blocks; resume after threshold=%dms%n",waits,blocks,unique,wakeMs);
                } finally { t.stop(); }
                check(!th.isAlive() && AudioTrack.released()==1,"worker or resource leak on release");
                for(int i=0;i<12;i++){
                    // Test the producer's immediate-before and immediate-after wait case:
                    // half supply audio before the empty worker can enter its wait.
                    TtsPlayer p=new TtsPlayer();
                    int expected=AudioTrack.real()+1;
                    if((i&1)==0)push(p,5760);
                    p.start();
                    Thread w=worker(p);
                    try {
                        if((i&1)!=0){
                            await(()->w.getState()==(baseline?Thread.State.TIMED_WAITING:Thread.State.WAITING),"did not enter empty wait");
                            push(p,5760);
                        }
                        await(()->AudioTrack.real()>=expected,"lost frame notification at start "+i);
                    } finally {p.stop();}
                    check(!w.isAlive(),"did not stop "+i);
                }
                TtsPlayer idle=new TtsPlayer(); idle.start();
                Thread wi=worker(idle);
                await(()->wi.getState()==(baseline?Thread.State.TIMED_WAITING:Thread.State.WAITING),"did not enter idle");
                idle.stop();
                check(!wi.isAlive() && AudioTrack.released()==14,"stop must wake empty worker and release every track");
                System.out.println("watermark, zero PCM payload, empty end/reset, abort/restart, 12 startup races, and idle shutdown passed");
            }
        }
    ''')
    javac = [shutil.which('javac')] if shutil.which('javac') else ['java','-m','jdk.compiler/com.sun.tools.javac.Main']
    sp.run(javac+['-encoding','UTF-8','-d',str(d)]+[str(x) for x in d.rglob('*.java')], check=True)
    sp.run(['java','-cp',str(d),'cn.workbuddy.r1client.TtsResourceTest',
            'base' if baseline else 'new'], check=True)
