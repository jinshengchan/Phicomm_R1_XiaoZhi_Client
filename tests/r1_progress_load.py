"""Offline JVM regression for the progress worker and the player's existing queue window.
Run: python3 tests/r1_progress_load.py   (JDK 11+). No device, network or Android SDK.
Optional --baseline <git-ref> reports the same scenarios with the unmodified sources.
"""
import argparse
from pathlib import Path
import subprocess as sp
import tempfile
import shutil

ROOT = Path(__file__).resolve().parents[1]
DEV = '04-build-scripts/device/v2src/cn/workbuddy/r1client/'
PL = '04-build-scripts/player/plsrc/cn/workbuddy/r1web/'
opts = argparse.ArgumentParser()
opts.add_argument('--baseline')
base = opts.parse_args().baseline

def source(name):
    if base:
        return sp.check_output(['git', '-C', str(ROOT), 'show', base+':'+name], text=True)
    return (ROOT/name).read_text(encoding='utf-8')

def method(src, signature):
    i = src.index('    '+signature)
    return src[i:src.index('\n    }', i)+6]+'\n'

bridge = source(DEV+'PlayerBridge.java')
pctl = source(PL+'PCtl.java')
web = source(PL+'WebSrv.java')
prog = source(DEV+'ProgProgress.java')
# In older players the route never checked the query. In both versions the
# same public path still goes to the ordinary status unless explicitly opted in.
assert 'if (path.equals("/api/status"))' in web
if not base:
    assert 'json(os, progressStatus("1".equals(q.get("progress"))));' in web
# Drive the existing worker entry point with a fake monotonic clock. Only thread/time
# primitives are substituted; production polling, tick(), retry and finalization run.
prog = prog.replace('Thread.sleep(10000)', 'Test.elapse(0)').replace('Thread.sleep(', 'Test.elapse(')
prog = prog.replace('System.currentTimeMillis()', 'Test.now').replace('android.os.SystemClock.elapsedRealtime()', 'Test.now')
assert prog.count('while (true)') == 1 and prog.count('t.start();') == 1
prog = prog.replace('while (true)', 'while (Test.now < Test.end)').replace('t.start();', 't.run();')

def run_java(root, mode):
    sp.run(['java','-cp',str(root),'cn.workbuddy.r1client.Test',mode,'base' if base else 'new'],check=True)

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    def put(path, txt):
        path = root/path
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text(txt,encoding='utf-8')
    pkg = 'package cn.workbuddy.r1client;\n'
    put('ProgProgress.java',prog)
    put('android/util/Log.java','package android.util; public class Log { public static int i(String a,String b){return 0;} public static int w(String a,String b){return 0;} }')
    # Count actual JSON rows allocated by the production queue serializer. No real track data.
    put('org/json/JSONObject.java', '''package org.json; import java.util.*; public class JSONObject extends LinkedHashMap<String,Object>{
        public static int created; public JSONObject(){created++;} public JSONObject(String v){this(); if (v.startsWith("{") && v.contains("stale")) {JSONObject m=new JSONObject();m.put("stale",true);put("music",m);} else putAll(cn.workbuddy.r1client.Test.payload);}
        public JSONObject optJSONObject(String k){return (JSONObject)get(k);}
        public int optInt(String k,int v){return containsKey(k)?((Number)get(k)).intValue():v;}
        public long optLong(String k,long v){return containsKey(k)?((Number)get(k)).longValue():v;}
        public String optString(String k,String v){return containsKey(k)?(String)get(k):v;}
        public boolean optBoolean(String k,boolean v){return containsKey(k)?(Boolean)get(k):v;}
        public JSONArray optJSONArray(String k){return (JSONArray)get(k);} }''')
    put('org/json/JSONArray.java','''package org.json; public class JSONArray extends java.util.ArrayList<JSONObject> {
        public int length(){return size();} public void put(JSONObject o){add(o);} public JSONObject optJSONObject(int n){return get(n);} }''')
    put('PCtl.java',pkg+'''import java.util.*; import org.json.*; class PCtl {
        static int curIdx; static long queueTs; static List<PlaySong> queue=new ArrayList<PlaySong>();
        static boolean active(){if(Test.mode.equals("short"))return Test.now>=Test.begin+31000 && Test.now<Test.begin+33500;return !(Test.mode.equals("idle")||Test.mode.equals("unavailable")||(Test.mode.equals("wake")&&Test.now<Test.begin+31000));}
        static PlaySong song(){return active()&&!Test.mode.equals("transition")?new PlaySong(0):null;} static boolean playingUi(){return active()&&!Test.mode.equals("pause");}
        static void samplePos(){++Test.samples;} static String phase(){return playingUi()?"playing":"idle";} static void syncCur(){} static String nz(String s){return s==null?"":s;}
        static String favPendingKey(String s){return null;} static String[] progPendingKey(String s){return null;}
        static String[] favReal(String k){return null;} static boolean favFailed(String k){return false;}
        static boolean progFailed(String a,String b){return false;} static int favFailN(String k){return 0;}
        static int progFailN(String a,String b){return 0;}
    '''+method(pctl,'public static synchronized JSONObject queueJson(')+(method(pctl,'public static synchronized boolean emptyIdleForProgress(') if not base else '')+'}')
    put('WebSrv.java',pkg+'''import org.json.*;class WebSrv {
        static Object statusJson(){++Test.heavy; JSONObject m=new JSONObject();m.put("stale",!PCtl.active());m.put("curTitle","track");m.put("curId","id");m.put("playing",PCtl.playingUi());m.put("posMs",51000);
            Test.payload=new JSONObject();Test.payload.put("music",m);return "fixture";}'''
        +(method(web,'static String progressStatus(') if not base else 'static String progressStatus(boolean q){return statusJson().toString();}')+'}')
    put('Stubs.java',pkg+'''class PlaySong {
        final int i; PlaySong(int n){i=n;} String getTitle(){return "book 第"+(i+1)+"集";}
        String getArtist(){return "";} String getItemId(){return "abl_book_"+(i+1);} String getUrl(){return "/m/"+i;}
        String getAlbum(){return "book";} }
    class Prog {static boolean setProgress(String a,int b,int c){return true;}}
    class SessionLog {static void i(String s){}}
    class Boot {static void log(String s){}}
    ''')
    # Actual readers select their own request URL. Loop that URL into queueJson(limit)
    # the same way /api/queue does (the public full-list API is deliberately unchanged).
    put('PlayerBridge.java',pkg+'''import org.json.*; import android.util.Log;
        class PlayerBridge {
        static String TAG="Test"; static JSONObject payload;
        static String httpGet(String url,int timeout,int cap,int deadline){
            if(url.startsWith("http://127.0.0.1:8080/api/status")){
                ++Test.probes; if("unavailable".equals(Test.mode))return null;
                return WebSrv.progressStatus(url.endsWith("?progress=1"));}
            Test.check(url.startsWith("http://127.0.0.1:8080/api/queue"),url);
            if("unavailable".equals(Test.mode)) return null;
            int i=url.indexOf("?limit="); int lim=i<0?0:Integer.parseInt(url.substring(i+7));
            Test.payload=PCtl.queueJson(lim); Test.rows+=Test.payload.optJSONArray("list").length();return "fixture";}
        static String queueItemBook(JSONObject it,String id,String url){return it.optString("album","");}
        static boolean abLikely(String t){return t.startsWith("book");} static int abEpNo(String t){return 0;}
        static String[] testBook(){return liveNowRow();}
        static String[] liveListenNow(){++Test.ticks;
            if("book".equals(Test.mode)||("short".equals(Test.mode)&&PCtl.active())||("wake".equals(Test.mode)&&Test.now>=Test.begin+31000)||"pause".equals(Test.mode)||
               ("settle".equals(Test.mode)&&Test.now>=Test.begin+4000)) return new String[]{"book","1"};
            return null;}
        static String[] liveProgNow(){return null;} static int playerPosSec(){return 51;}
        static JSONObject playerMusic(){JSONObject v=new JSONObject(); v.put("playing",!"pause".equals(Test.mode)); v.put("posMs",51000);return v;}
        static void noteListenPos(String b,int ep,int pos){if(Test.saved++==0)Test.firstSave=Test.now;}
        static String mac12(){return "";} static String nasBase(){return "";}
    '''+method(bridge,'public static String playerFingerprint(')+method(bridge,'private static JSONObject playerLiveQueue(')+method(bridge,'private static String[] liveNowRow(')+method(bridge,'public static String liveRadioNow(')+'}')
    put('Test.java',pkg+'''import org.json.*;
    public class Test {
        public static JSONObject payload; static int rows,probes,ticks,saved,samples,heavy; static long firstSave;
        static long begin=100000,now=begin,end=begin+120000; static String mode;
        static void elapse(long n){now+=n;} static void check(boolean ok,String s){if(!ok)throw new AssertionError(s);}
        public static void main(String[] a){
            mode=a[0];boolean baseline=a[1].equals("base");
            if(mode.equals("queue")){
                int n=3374;for(int i=0;i<n;i++)PCtl.queue.add(new PlaySong(i));
                for(int i:new int[]{0,n/2,n-1}){PCtl.curIdx=i;rows=0;
                    String[] r=PlayerBridge.testBook(); check(r!=null && Integer.parseInt(r[1])==i+1,"book "+i);
                    check(PlayerBridge.liveRadioNow()==null,"book became radio");
                    check(rows==(baseline?2*n:2),"unexpected number of serialized rows "+rows);}
                System.out.println("book+radio lookup (3374 entries): "+rows+" JSON rows per two calls");
                PCtl.curIdx=n-1; PCtl.queue.set(n-1,new PlaySong(0){
                    String getTitle(){return "station";} String getUrl(){return "https://fixture.invalid/live";}
                    String getItemId(){return "local_1";}});
                check(PlayerBridge.testBook()==null,"radio became book");check("station".equals(PlayerBridge.liveRadioNow()),"radio lost");
                PCtl.curIdx=-1; check(PlayerBridge.testBook()==null && PlayerBridge.liveRadioNow()==null,"unknown index");
                PCtl.queue.clear();check(PlayerBridge.testBook()==null && PlayerBridge.liveRadioNow()==null,"empty queue");return;}
            if("idle".equals(mode)){
                check("fixture".equals(WebSrv.progressStatus(false)),"dashboard received abbreviated reply"); heavy=0;
                PCtl.queue.add(new PlaySong(0));check("fixture".equals(WebSrv.progressStatus(true)),"queued track got empty result");
                PCtl.queue.clear();heavy=0;
            }
            ProgProgress.start();System.out.printf("%-12s probes=%d dashboard_builds=%d full_checks=%d saves=%d start_delay=%d%n",
                mode,probes,heavy,ticks,saved,saved>0?firstSave-begin:-1);
            if(mode.equals("idle")||mode.equals("unavailable")){check(saved==0 && probes==60 && ticks==8 && heavy==((baseline && mode.equals("idle"))?60:0),"idle/no player");}
            if(mode.equals("music")){check(saved==0 && probes==60 && ticks==60 && heavy==60,"music classification retries");}
            if(mode.equals("book")){check(firstSave==begin && probes==60 && ticks==8,"book cadence");}
            if(mode.equals("settle")){check(firstSave==begin+4000,"metadata settling");}
            if(mode.equals("transition")){check(heavy==60,"active engine received stale shortcut");}
            if(mode.equals("wake")||mode.equals("short")){check(firstSave==begin+32000,"late recovery");}
            if(mode.equals("pause")){check(saved==0,"paused book overwrote position");}
        }}
    ''')
    compiler = [shutil.which('javac')] if shutil.which('javac') else ['java','-m','jdk.compiler/com.sun.tools.javac.Main']
    sp.run(compiler+['-encoding','UTF-8','-d',str(root)]+[str(x) for x in root.rglob('*.java')],check=True)
    for mode in ['queue','idle','unavailable','music','book','settle','wake','short','pause','transition']:
        run_java(root, mode)
