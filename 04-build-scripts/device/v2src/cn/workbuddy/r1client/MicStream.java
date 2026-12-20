package cn.workbuddy.r1client;

import android.content.Context;
import android.util.Log;

import java.io.File;
import java.net.DatagramPacket;
import java.net.DatagramSocket;
import java.net.InetAddress;
import java.util.concurrent.ArrayBlockingQueue;

/**
 * 麦克风 WiFi 串流（fork 新增）：把 AudioCapture 的 16k mono PCM16 帧
 * 经局域网 UDP 广播出去，电脑端接收程序喂虚拟声卡当麦克风用。
 * 报文 = 4 字节大端序号 + PCM 数据（1920B/帧，60ms）。
 * 开关：files/micstream_on 旗标持久化，WebConsole op=micstream 切换。
 * 默认关；关着时 offer() 只做一次 volatile 判断，零开销。
 */
public final class MicStream {

    private static final String TAG = "R1CLIENT";
    public static final int PORT = 8899;

    private static volatile boolean enabled = false;
    private static volatile File flagFile = null;
    private static final ArrayBlockingQueue<byte[]> QUEUE = new ArrayBlockingQueue<byte[]>(32);
    private static Thread sender = null;
    private static volatile long sentFrames = 0;

    private MicStream() {
    }

    public static void init(Context app) {
        try {
            flagFile = new File(app.getFilesDir(), "micstream_on");
            if (flagFile.exists()) {
                setEnabled(true, false);
            }
        } catch (Throwable t) {
            Log.e(TAG, "MicStream init failed", t);
        }
    }

    public static boolean isEnabled() {
        return enabled;
    }

    public static synchronized String setEnabled(boolean on, boolean persist) {
        if (on == enabled) {
            return on ? "麦克风串流已开 (UDP 广播 :" + PORT + ")" : "麦克风串流已关";
        }
        enabled = on;
        if (persist && flagFile != null) {
            try {
                if (on) {
                    if (!flagFile.exists()) flagFile.createNewFile();
                } else {
                    flagFile.delete();
                }
            } catch (Throwable ignored) {
            }
        }
        if (on) {
            QUEUE.clear();
            sender = new Thread(new Runnable() {
                public void run() {
                    sendLoop();
                }
            }, "micstream-send");
            sender.setDaemon(true);
            sender.start();
            Log.i(TAG, "MicStream ON, UDP broadcast :" + PORT);
            return "麦克风串流已开 (UDP 广播 :" + PORT + ", 16k mono PCM16)";
        }
        Log.i(TAG, "MicStream OFF, sent=" + sentFrames);
        return "麦克风串流已关 (共发 " + sentFrames + " 帧)";
    }

    /** AudioCapture 读线程调用：非阻塞，队列满直接丢帧，绝不拖慢采集。 */
    public static void offer(byte[] mono, int len) {
        if (!enabled) return;
        byte[] copy = new byte[len];
        System.arraycopy(mono, 0, copy, 0, len);
        QUEUE.offer(copy);
    }

    private static void sendLoop() {
        DatagramSocket sock = null;
        try {
            sock = new DatagramSocket();
            sock.setBroadcast(true);
            InetAddress dst = InetAddress.getByName("255.255.255.255");
            int seq = 0;
            while (enabled) {
                byte[] frame = QUEUE.poll(500, java.util.concurrent.TimeUnit.MILLISECONDS);
                if (frame == null) continue;
                byte[] pkt = new byte[4 + frame.length];
                pkt[0] = (byte) (seq >>> 24);
                pkt[1] = (byte) (seq >>> 16);
                pkt[2] = (byte) (seq >>> 8);
                pkt[3] = (byte) seq;
                seq++;
                System.arraycopy(frame, 0, pkt, 4, frame.length);
                sock.send(new DatagramPacket(pkt, pkt.length, dst, PORT));
                sentFrames++;
            }
        } catch (Throwable t) {
            Log.e(TAG, "MicStream sendLoop died", t);
            enabled = false;
        } finally {
            if (sock != null) sock.close();
        }
    }
}
