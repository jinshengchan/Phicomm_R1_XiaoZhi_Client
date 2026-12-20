#!/usr/bin/env python3
"""R1 麦克风串流接收端（Windows 电脑用）。

音箱端开串流后（控制台 http://<音箱IP>:8088/api/act?op=micstream&on=1），
本程序收 UDP 广播 8899 的 16k mono PCM16，喂给 VB-CABLE 虚拟声卡，
微信/腾讯会议里把麦克风选成 "CABLE Output" 即可。

准备：
  1. 装 VB-CABLE（https://vb-audio.com/Cable/，免费）
  2. pip install sounddevice numpy
  3. python mic-receiver.py            # 自动找 CABLE Input
     python mic-receiver.py --list     # 列出输出设备
     python mic-receiver.py --device 3 # 指定设备号
"""
import argparse
import socket
import struct
import sys
import threading
import queue

PORT = 8899
RATE = 16000


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--list", action="store_true", help="列出输出设备后退出")
    ap.add_argument("--device", type=int, default=None, help="输出设备号")
    args = ap.parse_args()

    import sounddevice as sd
    import numpy as np

    if args.list:
        print(sd.query_devices())
        return

    device = args.device
    if device is None:
        for i, d in enumerate(sd.query_devices()):
            if "CABLE Input" in d["name"] and d["max_output_channels"] > 0:
                device = i
                break
    if device is None:
        print("没找到 CABLE Input，先装 VB-CABLE，或用 --list 看设备号再 --device 指定")
        sys.exit(1)
    print("输出设备:", sd.query_devices(device)["name"])

    q = queue.Queue(maxsize=50)
    last_seq = [None]
    dropped = [0]

    def recv_loop():
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        s.bind(("", PORT))
        print(f"监听 UDP :{PORT}，等音箱开串流…")
        while True:
            data, addr = s.recvfrom(65535)
            if len(data) <= 4:
                continue
            seq = struct.unpack(">I", data[:4])[0]
            if last_seq[0] is not None and seq != last_seq[0] + 1:
                dropped[0] += (seq - last_seq[0] - 1) % (1 << 32)
                print(f"丢帧累计 {dropped[0]}")
            last_seq[0] = seq
            try:
                q.put_nowait(data[4:])
            except queue.Full:
                pass

    threading.Thread(target=recv_loop, daemon=True).start()

    buf = bytearray()

    def callback(outdata, frames, time_info, status):
        need = frames * 2
        while len(buf) < need:
            try:
                buf.extend(q.get_nowait())
            except queue.Empty:
                break
        chunk = bytes(buf[:need])
        del buf[:need]
        if len(chunk) < need:
            chunk += b"\x00" * (need - len(chunk))
        outdata[:] = np.frombuffer(chunk, dtype=np.int16).reshape(-1, 1)

    with sd.OutputStream(samplerate=RATE, channels=1, dtype="int16",
                         device=device, blocksize=960, callback=callback):
        print("运行中，Ctrl+C 退出")
        threading.Event().wait()


if __name__ == "__main__":
    main()
