# peak.py File: elaborate File and report time and peak anonymous memory
import subprocess,sys,time,os
p=subprocess.Popen(["/home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean",sys.argv[1]],stdout=open(sys.argv[1]+".log","w"),stderr=subprocess.STDOUT)
t=time.time(); m=0
while p.poll() is None:
    try:
        for l in open(f"/proc/{p.pid}/status"):
            if l.startswith("RssAnon"): m=max(m,int(l.split()[1]))
    except OSError: pass
    time.sleep(0.1)
print(sys.argv[1],"exit",p.returncode,"s",round(time.time()-t),"peak MB",m//1000)
