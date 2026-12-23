#!/bin/bash
# short view of a check
timeout ${2:-115} bash checkfull.sh $1 600 >/dev/null; python3 - "$1" <<'P'
import sys,re
t=open(sys.argv[1]+'.log').read()
parts=re.split(r'(?m)^(?=/home/other)',t)
out=[re.sub(r'^/home\S*/','',p)[:900] for p in parts if ': error' in p[:400]]
print("errors",len(out)); print("\n".join(out)[:6500])
w=[re.sub(r'^/home\S*/','',p).split('\n')[0] for p in parts if ': warning' in p[:400]]
print("warnings",len(w)); print("\n".join(w)[:1200])
P
