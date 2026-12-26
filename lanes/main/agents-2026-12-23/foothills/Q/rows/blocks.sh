ulimit -v 4000000
for l in 0,n; do timeout 400 python3 blocks.py 7 $l; done
for l in 0,n,1 0,n,0 0,n,n 0,0,n n,0,n; do timeout 400 python3 blocks.py 6 $l; done
for l in 0,n,1,1 0,n,0,1 0,n,1,0 0,n,0,n 0,0,n,1 n,0,n,1 0,n,n,1 0,0,0,n 0,0,n,0 0,n,n,0; do timeout 400 python3 blocks.py 5 $l; done
python3 - <<'P'
from deepw import rnd
from totest import test
from blocks import tr
for i, l in enumerate(([0,None],[0,None,1],[0,None,0],[0,None,None],[0,0,None],[None,0,None],[0,None,0,None],[0,None,1,1],[0,0,None,0,1])):
    test(tr(l), l, rnd(10, 2500, 10+i, len(l)+1), N=2, M=5, name=f"{l} random")
P
