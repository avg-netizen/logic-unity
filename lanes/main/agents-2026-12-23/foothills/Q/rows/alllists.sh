ulimit -v 4000000
python3 allrun.py 4 4
timeout 150 python3 allrun.py 3 5
python3 allrun.py 2 6
timeout 100 python3 - <<'P'
from deepw import rnd
from totest import test
from alllists import tr
n = None
for i, l in enumerate(([1,n],[1,n,n],[1,n,0],[1,n,1],[1,1,n],[0,1,n,1],[1,n,1,n],[n,1,n,1])):
    test(tr(l), l, rnd(9, 700, 40+i, len(l)+1), N=2, M=5, name=f"{l} random")
P
date
