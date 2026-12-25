import sys
sys.path.insert(0,'../../paper-read/scratch'); sys.dont_write_bytecode=True
from defs import *
def Te(e): return AX([],read(1,(0,)+tg(1,pw(e))))[3]
def sh1(t): return 'a%d'%t[1] if t[0]=='a' else 'b%d(%s)'%(t[1],','.join(map(sh1,t[2:])))
W=om(ONE); 
for n,e in [('1',ONE),('2',((),2,())),('3',((),3,())),('w',W),('w+1',add(W,ONE)),('w2',add(W,W)),('w^2',om(((),2,()))),('w^3',om(((),3,()))),('w^w',om(W)),('w^(w+1)',om(add(W,ONE)))]:
    print(n, pw(e), sh1(Te(e)))
