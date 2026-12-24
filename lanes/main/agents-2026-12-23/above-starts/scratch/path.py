# path.py: the way from P to a target, each step cut then call
import sys,io,contextlib
from rules import *
with contextlib.redirect_stdout(io.StringIO()):
    from run import lab
P=S+parse('2,3,4,5/1 2,3,4,5,6/2'); F=S+parse('2,3,4,5/1 0,1,2,4,5,6/3')
def path(X,T):
    out=[]
    while True:
        c=0
        while c<min(len(X),len(T)) and X[c]==T[c]: c+=1
        if c==len(T): return out
        if c==len(X) or c<2 or len(out)>60: return out+['FAIL']
        Y=X[:c+1]; X=call(Y,len(T)); out.append((len(Y),lab(Y),show(Y[5:]) if len(Y)>5 else show(Y[3:]),'->',show(X[5:])))
if __name__=='__main__':
  for t in ['4,5,6,7/1','0,1,2,4,6,7/3','2,3,6,7/1','0,1,2,5,6,7/3','0,1,2,3,6,7/3']:
    print(t)
    for x in path(P,F+parse(t)): print('   ',*x)
