# narrow.py FILE: for each line of w5 output with a row (0,1,2,x,y): follow the calls (rules 2, 3, 5) of the tape; first tape with all rows of length <= 5 (step, form);
# at a limit tape: for the calls m = 0, 1, 2 the same question. Computation only.
import sys
from rules import *
sys.setrecursionlimit(10000)
def width(P): return max(len(r) for r,_ in P)
def ecall(P,m):
    a=P[-1][0][3]; Q=P[:-1]
    for _ in range(m+1):
        n=len(Q); Q=copied(Q+[((a,n+1,n+2),1)])
    return Q
def run(P,steps=400,rows=4000):
    """(kind, calls, uses of rule 3, tape): kind w5 (width at most 5), base, limit, budget"""
    s=0
    for n in range(steps):
        if width(P)<=5: return 'w5',n,s,P
        k=rule(P)
        if k==1: return 'base',n,s,P
        if k==4: return 'limit',n,s,P
        s+=k==3; P=call(P)
        if len(P)>rows: break
    return 'budget',n,s,P
def tail(P): return show(P[2:]) if len(P)<12 else show(P[2:9])+' ... %d rows'%len(P)
if __name__=='__main__':
    for l in open(sys.argv[1]):
        a,b=l.rstrip('\n').split(' -> '); a=a.split()
        if a[0][1]=='0': continue
        P=parse(' '.join(a[4:])); k,n,s,Q=run(P)
        z=[]
        if k=='limit':
            for m in range(4):
                r=run(ecall(Q,m)); z.append(r)
        print(a[0],k,n,s,'|',tail(P),'|',tail(Q),'|',' ; '.join('m=%d %s %d %d %s'%(m,r[0],r[1],r[2],tail(r[3])) for m,r in enumerate(z)),flush=True)
