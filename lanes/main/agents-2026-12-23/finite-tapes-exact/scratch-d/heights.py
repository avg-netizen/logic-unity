"""Test of lane E's forms with heights, on the programs of bounds.py (which follow the Lean clauses).
B1 hc(q1),hc(q2) <= hc T + 12 hn t + 24, the same for Qt;  B2 hn(Ft t X x) <= hn x + 8 hn t + 8;  B4 ml(L/b) <= 128 (ml L + wt b + 1);
B5 hw(W/t) <= (2K+8)(hw W+1) wt(t)^2 for any K with ml(L/b) <= K (ml L + wt b + 1); tested with K = 1.. (the least K that holds for all label steps of the run).
Control: hw(W/t) <= hw W + 4."""
import sys; sys.argv=sys.argv[:1]
from bounds import *
import bounds as Z
hm={}
def memo(f):
    c={}
    def g(x):
        if not x: return 0
        k=id(x)
        if k not in c: c[k]=(f(x),x)
        return c[k][0]
    return g
hn=memo(lambda x:1+max(hn(x[1]),hn(x[2])))
hc=memo(lambda X:1+max(hc(X[1]),hc(X[2])) if X[0]=='c' else max(1+X[0],2+hc(X[1]),3+hc(X[2]),4))
er=lambda L:sum(hn(e)+1 for e,_ in L)
ml=lambda L:hc(Ty(L))+er(L)
def hwf():
    c={}
    p=lambda a:0 if a==0 else h(a[0])
    def h(W):
        if W==(): return 0
        k=id(W)
        if k not in c:
            v=0
            for b in reversed(W): v=max(v,max(p(b[1]),ml(b[2])) if b[0]==1 else max(p(b[1]),p(b[2]),p(b[3])))+1
            c[k]=(v,W)
        return c[k][0]
    return h
bad=dict(B1=0,B2=0,B4=0); kk=[0]; n=[0,0]
def lab_step(b,L):
    e=cd(b,L); X=Ty(L); L2=quo(b,L); n[0]+=1
    bad['B1']+=hc(Ty(L2))>hc(X)+12*hn(e)+24; bad['B4']+=ml(L2)>128*(ml(L)+wt(b)+1); kk[0]=max(kk[0],ml(L2)/(ml(L)+wt(b)+1))
    for _ in range(2):
        a=rlab(random,3)
        if mem(a,L):
            x=cd(a,L)
            if not Le(e,x): n[1]+=1; bad['B2']+=hn(Ft(e,X,x))>hn(x)+8*hn(e)+8
    return L2
Z.lab_step=lab_step; random.seed(5)
rows=[]; ctl=0; deep=0
for q in range(400):
    r=random.Random(1000+q); P=[t for t in {rt(r,3) for _ in range(60)} if wt(t)<30]; W=TOP
    for s in range(9):
        P=[t for t in P if Q(t,W,{}) is not None]; c=[t for t in P if t!='c']
        if not c: break
        t=r.choice(c); V=Q(t,W,{}); h=hwf(); a,b=h(W),h(V); rows.append((a,b,wt(t))); ctl+=b>a+4; deep=max(deep,s+1); W=V
        if N(W,{})>30000: break
K=max(1,math.ceil(kk[0]))
print('label steps',n[0],'codes',n[1],'wrong',bad,'least K %.2f'%kk[0]); print('names',len(rows),'deepest',deep,'largest hw',max(b for a,b,_ in rows),'B5 wrong with K=%d:'%K,sum(b>(2*K+8)*(a+1)*w*w for a,b,w in rows),
 'worst ratio to (hw+1)wt^2 %.3f'%max(b/((a+1)*w*w) for a,b,w in rows),'largest growth - wt',max(b-a-w for a,b,w in rows),'| control wrong',ctl)
