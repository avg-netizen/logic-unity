# sort2.py: (a) runs that meet (same tape after some calls); (b) is one of the first tapes on the run reached from a ranked small tape?
import sys,json,collections
exec(open('sort1.py').read().split('res={}')[0])
N=int(sys.argv[1]); R=int(sys.argv[2])
runs={}; seen={}; par={t:t for t in O}
def f(t):
    while par[t]!=t: t=par[t]
    return t
meet=[]
for t in O:
    P=X[t]; L=[P]; su=[0]
    for k in range(N):
        r=rule(P)
        if r==4 or r==1 or len(P)>R: break
        P=call(P); L.append(P); su.append(su[-1]+(r==3))
    runs[t]=(L,su)
    for k,P in enumerate(L):
        h=show(P)
        if h in seen:
            u,j=seen[h]
            if f(u)!=f(t): meet.append((t,k,su[k],u,j,runs[u][1][j])); par[f(t)]=f(u)
            break
        seen[h]=(t,k)
g=collections.defaultdict(list)
for t in O: g[f(t)].append(t)
print(len(g),'classes of runs that meet within',N,'calls and',R,'rows')
for m in meet: print('  meet:',m[0][22:],'after',m[1],'calls, rule 3',m[2],'| =',m[3][22:],'after',m[4],', rule 3',m[5])
src=S3+S4+[S5[t] for t in S5 if st(t)!='?']
allsrc=S3+S4+list(S5.values())
print(len(src),'ranked sources')
for t in O:
    L,_=runs[t]; good=None; op={}
    for k,T in enumerate(L[:int(sys.argv[3])]):
        if not stable(T): continue
        for P in allsrc:
            if P==T or P==X[t]: continue
            q=show(P); ok=len(P)<5 or st(q)!='?'
            if ok and good: continue
            if not ok and q in op: continue
            r=rc(P,T,3000)
            if r is not None and r!='limit':
                if ok: good=(k,q,st(q) if len(P)==5 else 'four',r)
                else: op[q]=(k,r)
        if good: break
    print(t[22:],'| ranked source:',good,'| open sources:',len(op),flush=True)
