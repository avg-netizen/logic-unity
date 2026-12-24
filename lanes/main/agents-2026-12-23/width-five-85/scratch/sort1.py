# sort1.py: the 85 tapes. (b) which valid stable tapes with at most 5 rows reach them by calls. No proof; rules.py has the rules.
import sys,json,collections
from rules import *
O=[l.split(' ',2)[2].strip() for l in open('open85.txt')] if 0 else [l.split(None,3)[3].strip() if l.split(None,3)[2] in('budget','limit','Seated') else None for l in open('open85.txt')]
assert None not in O and len(O)==85
K={}; 
for l in open('../../census/scratch/k5.all'):
    a,b=l.rstrip('\n').split(' -> '); i=a.index('0,1,2/1 '); K[a[i:]]=(a[:5],a[6])
X={t:parse(t) for t in K}; print(len(X),'tapes with 5 rows')
four={show(P[:4]) for P in X.values()}; three={show(P[:3]) for P in X.values()}
S5={t:P for t,P in X.items() if stable(P)}; S4=[parse(t) for t in four]; S4=[P for P in S4 if stable(P)]; S3=[P for P in map(parse,three) if stable(P)]
print('stable: 5 rows',len(S5),'4 rows',len(S4),'3 rows',len(S3))
small={}   # known with a rank among 5 rows
for l in open('../../width-five-small/scratch/table5.txt'):
    p,v,s,t=l.split(None,3); small[t.strip()]=v if v!='?' else ('exists' if s=='Seated' else '?')
def st(t):
    if t in small and small[t]!='?': return small[t]
    if K[t][0]=='01111' or K[t][0]=='00011' : return 'class'
    P=X[t]
    if all(len(r)<=4 for r,_ in P[:-1]): return 'short'
    return '?'
def rc(P,Q,lim=100000):
    n=0
    while True:
        c=0
        while c<min(len(P),len(Q)) and P[c]==Q[c]: c+=1
        if c==len(Q): return n
        if c==len(P): return None
        if c<2: return None
        P=call(P[:c+1],len(Q)); n+=1
        if n>lim: return 'limit'
res={}; E=collections.defaultdict(list)
for t in O:
    Q=X[t]; s=stable(Q); T=Q if s else allc(Q)
    hit=[]; lims=0
    for P in S3+S4+list(S5.values()):
        if P==Q: continue
        r=rc(P,T)
        if r=='limit': lims+=1
        elif r is not None: hit.append((show(P),st(show(P)) if len(P)==5 else 'four',r))
    good=[h for h in hit if h[1]!='?']; E[t]=[h[0] for h in hit if h[1]=='?']
    res[t]=(s,good,E[t],lims)
    print('stable' if s else 'NOT STABLE',st(t),'|',t[22:],'| ranked above:',len(good),(good[0] if good else ''),'| open above:',len(E[t]),'| cut:',lims,flush=True)
json.dump(res,open('sort1.json','w'))
