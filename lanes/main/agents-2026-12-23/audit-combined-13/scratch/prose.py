"""prose.py: a second reader, written from the head of RoadMixedRowsDef only (sections by their definition, no stack), against the list read by Lean (skel.txt; Test.log of rows-cover-2 says that Lean gives the same).
Also: how many rows are left out, how often clause by clause a different reading would matter."""
import sys
D=sys.argv[1];N=int(sys.argv[2]) if len(sys.argv)>2 else 10**9
def read(U,sec2=True):
    n=len(U);pl=lambda i:i+4
    sh=['n' if r[0]==0 else {3:'a',4:'a',5:'b'}.get(len(r),'c') for r in U]
    nm=[r[3] if r[0]==0 else max([x for x in r[:3] if x<pl(i)],default=0) for i,r in enumerate(U)]
    look=lambda x:'n' if x<4 else sh[x-4]
    end=[]                                   # raw section of s: s+1..end[s]-1
    for s in range(n):
        t=s+1
        while t<n and nm[t]>=pl(s): t+=1
        end.append(t)
    par=[max([s for s in range(i) if end[s]>i],default=None) for i in range(n)]
    firsts=[r[0] for r in U]
    kid=[sh[i]=='a' and look(nm[i])=='n' and i+1<n and sh[i+1]=='n' and pl(i) in firsts[i+1:] for i in range(n)]
    lab=[]
    for i in range(n):
        x=look(nm[i]);s=sh[i]
        lab.append(({'b':'nb','c':'nc'}.get(x,'n')) if s=='n' else ('g' if x=='b' else 'k' if kid[i] else 'a') if s=='a' else s)
    dep=[]
    for i in range(n): dep.append((0 if par[i] is None else dep[par[i]]+1)+(1 if kid[i] else 0))
    out=set()
    for i in range(n):
        if par[i] is not None and kid[par[i]] and lab[i] in('nb','nc'): out|=set(range(i,end[i]))
    return [(dep[i],lab[i]) for i in range(n) if i not in out],n,len(out)
bad=tot=left=rowsn=0;jump=0
for l,s in zip(open(D+'/tapes.txt'),open(D+'/skel.txt')):
    if tot>=N: break
    U=[tuple(map(int,r.split(':')[0].split(','))) for r in l.strip().split(';')]
    X,n,o=read(U);tot+=1;left+=o;rowsn+=n
    if ' '.join(f'{a},{b}' for a,b in X)!=s.strip(): bad+=1
    if any(b[0]>a[0]+1 for a,b in zip(X,X[1:])): jump+=1
print(f'tapes {tot} different {bad} rows {rowsn} left out {left} tapes with a jump in depth {jump}')
