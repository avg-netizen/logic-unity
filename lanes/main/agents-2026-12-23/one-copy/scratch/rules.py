# under.py: is a tape reached by calls from a tape that has a rank by a theorem?
# Rules 1-5 written again from EXPOSITION.md, section 1. Search: a stable ranked tape reaches each of its prefixes (RawStablePrefixAccess), so cut
# X behind the first row where it differs from Q and call there; under rule 4 take the call long enough. Nothing here is proved for the program.
import sys
B=[((0,1,2),1),((0,1,2,3),1)]; S=B+[((0,1,2,3,4),2)]
def parse(s): return [(tuple(map(int,r.split('/')[0].split(','))),int(r.split('/')[1])) for r in s.split()]
def show(P): return ' '.join(','.join(map(str,r))+'/%d'%l for r,l in P)
def copied(P):
    t,l=P[-1]; a,b,d=t[-(l+2)],t[-(l+1)],t[-2]
    if a==0: return None
    out=[]
    for r,s in P[a-1:b-1]:
        q=[]
        for x in r:
            if x>=a: q.append(x+d-a)
            elif x<t[0]: q.append(x)
            elif x in t: q.append(t[t.index(x)+l])
            else: return None
        out.append((tuple(q),s))
    return P[:-1]+out
def complete(P,i):
    r,s=P[i-1]
    if len(r)%2==0 or len(r)<=3: return P
    l=s; p=r[l-1]; x=r[l]; T=[]
    while True:
        y=P[x-1][0][-3]
        if y<=p: break
        T.append(y); x=y
    if not T: return P
    T.sort(); u=len(T); A=r[:l]; M=r[l:2*l-1]
    new=[(A+tuple(T[:k])+M+tuple(range(i,i+k+1)),l+k) for k in range(1,u+1)]+[(A+tuple(T)+M+tuple(range(i,i+u+2)),l+u)]
    return P[:i-1]+new+[(tuple(e+u if e>i else e for e in q),k) for q,k in P[i:]]
def allc(P):
    for i in range(len(P),0,-1): P=complete(P,i)
    return P
def stable(P): return all(complete(P,i)==P for i in range(1,len(P)+1))
def rule(P):
    if len(P)==2: return 1
    if copied(P) is None: return 2
    t,l=P[-1]
    if t[:3]==(0,1,2) and len(t)==5: return 3
    if t[:3]==(0,1,2) and len(t)==6 and l==3: return 4
    return 5
def call(P,want=0):
    k=rule(P)
    if k in(2,3): return P[:-1]
    if k==5: return allc(copied(P))
    a=P[-1][0][3]; Q=P[:-1]; m=0
    while True:
        n=len(Q); Q=copied(Q+[((a,n+1,n+2),1)]); m+=1
        if len(Q)>want: return Q
def reach(X,Q,limit=20000):
    for n in range(limit):
        c=0
        while c<min(len(X),len(Q)) and X[c]==Q[c]: c+=1
        if c==len(Q): return n
        if c==len(X): return None
        X=call(X[:c+1],len(Q))
    return 'limit'
def start(k): return S+[((2,3,4+i,5+i),1) for i in range(k)]
if __name__=='__main__':
    seed=S+[((0,1,2,4,5),2),((2,3,4,5,6),2)]
    print('test, seed from starter 2:',reach(start(2),seed),' starter 2 from seed:',reach(seed,start(2)),' starter 1 from 2:',reach(start(2),start(1)))
    for n in (2,3,5): 
        b=B+[r for i in range(n) for r in (((0,1,2,3+2*i,4+2*i),2),((2,3+2*i,4+2*i,5+2*i),1))]
        print('test, bare',n,'from starter 2:',reach(start(2),b))
    ends={}
    for l in open('e5.txt'):
        a,b=l.rstrip('\n').split(' -> ')
        if a[0]=='l': ends.setdefault((a[1],b),[]).append(a[a.index('0,1,2/1 '):])
    st2=[b for (f,b),v in ends.items() if show(start(2)) in v][0]
    for (f,b),v in sorted(ends.items(),key=lambda x:len(x[0][1])):
        Q=parse(b); r=[reach(start(k),Q) for k in (2,3,4)]
        print(f,len(Q),'rows,',len(v),'tapes; stable' if stable(Q) else 'tapes; not stable','; from starters 2,3,4:',r,'; end of starter 2' if b==st2 else '','|',v[0],'->',b[:150])
