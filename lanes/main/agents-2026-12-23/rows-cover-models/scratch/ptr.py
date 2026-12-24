"""ptr.py: the tree theta(p) of a canonical tape, read from the rows by pointers only (no parser, no sections). Compared with skel.theta on the canonical tapes.
Row i (stem left out) has the place i+4. sh: n,a,b,c. nm(i): index of the named row (-1: outside).
It i: row a that names a row n and is followed by a row n. Kd i: It i, and a later row begins with the place of i. Pc i: It i, not Kd i.
piece m:  p1 = last piece before m naming nm(m);  p2 = last piece i with nm nm i a row b that names m, nm i a row n;  nx = first It after m naming nm(m), if it is a Kd
kid k:    p1 = last piece i with z = nm i a row n that names k, and row z+1 begins with the place of k;  p2 = first row n after such a z naming k;  nx as for pieces
link l:   p1 = first row n naming l;  p2 = first row n after l naming nm(l)
level L(m) = (last row c naming m) - m."""
import sys,os
S=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,os.path.join(S,'../../rows-cover/scratch'));sys.argv=[sys.argv[0]]
import skel
Z=('a',0);SE=('a',2)
class P:
    def __init__(s,U):
        n=s.n=len(U);s.fe=[r[0] for r,_ in U]
        s.sh=['n' if r[0]==0 else 'a' if len(r)<=4 else 'b' if len(r)==5 else 'c' for r,_ in U]
        s.nm=[(r[3] if r[0]==0 else max([x for x in r[:3] if x<i+4],default=0))-4 for i,(r,_) in enumerate(U)]
        F=set();s.kd=[False]*n;s.it=[False]*n
        for i in range(n-1,-1,-1):
            s.it[i]=s.sh[i]=='a' and s.nm[i]>=0 and s.sh[s.nm[i]]=='n' and i+1<n and s.sh[i+1]=='n';s.kd[i]=s.it[i] and i+4 in F;F.add(s.fe[i])
        s.pc=[a and not b for a,b in zip(s.it,s.kd)]
        s.by={}
        for i in range(n): s.by.setdefault(s.nm[i],[]).append(i)
    def N(s,x): return s.by.get(x,[])
    def last(s,l): return max(l,default=None)
    def first(s,l): return min(l,default=None)
    def root(s): return s.last(i for i in s.N(0) if s.pc[i])
    def nx(s,m):
        i=s.first(i for i in s.N(s.nm[m]) if i>m and s.it[i]);return i if i is not None and s.kd[i] else None
    def z(s,k): return [z for z in s.N(k) if s.sh[z]=='n' and z+1<s.n and s.fe[z+1]==k+4]
    def ch(s,i,t):
        if t=='p':
            a=s.last(q for q in s.N(s.nm[i]) if q<i and s.pc[q])
            b=s.last(q for b in s.N(i) if s.sh[b]=='b' for y in s.N(b) if s.sh[y]=='n' for q in s.N(y) if s.pc[q])
            return a,b,s.nx(i)
        if t=='k':
            zs=s.z(i);assert len(zs)==1
            return s.last(q for z in zs for q in s.N(z) if s.pc[q]),s.first(l for l in s.N(i) if s.sh[l]=='n' and l>zs[0]),s.nx(i)
        return s.first(l for l in s.N(i) if s.sh[l]=='n'),s.first(l for l in s.N(s.nm[i]) if s.sh[l]=='n' and l>i),None
    def L(s,m): return s.last(c for c in s.N(m) if s.sh[c]=='c')-m
def tree(p,seen):
    def up(r,t):
        for _ in range(r): t=('b',3,Z,Z,t)
        return t
    def pc(m,l0):
        if m is None: return SE
        r=p.L(m)-l0;assert r>=0 and r%6==0
        return up(r//6,node(m,'p'))
    def oth(m,t): return Z if m is None else node(m,t)
    def node(m,t):
        assert m not in seen;seen.add(m)
        a,b,c=p.ch(m,t);l=p.L(m) if t!='l' else 0
        if t=='p': return ('b',2,pc(a,l),pc(b,l),oth(c,'k'))
        if t=='k': return ('b',1,pc(a,l),oth(b,'l'),oth(c,'k'))
        return ('b',0,oth(a,'l'),oth(b,'l'),Z)
    L0=min((p.L(m) for m in range(p.n) if p.it[m]),default=0)
    r=p.root()
    return SE if r is None else up((p.L(r)-LOW)//6,node(r,'p'))
LOW=4
def main():
    bad=n=nodes=rows=0;import collections;lo=collections.Counter()
    for l in open(os.path.join(S,'../../rows-cover/scratch/names.txt')):
        q=eval(l.split(' ',1)[1],{'s':'s'});U=skel.rows(0,q);p=P(U);n+=1;seen=set()
        for m in range(p.n):
            if p.it[m]: lo[p.L(m)%6]+=1
        t=tree(p,seen);nodes+=len(seen);rows+=p.n
        if t!=skel.theta(q):
            bad+=1
            if bad<4: print(q,t,skel.theta(q),sep='\n')
    print('tapes',n,'different',bad,'rows',rows,'nodes',nodes,'L mod 6',dict(lo))
main()
