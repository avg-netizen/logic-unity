"""counts for lane D: what a mark completion inserts.  Row r=(l,a,marks) gets, for each mark b with a nonempty record s=(s1<..<sq): the points s and b+1..b+q, l+q.
(Mk1) none of them is in the row already; (Mk2) no point of the row lies strictly between s1 and sq other than s; (Mk3) no point of the row in (b,b+q];
(Mk4) the new points s stand exactly l' places before b+1..b+q in the new row, and all old pairs a[k]->a[k+l] stay pairs; pivot unchanged; (Mk5) last but one point unchanged"""
import inv, iblp, random, collections, time, sys
cnt=collections.Counter(); ex={}
old=iblp.markc
def watch(X,book,r):
    R=old(X,book,r)
    if R!=r:
        l,a,mk=r; L,A,_=R; cnt['rows changed']+=1; ins=[]
        for b in mk:
            t=iblp.tr(X,r,b)
            if not t or len(t)<2: continue
            s=book[t[-2]-1]
            if s: ins.append((b,s))
        cnt['marks used',len(ins)]+=1
        def bad(k): cnt[k,'FAIL']+=1; ex.setdefault(k,(r,ins,R))
        for b,s in ins:
            new=list(s)+list(range(b+1,b+len(s)+1))
            if any(x in a for x in new): bad('Mk1')
            if any(s[0]<x<s[-1] for x in a): bad('Mk2')
            if any(b<x<=b+len(s) for x in a): bad('Mk3')
            if any(x not in A or b+1+i not in A or A.index(b+1+i)-A.index(x)!=L for i,x in enumerate(s)): bad('Mk4 new pairs')
        if len(A)!=len(a)+2*sum(len(s) for b,s in ins): bad('size')
        if any(A.index(a[k+l])-A.index(a[k])!=L for k in range(len(a)-l)): bad('Mk4 old pairs')
        if iblp.piv(R)!=iblp.piv(r): bad('pivot')
        if A[0]!=a[0]: bad('first point')
        if A[-1]!=a[-1]: bad('last point')
        if A[-2]!=a[-2]: bad('Mk5'); 
    return R
iblp.markc=watch; inv.markc=watch
rng=random.Random(int(sys.argv[1])); t0=time.time(); n=0
while time.time()-t0<float(sys.argv[2]):
    P=inv.Pair(rng.choice((inv.DD,inv.DD,inv.B.P_START,inv.B.P_INIT))); w=rng.choice((.05,.2,.4))
    for k in range(2000):
        c=inv.B.case(P.t)
        if c=='zero': break
        m=1 if c!='limit' else 0 if rng.random()<w else rng.choice((1,1,2))
        if len(inv.tcall(P.t,m)[0][0])>140:
            if c=='limit': m=0
            else: break
        Q,why=inv.answer(P,m,0); n+=1
        if Q is None or inv.check(Q): print('FAIL',why); break
        P=Q
print('calls',n,dict(cnt)); [print(k,v) for k,v in ex.items()]
