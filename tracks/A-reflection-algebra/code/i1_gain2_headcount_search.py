"""Simulator of the DeepRequests grammar (DeepRequestsSyntax.lean: Move, Lim, classify)
for root Step0 descent from `block`. Terms are tuples; zones are tracked by context."""
# Simulator of DeepRequestsSyntax Move/Lim (root Step0). Terms as tuples.
import sys
NIL=('nil',)
def under(z): return 'kids' if z=='roots' else 'items'
def X(form,z,i,k):
    if form is not None: return ('req',form,i,k)
    if z in ('items','forest','body'): return ('node',i,k)
    return i
def lift(a,d,t):
    tag=t[0]
    if tag=='nil' or tag=='kf': return t
    if tag=='node': return ('node',lift(a,d,t[1]),lift(a,d,t[2]))
    if tag=='unit': return ('unit',lift(a,d,t[1]),lift(a,d,t[2]))
    if tag=='mark': return ('mark',lift(a,d,t[1]),lift(a,d,t[2]))
    if tag=='copy': return ('copy',lift(a,d,t[1]),lift(a,d,t[2]))
    if tag=='req':
        c=t[1]; return ('req',c if c<a else c+d,lift(a,d,t[2]),lift(a,d,t[3]))
    if tag=='om': return ('om',lift(a,d,t[1]))
    raise Exception(tag)
def rep(h,n,i):
    for _ in range(n): i=h(i)
    return i
# classify: returns ('nil',) | ('leaf',i) | ('move',u) | ('lim',f)
def cl(t,z,fs,own):
    tag=t[0]
    if tag=='nil': return ('nil',)
    if tag=='node':
        i,k=t[1],t[2]
        r=cl(k,under(z),fs,None)
        if r[0]=='nil': return ('leaf',i)
        if r[0]=='leaf':
            kk=r[1]; return ('lim',lambda m,i=i,kk=kk:rep(lambda j:('node',j,kk),2**m,i))
        if r[0]=='move': return ('move',('node',i,r[1]))
        f=r[1]; return ('lim',lambda m:('node',i,f(m)))
    if tag=='req':
        c,i,k=t[1],t[2],t[3]
        r=cl(k,'items',fs,c)
        if r[0]=='nil':
            assert c<len(fs),('scope',t,len(fs))
            F=fs[c]; return ('move',X(F[0],z,i,lift(c,len(fs)-c,F[1])))
        if r[0]=='leaf':
            kk=r[1]; return ('lim',lambda m:rep(lambda j:('req',c,j,kk),2**m,i))
        if r[0]=='move': return ('move',('req',c,i,r[1]))
        f=r[1]; return ('lim',lambda m:('req',c,i,f(m)))
    if tag=='unit':
        i,l=t[1],t[2]
        r=cl(l,'forest',fs+[(own,i)],own)
        if r[0]=='nil': return ('move',X(own,'items',i,i))
        if r[0]=='leaf':
            ll=r[1]; return ('lim',lambda m:rep(lambda j:('unit',j,ll),2**m,i))
        if r[0]=='move': return ('move',('unit',i,r[1]))
        f=r[1]; return ('lim',lambda m:('unit',i,f(m)))
    if tag=='mark':
        l,b=t[1],t[2]
        r=cl(b,'body',fs,own)
        if r[0]=='nil':
            F=fs[-1]; return ('move',X(F[0],'forest',l,lift(len(fs)-1,1,F[1])))
        if r[0]=='leaf':
            bb=r[1]; return ('lim',lambda m:rep(lambda j:('mark',j,bb),2**m,l))
        if r[0]=='move': return ('move',('mark',l,r[1]))
        f=r[1]; return ('lim',lambda m:('mark',l,f(m)))
    if tag=='copy':
        b,k=t[1],t[2]
        r=cl(k,'items',fs,len(fs)-1)
        if r[0]=='nil':
            F=fs[-1]; return ('move',X(F[0],'body',b,lift(len(fs)-1,1,F[1])))
        if r[0]=='leaf':
            kk=r[1]; return ('lim',lambda m:rep(lambda j:('copy',j,kk),2**m,b))
        if r[0]=='move': return ('move',('copy',b,r[1]))
        f=r[1]; return ('lim',lambda m:('copy',b,f(m)))
    if tag=='om':
        i=t[1]
        return ('move',('unit',i,('mark',NIL,('copy',NIL,X(own,'items',NIL,lift(len(fs),1,i))))))
    if tag=='kf':
        F=fs[-1]
        return ('move',('mark',NIL,('copy',NIL,X(F[0],'items',NIL,lift(len(fs)-1,1,F[1])))))
    raise Exception(tag)
def size(t):
    return 1+sum(size(x) for x in t[1:] if isinstance(x,tuple))
def show(t):
    tag=t[0]
    if tag=='nil': return '0'
    if tag=='kf': return 'kf'
    if tag=='node': return 'N(%s;%s)'%(show(t[1]),show(t[2]))
    if tag=='unit': return 'U(%s;%s)'%(show(t[1]),show(t[2]))
    if tag=='mark': return 'M(%s;%s)'%(show(t[1]),show(t[2]))
    if tag=='copy': return 'C(%s;%s)'%(show(t[1]),show(t[2]))
    if tag=='req': return 'R%d(%s;%s)'%(t[1],show(t[2]),show(t[3]))
    if tag=='om': return 'om(%s)'%show(t[1])
# target: copy whose body spine contains a leaf-listed copy
def leaflisted(t): return t[0]=='copy' and t[2][0]=='node' and t[2][2]==NIL
def spine_has_leaf(b):
    # b is a body; walk body spine (copy/node/req siblings)
    while b[0]!='nil':
        if leaflisted(b): return True
        b=b[1] if b[0] in ('copy','node') else b[2]
    return False
def find(t):
    tag=t[0]
    if tag=='copy' and spine_has_leaf(t[1]): return t
    for x in t[1:]:
        if isinstance(x,tuple):
            r=find(x)
            if r: return r
    return None
K1=('unit',NIL,('mark',NIL,('copy',NIL,('node',NIL,NIL))))
blockTerm=('unit',NIL,('mark',('kf',),('copy',NIL,K1)))
block=('node',NIL,('node',NIL,blockTerm))


# ---------------------------------------------------------------------------
# Searches (draft I1-GAIN2-HEADCOUNT-draft.md). Step0 from block: root moves and
# limit children with index <= MAXM, depth <= MAXD, term size <= MAXS.
def reqs(t,acc):
    if t[0]=='req': acc.add(t[1])
    for x in t[1:]:
        if isinstance(x,tuple): reqs(x,acc)
    return acc
def cnt(t,c):
    n=1 if (t[0]=='req' and t[1]==c) else 0
    return n+sum(cnt(x,c) for x in t[1:] if isinstance(x,tuple))
def occ(t,z,nf,active,acc):
    """copy-head occurrences: (active?, nf, term). active = on the classify path."""
    tag=t[0]
    if tag=='copy': acc.append((active,nf,t))
    if tag=='node': occ(t[1],z,nf,False,acc); occ(t[2],under(z),nf,active,acc)
    elif tag=='req': occ(t[2],z,nf,False,acc); occ(t[3],'items',nf,active,acc)
    elif tag=='unit': occ(t[1],'items',nf,False,acc); occ(t[2],'forest',nf+1,active,acc)
    elif tag=='mark': occ(t[1],'forest',nf,False,acc); occ(t[2],'body',nf,active,acc)
    elif tag=='copy': occ(t[1],'body',nf,False,acc); occ(t[2],'items',nf,active,acc)
    elif tag=='om': occ(t[1],'items',nf,False,acc)
    return acc
def ptleaf(c,nf):
    """leaf-listed copy head whose list reads its own point (frame nf-1)"""
    return c[2][0]=='node' and c[2][2]==NIL and (nf-1) in reqs(c[2][1],set())
def run(MAXD,MAXM,MAXS):
    """breadth-first: every state is expanded at its least depth"""
    from collections import deque
    seen=set(); inert_ptleaf=[]; inert_multi=[]
    q=deque([(block,0,())])
    while q:
        t,d,path=q.popleft()
        if t in seen: continue
        seen.add(t)
        for active,nf,c in occ(t,'roots',0,True,[]):
            if not active and ptleaf(c,nf): inert_ptleaf.append((path,t))
            if not active and cnt(c[2],nf-1)>=2: inert_multi.append((size(t),path,t,c))
        if d>=MAXD or size(t)>MAXS: continue
        r=cl(t,'roots',[],None)
        if r[0]=='move': q.append((r[1],d+1,path+(None,)))
        elif r[0]=='lim':
            for m in range(MAXM+1): q.append((r[1](m),d+1,path+(m,)))
    print('bounds depth<=%d index<=%d size<=%d: %d states'%(MAXD,MAXM,MAXS,len(seen)))
    print('  inert point-reading leaf-listed copy heads:',len(inert_ptleaf))
    print('  terms with an inert copy head whose list reads its point >=2 times:',len(inert_multi))
    if inert_multi:
        sz,p,t,c=min(inert_multi,key=lambda x:(x[0],len(x[1])))
        print('  smallest:',show(t)); print('  inert head:',show(c)); print('  path:',list(p))
def replay_c13():
    t=block
    for idx in [0,None,None,0,None,None,1,None,None,None,1,None,1]:
        r=cl(t,'roots',[],None)
        t=r[1] if r[0]=='move' else r[1](idx)
    assert show(t)=='N(0;N(0;U(0;M(kf;C(C(0;R0(U(0;0);0));R0(U(0;0);0))))))'
    print('replay of Gain2CalibrationChain c0..c13: ok')
if __name__=='__main__':
    replay_c13()
    import sys
    bounds=[tuple(map(int,a.split(','))) for a in sys.argv[1:]] or [(34,2,60),(40,1,80)]
    for b in bounds: run(*b)
