#!/usr/bin/env python3
"""star.py: the forest F* of the rows of a recognized tape (NOTE.md), computed from the rows alone.
Events of a piece: its kid rows, and the rows N that name an event (without the row N that carries the content of the kid). A row N names an event of the same piece.
The word of the piece (which kid, which link) gives the script `read`; its leaves are the events. F*: seq = one after the other; loop s a: the first tree of s gets the other trees of s as content (flag c), then the trees of a.
env MODE: star (default), raw (forest of rows-cover), names (raw forest, incl3 not used)."""
import sys,os,random,functools
H=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,os.path.join(H,'../../rows-cover/scratch'))
_a=sys.argv;sys.argv=['x'];import skel;sys.argv=_a
from skel import comp,ecmp,canon,rows
def proc(i,x,t):
    if t is None: return x
    if t[0]=='say': return ('loop',x,('say',t[1],t[2])) if t[1]==i else (t if x is None else ('seq',x,t))
    if t[0]=='seq': return proc(i,proc(i,x,t[1]),t[2])
    s,a=t[1],t[2];b,c=sel(i,s,True),rest(i,s)
    return ('loop',sq(x,c),('loop',b,a)) if b else sq(x,('loop',c,a))
def sq(x,y): return y if x is None else x if y is None else ('seq',x,y)
def sel(i,s,eq):
    if s is None: return None
    if s[0]=='say': return s if (s[1]==i)==eq else None
    if s[0]=='seq': return sq(sel(i,s[1],eq),sel(i,s[2],eq))
    x=sel(i,s[1],eq); return None if x is None else ('loop',x,s[2])
def rest(i,s): # the part without the letter i; a loop that has the letter i below it loses its exponent there: it is kept in sel(i,s,True), and absorbed here
    if s is None: return None
    if s[0]=='say': return s if s[1]!=i else None
    if s[0]=='seq': return sq(rest(i,s[1]),rest(i,s[2]))
    x=rest(i,s[1]);return None if x is None else x if sel(i,s[1],True) else ('loop',x,s[2])
def value(d,K,w): # the sum of the forest F*, by the rules of the note
    N=skel.T['nadd'];O=skel.T['oplus'];M=skel.T['odot'];ONE=(((),1),)
    def pw(e): return ((e,1),)
    def mul(x,e): return ((N(x[0][0],e),1),) if e else x
    def link(t): # the notation of a tree of links
        x=ONE
        for f,y in t[1]: x=N(x,link(y)) if f=='c' else mul(x,link(y))
        return x
    def kid(t):
        x=((K[w[t[0]]],()),)
        for f,y in t[1]: x=O(x,kid(y)) if f=='c' else M(x,link(y))
        return x
    r=()
    for t in trees(read(d,w)): r=O(r,kid(t))
    return r
def read(d,w,k=0): # w: letters; the leaf of the event k is ('say',letter,k)
    return None if k==len(w) else proc(d+k,('say',w[k],k),read(d,w,k+1))
def trees(s): # list of [event, items], items = list of (flag, tree)
    if s is None: return []
    if s[0]=='say': return [[s[2],[]]]
    if s[0]=='seq': return trees(s[1])+trees(s[2])
    t=trees(s[1]);t[0][1].extend([('c',x) for x in t[1:]]+[('x',x) for x in trees(s[2])]);return [t[0]]
# ---- from the rows
def star(U):
    n=len(U);sh=[];nm=[]
    for i,(r,m) in enumerate(U):
        sh.append('N' if r[0]==0 else ' ABC'[len(r)-3]);nm.append((r[3] if r[0]==0 else max(x for x in r[:3] if x<i+4))-4)
    fe=lambda i:U[i][0][0]-4 if i<n else None
    raw=[];st=[]
    for i in range(n):
        while st and nm[i]<st[-1]: st.pop()
        raw.append(st[-1] if st else -1);st.append(i)
    src=[sh[i]=='N' and nm[i]>=0 and sh[nm[i]]=='A' and i+1<n and fe(i+1)==nm[i] for i in range(n)]
    kid=[False]*n
    for i in range(n):
        if src[i]: kid[nm[i]]=True
    piece=[sh[i]=='A' and sh[nm[i]]=='N' and i+1<n and sh[i+1]=='N' and nm[i+1]==i for i in range(n)]
    last={};par=list(raw);ev={} # piece -> events
    own=[None]*n
    for i in range(n):
        if piece[i]:
            if kid[i]: par[i]=last[raw[i]];own[i]=par[i];ev.setdefault(par[i],[]).append(i)
            else: last[raw[i]]=i
        elif sh[i]=='N' and nm[i]>=0 and own[nm[i]] is not None and not src[i] and not inpads(U,sh,nm,i):
            own[i]=own[nm[i]];ev[own[i]].append(i)
    lab=[]
    for i in range(n):
        s=sh[i];x=sh[nm[i]] if nm[i]>=0 else '-'
        lab.append('ANk' if kid[i] else s+x if s=='A' else s if s in'BC' else 'N'+x if x in'BC' else 'N')
    ch={i:[] for i in range(-1,n)}
    for i in range(n):
        if own[i] is None: ch[par[i]].append((i,''))
    for A,E in ev.items():
        pos={e:k for k,e in enumerate(E)};d=len(E) # letters: kid number k -> k, link to event k -> d+k (each kid block counts as its own kid)
        w=[pos[e] if kid[e] else d+pos[nm[e]] for e in E]
        def put(p,t,f): ch[p].append((E[t[0]],f));[put(E[t[0]],y,g) for g,y in t[1]]
        for t in trees(read(d,w)): put(A,t,'')
    out=[]
    def go(i,p,f,drop):
        l=lab[i];dr=drop or (l in('NB','NC') and p>=0 and kid[p])
        if not dr: k=len(out);out.append((i,p2.get(p,-1),l+('c' if f=='c' else ''),l in('B','C','NB','NC')));p2[i]=k
        for j,g in ch[i]: go(j,i,g,dr)
    for A,E in ev.items():
        for e in E:
            if not kid[e]: lab[e]='L'
    p2={}
    for i,f in ch[-1]: go(i,-1,f,False)
    return out,ev,nm
def inpads(U,sh,nm,i): # a row N that names the kid row e and stands in the pads of e: before the source row of e
    e=nm[i]
    if sh[e]!='A': return False
    j=i
    while j<len(U):
        if sh[j]=='N' and nm[j]==e and j+1<len(U) and U[j+1][0][0]-4==e: return True
        j+=1
    return False
# ---- from the source
def pads(l):
    o=['N','B','N','C','N']
    for _ in range(l): o+=['C','N','B','N','C','N']
    return [(x,[]) for x in o]
def content(k,p): return [('AN',[('B',[('AB',[]),('NB',[])])])]+pieces(k,p)
def pieces(k,p):
    if p=='s': return []
    if p[0]=='r': return pieces(k+1,p[1])
    _,a,b,K,w=p;d=len(K)
    def ev(t,f):
        x=w[t[0]];it=[ev(y,g) for g,y in t[1]]
        return ('ANk'+('c' if f=='c' else ''),pads(k)+[('N',content(k,K[x]))]+it) if x<d else ('L'+('c' if f=='c' else ''),it)
    return pieces(k,a)+[('AN',pads(k)+[('NC',content(k,a)),('NB',content(k,b))]+[ev(t,'') for t in trees(read(d,w))])]
def flat(T):
    out=[]
    def go(t,p):
        k=len(out);out.append((p,t[0]));[go(c,k) for c in t[1]]
    go(T,-1);return out
LAB=['N','A','AN','ANk','AB','B','C','NB','NC','Lc','ANkc','L']
ABL=os.environ.get('ABL','')  # '' the relation of the note; labels: own labels for links and content; noclause: without clause (5)
def code(l): return 1 if l in('B','C','NB','NC') else (0 if ABL=='noclause' else 2) if l=='L' else 3 if l in('Lc','ANkc') else 0
def plain(l): return l if ABL=='labels' else {'L':'N','Lc':'N','ANkc':'ANk'}.get(l,l)
def sources(seed,num,maxw,lim):
    r=random.Random(seed);one=('m','s','s',(),())
    base=['s',one,('r',one),('m','s','s',('s',),(0,)),('m','s',one,(),()),('m',one,'s',(),()),('m','s','s',(one,),(0,)),('m','s','s',('s',),(0,1)),('r',('m','s','s',('s',),(0,1)))]
    seen=set();out=[];n=0
    while len(out)<num and n<60*num:
        n+=1;d=r.choice((1,1,2,2,3));m=r.randint(2,maxw);w=tuple(r.randrange(d+k) if r.random()<.7 or k==0 else r.randrange(d,d+k) for k in range(m))
        q=('m',r.choice(base[:3]) if r.random()<.3 else 's',r.choice(base[:3]) if r.random()<.3 else 's',tuple(r.choice(base) for _ in range(d)),w)
        if r.random()<.15: q=('r',q)
        if r.random()<.1: q=('m','s','s',(q,),(0,)+((1,) if r.random()<.5 else ()))
        U=rows(0,q)
        if len(U)>lim: continue
        key=repr(U)
        if key in seen: continue
        seen.add(key);out.append(q)
    return out
def deep(seed,num,maxw,lim): # kids and operands that are not canonical, with coinciding values
    r=random.Random(seed);one=('m','s','s',(),());big=('r',one);b2=('r',('r',one));mk=lambda *K:('m','s','s',K,(0,))
    pool=['s','s',one,big,b2,mk(big),mk(b2),mk(one),('m',big,'s',(),()),('m','s',big,(),()),('m','s',big,(big,),(0,)),('m',big,'s',(big,),(0,)),('m','s','s',(big,big),(0,1)),('m','s','s',(big,),(0,1)),('m','s','s',(big,),(0,0,2)),('r',('m',big,'s',(),())),('r',mk(big))]
    seen=set();out=[];n=0
    while len(out)<num and n<60*num:
        n+=1;d=r.choice((1,1,2,2,3));m=r.randint(1,maxw);w=tuple(r.randrange(d+k) for k in range(m))
        c=lambda:r.choice(pool) if r.random()<.6 or not out else r.choice(out[-200:])
        q=('m',c() if r.random()<.3 else 's',c() if r.random()<.3 else 's',tuple(c() for _ in range(d)),w)
        if r.random()<.2: q=('r',q)
        U=rows(0,q)
        if len(U)>lim: continue
        key=repr(U)
        if key in seen: continue
        seen.add(key);out.append(q)
    return out
if __name__=='__main__':
    seed,num,maxw,lim=map(int,sys.argv[1:5]);mode=os.environ.get('MODE','star');O=os.environ.get('OUT','')
    L=(deep if os.environ.get('DEEP') else sources)(seed,num,maxw,lim);bad=nc=0;V={q:comp(q,0) for q in L}
    L.sort(key=functools.cmp_to_key(lambda a,b:ecmp(V[a],V[b])))
    c=0
    with open(O+'tapes.txt','w') as f,open(O+'terms.txt','w') as h,open(O+'names.txt','w') as g:
        for k,q in enumerate(L):
            if k and ecmp(V[L[k-1]],V[q]): c+=1
            U=rows(0,q);nc+=canon(q)!=q
            if mode=='star':
                o,_,_=star(U);F=[(p,l) for _,p,l,_ in o]
                if F!=flat(('N',content(0,q))): bad+=1;print('reader differs',q) if bad<4 else 0
                D=[code(l) for _,l in F];F=[(p,plain(l)) for p,l in F]
            else:
                keep,par,lab,dr=skel.forest(U);F=list(zip(par,lab));D=dr
            f.write(f"{c} {len(F)} "+' '.join(f"{p} {LAB.index(l)} {int(x)}" for (p,l),x in zip(F,D))+'\n');h.write('1 10 -1 -1 -1\n');g.write(f"{k} {q}\n")
    print('tapes',len(L),'not canonical',nc,'values',c+1,'reader against source: differences',bad)
