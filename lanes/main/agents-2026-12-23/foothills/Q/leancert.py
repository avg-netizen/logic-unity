"""writes the data of a proof for the Lean module RoadFootCert (used by proveorder.py --lean)"""
import os,itertools
import numpy as np
def order_letters(A,n,k):
    """in Lean the first variable is the lowest digit of a letter"""
    s=2**n; rev=[sum((a>>(n-1-i)&1)<<i for i in range(n)) for a in range(s)]; idx=[0]*s**k
    for w in itertools.product(range(s),repeat=k):
        i=j=0
        for a in w: i=i*s+a; j=j*s+rev[a]
        idx[j]=i
    return A.T[:,idx].tolist(),[bool(x) for x in A.acc]
def width(m): return max(1,(m-1).bit_length())
def table(T,w):
    D=0; m=len(T[0])
    for q,row in enumerate(T):
        for a,r in enumerate(row): D|=r<<(w*(m*q+a))
    return D
def tree(d):
    K=sorted(d)
    def go(i,j):
        if i>=j: return '.l'
        m=(i+j)//2; return f'(.n {go(i,m)} {K[m]} {d[K[m]]} {go(m+1,j)})'
    return go(0,len(K))
def parts(d,part):
    """a large tree in named parts: definitions, and the proof that the check holds, put together from the parts"""
    K=sorted(d); o=[]; p=[]
    def sub(i,j): return tree({k:d[k] for k in K[i:j]})
    def go(i,j):
        if j-i<=part:
            o.append(f'def t2p{len(o)} : T := {sub(i,j)}'); return f't2p{len(o)-1}',f'q{len(o)-1}'
        m=(i+j)//2; a,x=go(i,m); b,y=go(m+1,j); return f'(.n {a} {K[m]} {d[K[m]]} {b})',f'(T.all_n (by decide +kernel) {x} {y})'
    t,q=go(0,len(K)); return o,t,q
PART=300
# ---- formulas, with the same derivatives as in Lean
def dot(c,b): return sum(x*b[i] for i,x in enumerate(c) if i<len(b))
def der(f,b):
    k=f[0]
    if k=='ff': return f
    if k=='le': return ('le',f[1],(f[2]-dot(f[1],b))//2)
    if k=='eq': v=f[2]-dot(f[1],b); return ('eq',f[1],v//2) if v%2==0 else ('ff',)
    if k=='md': return ('md',tuple(2*x%f[2] for x in f[1]),f[2],(f[3]-dot(f[1],b))%f[2])
    return (k,)+tuple(der(g,b) for g in f[1:])
def lean(f):
    k=f[0]; L=lambda c:'['+', '.join(map(str,c))+']'
    if k=='ff': return '.ff'
    if k in('le','eq'): return f'(.{k} {L(f[1])} ({f[2]}))'
    if k=='md': return f'(.md {L(f[1])} {f[2]} ({f[3]}))'
    return f'(.{k} '+' '.join(map(lean,f[1:]))+')'
def text(f,n):
    """the formula as a Lean statement about x and y"""
    k=f[0]; name=lambda i:f'x {i}' if i<n else f'y {i-n}'
    def side(t,c): return ' + '.join([(f'{a} * ' if a>1 else '')+name(i) for a,i in t]+([str(c)] if c or not t else []))
    if k in('le','eq'):
        l=[(a,i) for i,a in enumerate(f[1]) if a>0]; r=[(-a,i) for i,a in enumerate(f[1]) if a<0]
        return f'{side(l,max(-f[2],0))} {"≤" if k=="le" else "="} {side(r,max(f[2],0))}'
    if k=='md': return f'({side([(a,i) for i,a in enumerate(f[1]) if a>0],0)}) % {f[2]} = {f[3]%f[2]}'
    if k=='not': return f'¬ ({text(f[1],n)})'
    return f'({text(f[1],n)} {"∧" if k=="and" else "∨"} {text(f[2],n)})'
def link(f,T,n,nm):
    """numbered pairs (derivative, state) and the table of successors, as Lean text"""
    s=2**n; L=[(f,0)]; pos={L[0]:0}; D=[]
    for g,q in L:
        row=[]
        for a in range(s):
            for b in range(s):
                p=(der(g,[a>>i&1 for i in range(n)]+[b>>i&1 for i in range(n)]),T[q][a*s+b])
                if p not in pos: pos[p]=len(L); L.append(p)
                row.append(pos[p])
        D.append(row)
    F=list(dict.fromkeys(g for g,q in L)); w=width(len(L)); ix=lambda v:hex(sum(x<<(16*i) for i,x in enumerate(v)))
    return (f"def {nm}F : List Fm := [{', '.join(map(lean,F))}]\n"
      f"def {nm} : Link := ⟨{len(L)}, look {hex(table(D,w))} {w} {s*s}, fun i => {nm}F.getD (look {ix([F.index(g) for g,q in L])} 16 1 i 0) .ff, fun i => look {ix([q for g,q in L])} 16 1 i 0⟩"),len(L)
def M_elements(M,n):
    """the condition on x as a formula about x and y"""
    import proveorder as P
    e=M.elements(*[P.Lin([int(i==j) for j in range(n)],0) for i in range(n)]).e
    def go(f): return tuple(go(g) if isinstance(g,tuple) and g and isinstance(g[0],str) else g for g in f)
    ex=go(e); swap=lambda f:(f[0],(0,)*n+f[1])+f[2:] if f[0] in('le','eq','md') else (f[0],)+tuple(map(swap,f[1:])) if f[0]!='ff' else f
    return ('and',ex,swap(ex))
def write(path,S,H,source):
    n=S.n; s=S.s
    if getattr(getattr(S.M,'order',None),'values',False): S.o=None      # long formulas from loopdsl are not repeated in Lean
    if len(H)>255: return f'  --lean: {len(H)} states, at most 255 are possible'
    if not n: return '  --lean works for systems on numbers only'
    if not (len(S.V)==1 and S.V.acc[0]):
        # elements with a condition: all other tuples become end points (rank 0). The new order is checked exactly like the old one.
        import copy,proveorder as P
        V,s_=S.V,S.s; x,y=P.lift(V,s_,2,[0]),P.lift(V,s_,2,[1]); O=lambda a,b:a or b; A=P.AND
        zero=P.neg(P.project_last(S.R,s_,2))                 # no step from x
        both=P.combine(P.combine(x,y,A),H,A); H=P.combine(P.combine(P.neg(x),both,O),P.combine(P.combine(P.neg(y),x,A),P.lift(zero,s_,2,[0]),A),O)
        H=P.minimize(H); S=copy.copy(S); S.o=None; S.V=P.D([[0]*s_],[1]); r=P.exact(S,H)
        if r: return f'  --lean: the order on all tuples fails: {r[0]}'
        S.e=('and',S.e,M_elements(S.M,n))
        if len(H)>255: return f'  --lean: {len(H)} states on all tuples, at most 255 are possible'
    L,al=order_letters(H,n,2); R,ar=order_letters(S.R,n,2); m=len(L); rs=range(s)
    def closure(start,step,good):
        seen={start:0}; Q=[start]
        for q in Q:
            assert good(q),q
            for r in step(q):
                if r not in seen: seen[r]=0; Q.append(r)
        return seen
    t1=closure(0,lambda k:{L[k//256][a*s+b]*256+L[k%256][b*s+a] for a in rs for b in rs},lambda k:al[k//256] or al[k%256])
    t2=closure(0,lambda k:{L[k//65536][a*s+b]*65536+L[k//256%256][b*s+c]*256+L[k%256][a*s+c] for a in rs for b in rs for c in rs},lambda k:not(al[k//65536] and al[k//256%256]) or al[k%256])
    t3=closure(0,lambda k:{R[k//256][a*s+b]*256+L[k%256][a*s+b] for a in rs for b in rs},lambda k:not(ar[k//256] and al[k%256]))
    # some step exists: labelled states, dead members left out
    good=lambda c:ar[c//256] and al[c%256]
    allc=[r*256+k for r in range(len(R)) for k in range(m)]; suc={c:[[{R[c//256][x*s+b]*256+L[c%256][z*s+b] for b in rs} for x in rs] for z in rs] for c in allc}
    live={c for c in allc if good(c)}
    while 1:
        new={c for c in allc if c not in live and any(d in live for row in suc[c] for D in row for d in D)}
        if not new: break
        live|=new
    # c is dominated by d if d can do whatever c can do; of several members only undominated ones are kept
    LV=sorted(live)
    sim={c:{d for d in LV if not good(c) or good(d)} for c in LV}
    while 1:
        ch=False
        for c in LV:
            for d in list(sim[c]):
                if d!=c and not all(any(f in sim[e] for f in suc[d][z][x] if f in live) for z in rs for x in rs for e in suc[c][z][x] if e in live): sim[c].discard(d); ch=True
        if not ch: break
    def prune(Q):
        keep=[]
        for c in sorted(Q):
            if any(d in sim[c] for d in keep): continue
            keep=[d for d in keep if c not in sim[d]]+[c]
        return frozenset(keep)
    st=(0,frozenset([0])&live); D=[st]; pos={st:0}; DT=[]
    for l,Q in D:
        row=[]
        for z in rs:
            for x in rs:
                r=(L[l][x*s+z],prune({d for c in Q for d in suc[c][z][x] if d in live}))
                if r not in pos: pos[r]=len(D); D.append(r)
                row.append(pos[r])
        DT.append(row)
    K=0
    def after(i,k):
        for _ in range(k): i=DT[i][0]
        return i
    while not all(al[l] or any(map(good,D[after(i,K)][1])) for i,(l,Q) in enumerate(D)):
        K+=1; assert K<40
    # members that no later state and no acceptance needs can go: keep it simple and keep all
    # descent
    LL=L+[[m]*(s*s)]; step=lambda p,o,c:{(L[p][u*s+u],LL[o][a],L[c][a*s+u]) for u in rs for a in rs}
    nodes=[(0,m,0)]; seen={nodes[0]}; plain={}; jump={}
    for v in nodes:
        p,o,c=v; plain[v]=step(p,o,c); jump[v]=[(p,c,p)] if o==m or not al[o] else []
        for r in list(plain[v])+jump[v]:
            if r not in seen: seen.add(r); nodes.append(r)
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import connected_components
    num={v:i for i,v in enumerate(nodes)}; E=[(num[v],num[r],b) for v in nodes for b,T in ((0,plain[v]),(1,jump[v])) for r in T]
    _,comp=connected_components(csr_matrix((np.ones(len(E)),([e[0] for e in E],[e[1] for e in E])),shape=(len(nodes),)*2),directed=True,connection='strong')
    val=[0]*(max(comp)+1)
    for _ in range(len(val)+2):
        ch=False
        for i,j,b in E:
            if val[comp[j]]+b>val[comp[i]]: val[comp[i]]=val[comp[j]]+b; ch=True
        if not ch: break
    else: raise AssertionError('descent')
    t4={p*65536+o*256+c:int(val[comp[num[(p,o,c)]]]) for p,o,c in nodes}
    lk,nlk=link(S.e,R,n,'lk'); wl,wr,wd=width(m),width(len(R)),width(len(D)); bits=lambda acc:sum(1<<i for i,b in enumerate(acc) if b)
    name=os.path.splitext(os.path.basename(path))[0]; ty=f'Fin {n} → ℕ'
    unf='Step, phi, Fm.eval, dot, jn'
    o=[f'import LogicUnity.CrossRepo.RoadFootCert',f'/-!\n# The order of the ranks for `{os.path.basename(source)}`\n\nWritten by `foothills/Q/proveorder.py --lean`. Elements: {n} natural number(s). `step_iff` says what the steps are, `main` that all runs end and that',
       f'the automaton `L` ({m} states) reads "rank x ≤ rank y"'+('; `order_iff\'` gives this order as a formula.' if S.o is not None else '.')+'\nThe data below need not be trusted or read: `RoadFootCert.cert` turns finite checks, evaluated by the kernel, into the proof.\n-/',
       f'namespace LogicUnity.CrossRepo.{name}\nopen Ordinal LogicUnity.CrossRepo.RoadFootCert\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n',
       f'def phi : Fm := {lean(S.e)}',
       f'def LD : ℕ := {hex(table(L,wl))}\ndef RD : ℕ := {hex(table(R,wr))}\ndef SD : ℕ := {hex(table(DT,wd))}\ndef WD : ℕ := {hex(table([[L[q][a] for a in rs] for q in range(m)]+[[m]*s],width(m+1)))}',
       f'def L : Aut := ⟨{m}, look LD {wl} {s*s}, Nat.testBit {hex(bits(al))}⟩\ndef A : Aut := ⟨{len(R)}, look RD {wr} {s*s}, Nat.testBit {bits(ar)}⟩',
       lk]
    for i,t in enumerate((t1,t2,t3,t4),1):
        if i==2 and len(t2)>PART: P,t,q=parts(t2,PART); o+=P; o.append(f'def t2 : T := {t}')
        else: o.append(f'def t{i} : T := {tree(t)}')
    o.append(f'def sets : List (List ℕ) := [{", ".join("["+", ".join(map(str,sorted(Q)))+"]" for l,Q in D)}]\ndef labs : List ℕ := [{", ".join(str(l) for l,Q in D)}]')
    o.append(f'def S : Sub := ⟨{len(D)}, look SD {wd} {s*s}, fun i => labs.getD i 0, fun i => sets.getD i [], {K}⟩\n')
    c='by decide +kernel'; five=f'theorem c5 : ckTrans (2 ^ {n}) L t2 = true := {c}'
    if len(t2)>PART: five='\n'.join(f'theorem q{i} : t2p{i}.all (ndTrans (2 ^ {n}) L t2) = true := {c}' for i in range(len(P)))+f'\ntheorem c5 : ckTrans (2 ^ {n}) L t2 = true := trans_parts ({c}) {q}'
    o.append(f'theorem c1 : L.ok (2 ^ {n} * 2 ^ {n}) = true := {c}\ntheorem c2 : A.ok (2 ^ {n} * 2 ^ {n}) = true := {c}\ntheorem c3 : ckLink {n} A phi lk = true := {c}\ntheorem c4 : ckTotal (2 ^ {n}) L t1 = true := {c}\n{five}\ntheorem c6 : ckDown (2 ^ {n}) L A t3 = true := {c}\ntheorem c7 : ckAll (2 ^ {n}) L A S = true := {c}\ntheorem c8 : ckWf (2 ^ {n}) L (look WD {width(m+1)} {s}) t4 = true := {c}\n')
    o.append(f'/-- x steps to y -/\ntheorem step_iff (x y : {ty}) : Step phi y x ↔ {text(S.e,n)} := by\n  simp [{unf}]; omega\n')
    o.append(f'theorem main : ∃ _ : IsWellFounded ({ty}) (Step phi), ∀ x y : {ty}, RankLe L x y ↔ IsWellFounded.rank (Step phi) x ≤ IsWellFounded.rank (Step phi) y :=\n  cert c1 c2 c3 c4 c5 c6 c7 c8\n')
    if S.o is not None:
        o.append(f"def psi : Fm := {lean(S.o.e)}\n{link(S.o.e,L,n,'lo')[0]}\ntheorem c9 : ckLink {n} L psi lo = true := {c}\n"
          f"/-- the order of the ranks as a formula -/\ntheorem order_iff' : ∃ _ : IsWellFounded ({ty}) (Step phi), ∀ x y : {ty},\n    IsWellFounded.rank (Step phi) x ≤ IsWellFounded.rank (Step phi) y ↔ {text(S.o.e,n)} := by\n  obtain ⟨i, h⟩ := main\n  refine ⟨i, fun x y => ?_⟩\n  rw [← h x y, RankLe, ← link_of c1 c9 x y]\n  simp [psi, Fm.eval, dot, jn]; omega\n")
    o.append("#print axioms main\n"+("#print axioms order_iff'\n" if S.o is not None else '')+f'end LogicUnity.CrossRepo.{name}\n')
    open(path,'w').write('\n'.join(o))
    return f'  Lean file {path}: {os.path.getsize(path)//1024} KB; checks: total {len(t1)}, transitive {len(t2)}, down {len(t3)}, nothing left out {len(D)} (sets up to {max(len(Q) for l,Q in D)}, K = {K}), descent {len(t4)} (counter up to {max(t4.values())}), link {nlk}'
