#!/usr/bin/env python3
"""findvalues.py SYSTEM.py --cases 2|3   one value per element, each case with its own maps
   findvalues.py SYSTEM.py --values 1|2|3 several values per element (the first is the rank), no cases
See HOWTO.md, section 6."""
import sys,time,argparse,importlib.util,random,collections,itertools
import findmaps as M
from findmaps import Cnf as A, Table, Fail, Big, No
def mulw(a,s):            # a * w^s
    return a if s==() or a==() else (A.add(a[0],s),)
def m1(s): return s[1:] if s and s[0]==() else s
ONE=A.one
class Need(Exception): pass
def check(T,v,x,J=2):
    """the value of x against its calls, by steps only"""
    z=T.case(x); r=v(x)
    if z[0]=='zero':
        if r!=(): raise Fail('an element without steps has not the value 0',x)
        return
    if z[0]=='fin':
        u=max(v(y) for y in z[1])
        if not u<r: raise Fail('a step does not lower the value',x)
        if A.add(u,ONE)!=r: raise Fail('the steps stay too low',x)
        return
    M.one(T,A,v,x,J)
def evaluator(T,pick,lookup,steps_first):
    """pick(j,x): key of the rule for value j of x; lookup: key -> (base,P,S,G,jP,jS)"""
    memo={}; busy=set(); depth=[0]
    def val(j,x):
        r=memo.get((j,x))
        if r is not None: return r
        if steps_first and j==0:
            z=T.case(x)
            if z[0]=='zero': memo[j,x]=(); return ()
            if z[0]=='fin':
                r=max(A.add(val(0,y),ONE) for y in z[1]); memo[j,x]=r; return r
        key=pick(j,x); rule=lookup.get(key)
        if rule is None: raise Need(key)
        base,P,S,G,jp,js=rule
        if x==(): return base
        if (j,x) in busy: raise Fail('taking apart does not end',x)
        if len(busy)>300: raise Big
        busy.add((j,x))
        try:
            try: p,s=P(x),S(x)
            except (No,IndexError,ValueError): raise Fail('a map is not defined',x)
            if (p==x and jp==j) or (s==x and js==j): raise Fail('taking apart does not end',x)
            r=G(val(jp,p),val(js,s))
        finally: busy.discard((j,x))
        if len(r)>2000: raise Big
        memo[j,x]=r
        return r
    v=lambda x:val(0,x)
    v.val=val; v.busy=busy; v.memo=memo
    return v
def dfs(T,xs,pick,cands,steps_first,deadline,stat,want=6):
    """assign rules one after another, only when an element asks for one"""
    out=[]
    def go(look,i,v):
        if len(out)>=want: return
        # test the elements in order; on Need branch
        while i<len(xs):
            if time.time()>deadline: stat['cut']=1; return
            try: check(T,v,xs[i])
            except Need as n:
                key=n.args[0]
                for name,rule in cands(key,look):
                    l2=dict(look); l2[key]=(name,rule)
                    v2=evaluator(T,pick,{k:r for k,(_,r) in l2.items()},steps_first); v2.memo.update(v.memo)
                    stat['tried']+=1
                    go(l2,i,v2)
                    if len(out)>=want or 'cut' in stat: return
                return
            except Fail as f:
                stat['why'][f.why]+=1; s=T.of.get(f.x,99) if f.x in T.of else 99; stat['size'][s]+=1
                if i>stat['far'][0]: stat['far']=(i,xs[i],{k:n for k,(n,_) in look.items()})
                return
            except (Big,RecursionError): v.busy.clear()
            i+=1
        out.append((look,v))
    go({},0,evaluator(T,pick,{},steps_first))
    return out
def limit(q):
    """the evident limit of three growing ordinals, or None"""
    a,b,c=q
    if not a<b<c: return None
    i=0
    while i<len(b) and b[i]==c[i]: i+=1
    if i==len(b) or b[i]==():                     # one more block of the same kind
        e=c[i]; j=i
        while j and c[j-1]==e: j-=1
        return c[:j]+(A.add(e,ONE),) if j==0 or c[j-1]>=A.add(e,ONE) else None
    if i>=len(a) or a[:i]!=c[:i]: return None
    e=limit((a[i],b[i],c[i]))
    return None if e is None else c[:i]+(e,)
def guesses(T,budget=60000,secs=15):
    """ranks guessed from the steps alone: calls for n = 1, 2, 3 and the evident limit. None: not decided"""
    memo={}; left=[budget]; end=time.time()+secs
    def g(x,depth=0):
        if x in memo: return memo[x]
        left[0]-=1
        if left[0]<0 or depth>900 or time.time()>end: raise Big
        z=T.case(x)
        if z[0]=='zero': r=()
        elif z[0]=='fin':
            L=[g(y,depth+1) for y in z[1]]; r=None if None in L else A.add(max(L),ONE)
        else:
            q=[]
            for n in (1,2,3):
                L=[g(y,depth+1) for y in T.calls(x,n)]
                q.append(None if not L or None in L else max(L))
            r=None if None in q else limit(q)
        memo[x]=r; return r
    return g,left
def sign(T,show):
    """two elements whose rests and parts have the same ranks, but not they themselves: then no formula with one value"""
    if T.kind=='tree': cuts=[('last subtree',lambda t:t[:-1],lambda t:t[-1]),('first subtree',lambda t:t[1:],lambda t:t[0])]
    elif T.kind=='word': cuts=[('last 0, part lowered by 1',lambda x:x[:M_last(x)] if 0 in x else (),lambda x:tuple(a-1 for a in x[M_last(x)+1:]))]
    else: return
    for name,P,S in cuts:
        seen={}; n=0; hit=None; end=time.time()+20
        for x in T.el:
            if x==() or time.time()>end: continue
            g,_=guesses(T,20000,3)
            try: r,p,q=g(x),g(P(x)),g(S(x))
            except (Big,RecursionError): continue
            if None in (r,p,q): continue
            n+=1; o=seen.setdefault((p,q),(x,r))
            if o[1]!=r: hit=(o,x,r,p,q); break
        if hit:
            (y,ry),x,r,p,q=hit
            print(f'  SIGN that one value is not enough for the cut at the {name} (ranks guessed from the steps):\n    {show(y)} has rank {A.show(ry)}\n    {show(x)} has rank {A.show(r)}\n    but in both the rest has rank {A.show(p)} and the part has rank {A.show(q)}')
        else: print(f'  no such sign for the cut at the {name} among {n} elements whose ranks could be guessed')
def M_last(x): return max(i for i,a in enumerate(x) if a==0)
def value_rules(kind,m):
    """rules for several values: maps from a short list, formulas, bases, and which values of the parts are used"""
    if kind=='tree':
        pairs=[('the tree without its last subtree','the last subtree',lambda t:t[:-1],lambda t:t[-1]),('the tree without its first subtree','the first subtree',lambda t:t[1:],lambda t:t[0])]
    else:
        def cut(d,last):
            def pos(x): return max((i for i,a in enumerate(x) if a==0),default=-1) if last else next((i for i,a in enumerate(x) if a==0),len(x))
            def P(x): p=pos(x); return x[:max(p,0)] if last else x[p+1:]
            def S(x): p=pos(x); return tuple(a-d for a in (x[p+1:] if last else x[:p]))
            return P,S
        pairs=[(f'before the last 0','after the last 0, lowered by 1',*cut(1,True)),('after the first 0','before the first 0, lowered by 1',*cut(1,False))]
    F=[('P + S',lambda p,s:A.add(p,s)),('P + w^S',lambda p,s:A.add(p,(s,))),('P . w^S',mulw),('P + 1 + S',lambda p,s:A.add(A.add(p,ONE),s)),
       ('(P + 1) . w^S',lambda p,s:mulw(A.add(p,ONE),s)),('S + P',lambda p,s:A.add(s,p)),('w^S + P',lambda p,s:A.add((s,),p)),('P (+) w^S',lambda p,s:A.nat(p,(s,)))]
    def cands(key,look):
        j=key[0]; top=max([j]+[max(r[4],r[5]) for _,r in look.values()])
        for pn,sn,P,S in pairs:
            for fn,G in F:
                for low in (0,1):
                    if low and 'w^S' not in fn: continue
                    H=(lambda p,s,G=G:G(p,m1(s))) if low else G
                    for base in ((),ONE) if j else ((),):
                        for jp in range(m):
                            for js in range(m):
                                if min(jp,js)>top+1 or max(jp,js)>top+(2 if min(jp,js)==top+1 else 1): continue
                                n=fn.replace('S','(-1+S)') if low else fn
                                yield f'value {j}: {n}, P = value {jp} of {pn}, S = value {js} of {sn}; empty: {len(base)}',(base,P,S,H,jp,js)
    return cands
def case_rules(T,xs):
    B,C,K=T.S.maps() if hasattr(T.S,'maps') else M.MAPS[T.kind]()
    B=M.merge(B,xs); C=M.merge(C,xs); K=M.merge(K,xs); _,F=M.forms(False)
    R=[]
    for fn,lab,G in F:
        for kn,k,_ in (K if lab else [('',None,0)]):
            for bn,b,_ in B:
                for cn,c,_ in (C if 'S' in fn else [('-',lambda x:(),0)]):
                    if lab:
                        def H(x,b=b,c=c,k=k,G=G): return (b(x),c(x),k(x))
                    R.append((f'{fn}; P: {bn}; S: {cn}'+(f'; k: {kn}' if kn else ''),b,c,k,G))
    # tests: a label cut at 1, 2 or 3 values; equality of two parts
    tests=[]
    for kn,k,_ in K:
        for lo in (0,1,2): tests.append((f'{kn} > {lo}',lambda x,k=k,lo=lo:int(k(x)>lo)))
    for (n1,f1,_),(n2,f2,_) in itertools.combinations(C[:40],2):
        def eq(x,f1=f1,f2=f2):
            try: return int(f1(x)==f2(x))
            except (No,IndexError,ValueError): return 0
        tests.append((f'({n1}) = ({n2})',eq))
    d={}
    for n,t in tests:
        r=tuple(t(x) for x in xs); q=tuple(1-a for a in r)
        if len(set(r))>1 and r not in d and q not in d: d[r]=(n,t)
    return R,list(d.values())
def main():
    ap=argparse.ArgumentParser(); ap.add_argument('system'); ap.add_argument('--cases',type=int,default=0); ap.add_argument('--values',type=int,default=0)
    ap.add_argument('--seconds',type=float,default=60); ap.add_argument('--limit',type=int,default=300); ap.add_argument('--runs',type=int,default=150); ap.add_argument('--copies',type=int,default=4); a=ap.parse_args()
    sp=importlib.util.spec_from_file_location('system',a.system); S=importlib.util.module_from_spec(sp); sp.loader.exec_module(S)
    T=Table(S,50,a.limit,a.copies); T.descend(random.Random(2),a.runs); t0=time.time(); end=t0+a.seconds
    show=getattr(S,'show',str); print(f'{a.system}: {len(T.el)} elements up to size {T.size}, {len(T.runs)} more met on runs',flush=True)
    rng=random.Random(1); big=[S.sample(rng) for _ in range(300)] if hasattr(S,'sample') else []
    def report(out,stat):
        for look,v in out:
            nr=nb=0; bad=''
            t=time.time()
            for L in (T.runs,big):
                for x in L:
                    if time.time()-t>4: break
                    try: check(T,v,x); nr+=L is T.runs; nb+=L is big
                    except (Big,RecursionError): v.busy.clear()
                    except Need as n: bad=f'no rule yet for case {n.args[0]} at {show(x)}'; break
                    except Fail as f: bad=f'FAILS later: {f.why} at {show(f.x)}'; break
                if bad: break
            yield look,v,bad or f'passes ({nr} elements on runs, {nb} larger ones)',not bad
    if not a.values and not a.cases: ap.error('choose --values 1, 2 or 3, or --cases 2 or 3')
    if a.values:
        stat=dict(tried=0,why=collections.Counter(),size=collections.Counter(),far=(0,None,{}))
        out=dfs(T,T.el,lambda j,x:(j,),value_rules(T.kind,a.values),False,end,stat,40)
        ok=0
        for look,v,res,good in report(out,stat):
            ok+=good
            if good and ok<=4 or not good and not ok:
                print('  '+('FOUND' if good else 'passes on the table only')); [print('    '+n) for n,_ in look.values()]; print('    '+res)
        print(f'  {stat["tried"]} rules tried, {len(out)} pass on the table, {ok} everywhere tested'+(', TIME IS UP' if 'cut' in stat else ''))
        if not ok: print('  NOTHING FOUND; farthest:',stat['far'][0],show(stat['far'][1]),*stat['far'][2].values(),sep='\n    ')
        if not ok and a.values<3: sign(T,show); print(f'  Try --values {a.values+1}.')
    else:
        xs=T.lim[:200]; R,tests=case_rules(T,xs); print(f'  {len(R)} maps with formulas, {len(tests)} tests that divide the table',flush=True)
        # one case first: where do the best proposals fail?
        def rule(r):
            _,b,c,k,G=r
            return ((),(lambda x:(b(x),)),None,None,0,0) if 0 else r
        def ev(assign,test):
            memo={}; busy=set()
            def v(x):
                r=memo.get(x)
                if r is not None: return r
                z=T.case(x)
                if z[0]=='zero': memo[x]=(); return ()
                if z[0]=='fin':
                    r=max(A.add(v(y),ONE) for y in z[1]); memo[x]=r; return r
                key=test(x)
                if key not in assign: raise Need(key)
                if x in busy: raise Fail('taking apart does not end',x)
                if len(busy)>300: raise Big
                busy.add(x); _,b,c,k,G=assign[key]
                try:
                    try: p,s,q=b(x),c(x),k(x) if k else 0
                    except (No,IndexError,ValueError): raise Fail('a map is not defined',x)
                    if p==x or s==x or q<0: raise Fail('taking apart does not end',x)
                    r=G(v(p),v(s),q)
                finally: busy.discard(x)
                if len(r)>2000: raise Big
                memo[x]=r; return r
            v.busy=busy; v.memo=memo; return v
        tried=0; best=collections.Counter(); first={}; found=[]; cut=False; seenv=0
        def go(assign,test,i,memo,left):
            """returns the list of complete assignments"""
            nonlocal tried,cut
            v=ev(assign,test); v.memo.update(memo)
            while i<len(T.lim):
                if time.time()>end: cut=True; return
                x=T.lim[i]
                try: check(T,v,x)
                except Need as n:
                    if not left: return
                    groups={}
                    for r in R:
                        tried+=1; w=ev({**assign,n.args[0]:r},test); w.memo.update(v.memo)
                        try: check(T,w,x)
                        except (Fail,Need,Big,RecursionError): continue
                        # rules with the same values on the next elements are taken together
                        sig=[]
                        for y in T.lim[i:i+40]:
                            try: check(T,w,y); sig.append(w(y))
                            except Need: sig.append('?')
                            except Fail as f: sig.append('x'); break
                            except (Big,RecursionError): w.busy.clear(); sig.append('b')
                        if sig[-1]!='x' : groups.setdefault(tuple(sig),r)
                        if time.time()>end: cut=True; return
                    for r in groups.values():
                        go({**assign,n.args[0]:r},test,i,v.memo,left-1)
                        if cut or len(found)>=4: return
                    return
                except Fail as f: best[i]+=1; first.setdefault(i,(x,dict(assign),f.why)); return
                except (Big,RecursionError): v.busy.clear()
                i+=1
            found.append((dict(assign),v))
        go({},lambda x:0,0,{},1); one=len(found); print(f'  one case: {one} found, {tried} tried',flush=True)
        if not one:
            # order the tests: good ones divide the elements so that on each side some one-case proposal does well
            ys=[y for y in T.lim[:60]]; good=[]; t1=time.time()
            for r in R:
                if time.time()-t1>a.seconds/4: break
                w=ev({0:r},lambda x:0); g=0
                for i,y in enumerate(ys):
                    try: check(T,w,y); g|=1<<i
                    except (Fail,Need,Big,RecursionError): w.busy.clear()
                good.append(g)
            good=sorted(set(good),key=lambda g:-bin(g).count('1'))
            def score(t):
                m=sum(1<<i for i,y in enumerate(ys) if t(y)); o=((1<<len(ys))-1)&~m
                return sum(max(bin(g&c).count('1') for g in good)/bin(c).count('1') for c in (m,o) if c)
            tests.sort(key=lambda nt:-score(nt[1]))
            print('  best tests: '+' | '.join(f'{n} ({score(t):.2f} of 2)' for n,t in tests[:3]),flush=True)
            comb=[(n,t) for n,t in tests]
            if a.cases>2: comb+=[(n1+' ; '+n2,lambda x,t1=t1,t2=t2:(t1(x),t2(x))) for (n1,t1),(n2,t2) in itertools.combinations(tests[:40],2)]
            done=0
            for n,t in comb:
                if cut: break
                m=len(found); go({},t,0,{},a.cases if a.cases<3 else 4); done+=1
                for f in found[m:]: f[0]['test']=n
                if found: break
            print(f'  {done} of {len(comb)} tests used, {tried} rules tried'+(', TIME IS UP' if cut else ''))
        ok=0
        for assign,v in found:
            look=assign; 
            for _,_,res,good in report([(look,v)],None):
                ok+=good; print('  '+('FOUND' if good else 'passes on the table only')+(f'   test: {assign["test"]}' if 'test' in assign else ''))
                for k,r in assign.items():
                    if k!='test': print(f'    case {k}: {r[0]}')
                print('    '+res)
        if not ok:
            print('  NOTHING FOUND')
            if first:
                i=max(first); print(f'  farthest: element {i} of {len(T.lim)}, {show(first[i][0])}: {first[i][2]}')
                for k,r in first[i][1].items(): print(f'    case {k}: {r[0]}')
    if a.cases and not ok: sign(T,show); print('  Try --values 2 or 3.')
    print(f'  {time.time()-t0:.0f} s')
if __name__=='__main__': main()
