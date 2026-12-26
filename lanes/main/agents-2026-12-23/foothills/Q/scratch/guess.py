"""are the guessed ranks right where a formula is known?"""
import sys; sys.path[:0]=['.','systems','scratch']
import findvalues as F, findmaps as M, hydra_right, hydra_up2, worms
def e(t):
    r=()
    for y in t: r=F.mulw(F.A.add(r,F.ONE),e(y))
    return r
def d(t):
    r=()
    for y in t: r=F.A.add(F.A.add(r,F.ONE),e(y))
    return r
up=lambda t:__import__('functools').reduce(lambda r,y:F.A.add(r,(d(y),)),t,())
usual=lambda t:__import__('functools').reduce(lambda r,y:F.A.add(r,(usual(y),)),t,())
def O(x):
    if x==(): return ()
    if 0 not in x: return (O(tuple(a-1 for a in x)),)
    i=F.M_last(x); return F.A.add(O(x[:i]),(O(tuple(a-1 for a in x[i+1:])),))
for name,S,f in (('hydra_right',hydra_right,usual),('hydra_up2',hydra_up2,up),('worms',worms,O)):
    T=M.Table(S,50,196,4); ok=bad=no=0
    for x in T.el:
        g,_=F.guesses(T,20000,.5)
        try: r=g(x)
        except (F.Big,RecursionError): r=None
        if r is None: no+=1
        elif r==f(x): ok+=1
        else: bad+=1; print('wrong',x,F.A.show(r),F.A.show(f(x)))
    print(name,'right',ok,'wrong',bad,'not decided',no)
