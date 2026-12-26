# A control for cases: the first letter is a mark that never changes. Mark 0: the rest is a worm.
# Mark 1: the last letter a > 0 is replaced by n+1 letters a-1, and nothing before it is copied.
import itertools,os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import worms as W
KIND='word'
def elements(n): return [(m,)+y for m in (0,1) for y in itertools.product(range(3),repeat=n-1)]
def calls(x,n):
    if len(x)<2: return []
    if x[0]==0: return [x[:1]+y for y in W.calls(x[1:],n)]
    return [x[:-1]+((x[-1]-1,)*(n+1) if x[-1] else ())]
def inside(x): return x!=() and x[0]<2
def sample(r): return (r.randrange(2),)+tuple(r.randrange(4) for _ in range(r.randint(4,6)))
def maps():      # the built-in maps, applied behind the mark; the mark is put back
    import findmaps as M
    B,C,K=M.word_maps()
    def on(f): return lambda x:x[:1]+f(x[1:])
    return [(n,on(f)) for n,f in B if 'last' in n or n=='nothing'],[(n,on(f)) for n,f in C if 'last' in n or n=='nothing'],[('the mark',lambda x:x[0])]+[(n,lambda x,f=f:f(x[1:])) for n,f in K]
