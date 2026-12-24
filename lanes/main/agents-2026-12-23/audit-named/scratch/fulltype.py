# Help for the lane named-rep: closed sets = 0, stops, preimages of S; pattern = the full type (ranks of the steps, graph of S, which points are values of S).
# Is the pointwise minimum of all copies of a type (in a box) again a copy?
import itertools, sys
N=int(sys.argv[2]); INF=[100,101,102]
def add(a,b):
    if not b: return a
    return tuple(t for t in a if t>=b[0])+b
def run(name,beta,h,steps):
    ex=list(range(N))+INF; H=lambda e: e if e>=100 else h(e)
    inv={h(e):e for e in range(N)}; inv.update({e:e for e in INF})
    S=lambda x: add(beta,tuple(H(e) for e in x))
    def pre(y):  # the x with S x = y, or None
        for m in range(len(y)+1):
            t=y[m:]
            if all(e in inv for e in t):
                x=tuple(inv[e] for e in t)
                if S(x)==y: return x
        return None
    types={}
    for n in range(1,steps+1):
        for e in itertools.product(range(n),repeat=n):
            r=max(e)+1
            if set(e)!=set(range(r)): continue
            for V in itertools.combinations(ex,r):
                x=[()]
                for s in e: x.append(add(x[-1],(V[s],)))
                p=[pre(y) for y in x]
                if any(q is not None and q not in x for q in p): continue
                key=(n,e,tuple(-1 if q is None else x.index(q) for q in p))
                types.setdefault(key,[]).append(x)
    bad=[]
    for k,c in types.items():
        m=[min(x[i] for x in c) for i in range(k[0]+1)]
        if m not in c: bad.append((k,m,c[:3]))
    print(name,len(types),"types,",len(bad),"without least copy"); [print("  ",b) for b in bad[:3]]; sys.stdout.flush()
st=int(sys.argv[1])
run("1+x",(0,),lambda e:e,st); run("w+x",(1,),lambda e:e,st); run("w^2+w+1+x",(2,1,0),lambda e:e,st)
run("w*x",(),lambda e:e+1,st); run("w^3*x",(),lambda e:e+3,st); run("1+w*x",(0,),lambda e:e+1,st); run("w+w*x",(1,),lambda e:e+1,st)
run("h=2n",(),lambda e:2*e,st); run("h=2n+1",(),lambda e:2*e+1,st); run("w+1, h=2n",(1,0),lambda e:2*e,st); run("w^2+1, h=2n+1",(2,0),lambda e:2*e+1,st)
run("h=n for n<2, else n+2",(),lambda e:e if e<2 else e+2,st); run("w^2, same h",(2,),lambda e:e if e<2 else e+2,st)
