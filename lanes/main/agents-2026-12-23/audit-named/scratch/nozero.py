# Least copies of the level with one named map S = beta + (h on exponents), with and without "copies start at 0".
# Ordinals: tuples of exponents, nonincreasing; exponents 0..N-1 finite, 100.. infinite (fixed by S). Box: x0 has at most T terms.
# A pattern: ranks e of the steps, list of pairs (i,j) meaning S x_i = x_j. A pattern fails in the box if the pointwise minimum of its copies is no copy.
import itertools, sys
N=7; INF=[100,101]; T=3
def add(a,b):
    if not b: return a
    return tuple(t for t in a if t>=b[0])+b
def run(name,beta,h,steps,zero):
    ex=list(range(N))+INF
    H=lambda e: e if e>=100 else h(e)
    S=lambda x: add(beta,tuple(H(e) for e in x))
    starts=[()] if zero else [t for k in range(T+1) for t in itertools.combinations_with_replacement(sorted(ex,reverse=True),k)]
    bad=[]
    for n in range(1,steps+1):
        for e in itertools.product(range(n),repeat=n):
            r=max(e)+1
            if set(e)!=set(range(r)): continue
            copies=[]
            for V in itertools.combinations(ex,r):
                for x0 in starts:
                    x=[x0]
                    for s in e: x.append(add(x[-1],(V[s],)))
                    G=frozenset((i,j) for i in range(n+1) for j in range(n+1) if S(x[i])==x[j])
                    copies.append((x,G))
            seen=set()
            for _,G0 in copies:
                for k in range(1,min(3,len(G0))+1):
                    for G in itertools.combinations(sorted(G0),k): seen.add(G)
            for G in sorted(seen,key=len):
                c=[x for x,g in copies if set(G)<=g]
                m=[min(x[i] for x in c) for i in range(n+1)]
                if m not in c: bad.append((n,e,G,m,sorted(c)[:3]))
    print(name,"zero" if zero else "free",len(bad),"patterns without least copy"); [print("   steps",b[0],"ranks",b[1],"pairs",b[2],"min",b[3],"some copies",b[4]) for b in bad[:4]]
    sys.stdout.flush()
st=int(sys.argv[1])
for z in (True,False):
    run("1+x",(0,),lambda e:e,st,z)
    run("w+x",(1,),lambda e:e,st,z)
    run("w*x",(),lambda e:e+1,st,z)
    run("h(0)=0, h(n)=n+1",(),lambda e:e if e==0 else e+1,st,z)
    run("1+w*x",(0,),lambda e:e+1,st,z)
    run("h(n)=n for n<2, else n+1",(),lambda e:e if e<2 else e+1,st,z)
    run("1+that",(0,),lambda e:e if e<2 else e+1,st,z)
    run("identity",(),lambda e:e,st,z)
