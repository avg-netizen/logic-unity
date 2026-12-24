# ordinals < w^3 as (a,b,c) = w^2 a + w b + c; brute force: how the minimal copies change with alpha (a search for examples, no proof)
import itertools,sys
E=3
def add(x,y):
    for i in range(E):
        if y[i]: return x[:i]+(x[i]+y[i],)+y[i+1:]
    return x
def sub(x,y): # x-y for y<=x : y+z=x
    for i in range(E):
        if x[i]!=y[i]: return (0,)*i+(x[i]-y[i],)+x[i+1:]
    return (0,)*E
def theta(i,j): # end condition: i + (j-i)*w <= alpha
    d=sub(j,i)
    for t in range(E):
        if d[t]:
            if t==0: return (9,9,9)
            return add(i,(0,)*(t-1)+(1,)+(0,)*(E-t))
    return i
C=int(sys.argv[2]) if len(sys.argv)>2 else 2
ords=[o for o in itertools.product(range(C+1),repeat=E)]
ALPH=[(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,3,0),(1,0,0),(1,0,1),(1,1,0),(1,2,0),(2,0,0),(2,1,0),(3,0,0),(9,9,8)]
def run(m):
    tuples=[(((0,)*E,)+t) for t in itertools.combinations(ords[1:],m-1)]
    prs=[(i,j) for i in range(m) for j in range(i,m)]
    maps=[]
    for r in range(1,m+1):
        for dom in itertools.combinations(range(m),r):
            for im in itertools.combinations(range(m),r):
                if all(a<=b for a,b in zip(dom,im)) and dom!=im: maps.append(tuple(zip(dom,im)))
    best=[]
    for M in maps:
        cp=[]
        for t in tuples:
            if all(add(t[j],sub(t[i2],t[i]))<=t[j2] for (i,j) in M for (i2,j2) in M if i<=i2):
                th=max([theta(t[i],t[j]) for i,j in M]+[add(t[-1],(0,0,1))]); cp.append((th,t))
        fr=[]
        for al in ALPH:
            c=[t for th,t in cp if th<=al]
            mn=[t for t in c if not any(s!=t and all(a<=b for a,b in zip(s,t)) for s in c)]
            fr.append(mn)
        ne=[f for f in fr if f]
        ds=[]
        for f in ne:
            if not ds or ds[-1]!=f: ds.append(f)
        if len(ds)>1: best.append((M,[(al,f) for al,f in zip(ALPH,fr)]))
    return best
m=int(sys.argv[1])
b=run(m); print(m,"patterns whose nonempty lists differ:",len(b))
for M,f in b[:int(sys.argv[3]) if len(sys.argv)>3 else 4]:
    print(M); last=None
    for al,x in f:
        if x!=last: print("   from",al,x); last=x
