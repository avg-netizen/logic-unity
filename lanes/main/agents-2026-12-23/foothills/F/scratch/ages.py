# Test: patterns of size <= 4 of (sum of components, f) against the prediction from the word of widths.
import itertools, random
def comp(widths):          # blocks of nondecreasing widths; block n -> block n+1 by a random increasing injection
    B=[];n=0
    for w in widths: B.append(list(range(n,n+w))); n+=w
    f={}
    for a,b in zip(B,B[1:]):
        for x,y in zip(a,sorted(random.sample(b,len(a)))): f[x]=y
    return n,f
def struct(word,L):        # letter 0: a fixed point; k>0: a component with sup of widths k
    n=0;f={}
    for k in word:
        if k==0: f[n]=n;n+=1
        else:
            w=sorted(random.randint(1,k) for _ in range(2))+[k]*L
            m,g=comp(w)
            f.update({x+n:y+n for x,y in g.items()});n+=m
    return n,f
def pats(n,f,s):
    out=set()
    for r in range(1,s+1):
        for c in itertools.combinations(range(n),r):
            ix={x:i for i,x in enumerate(c)}
            out.add((r,tuple(sorted((i,ix[f[x]]) for i,x in enumerate(c) if x in f and f[x] in ix))))
    return out
S=4
def T(k,L): n=k*L; return n,{x:x+k for x in range(n-k)}
wd={}
for k in range(1,5):
    for p in pats(*T(k,7 if k<3 else 5),S): wd.setdefault(p,k)
def wordof(p):
    r,E=p; loops=[i for i,j in E if i==j]; w=[]; seg=[]
    def flush():
        if seg:
            ix={x:i for i,x in enumerate(seg)}
            q=(len(seg),tuple((ix[i],ix[j]) for i,j in E if i in ix and j in ix))
            if q not in wd: return False
            w.append(wd[q]); seg.clear()
        return True
    for i in range(r):
        if i in loops:
            if not flush(): return None
            w.append(0)
        else: seg.append(i)
    if any((i in loops)!=(j in loops) for i,j in E): return None
    # an edge over a loop is impossible
    if any(i<l<j for i,j in E for l in loops): return None
    return w if flush() else None
def below(w,u):
    i=0
    for a in u:
        if i<len(w) and ((w[i]==0)==(a==0)) and w[i]<=a: i+=1
    return i==len(w)
allp=[]
for r in range(1,S+1):
    prs=[(i,j) for i in range(r) for j in range(i,r)]
    for m in range(r+1):
        for E in itertools.combinations(prs,m):
            if len({i for i,j in E})==m and len({j for i,j in E})==m and all(a[1]<b[1] for a,b in zip(E,E[1:])): allp.append((r,E))
random.seed(1); bad=0; N=0
for t in range(60):
    word=[random.choice([0,0,1,2,3]) for _ in range(random.randint(1,4))]
    A=pats(*struct(word,5),S)
    for p in allp:
        w=wordof(p); pred=w is not None and below(w,word)
        N+=1
        if pred!=(p in A): bad+=1; print('BAD',word,p,w,pred) if bad<8 else 0
print('patterns',len(allp),'comparisons',N,'bad',bad)
