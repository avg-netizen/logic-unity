"""instrumented completion: laws on marks, on random diagrams below D"""
import sys,random,collections,time
sys.path.insert(0,'/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/matrix-tapes/scratch')
import iblp; from iblp import *
st=collections.Counter(); ex={}
def note(k,o=None):
    st[k]+=1
    if o is not None and (k not in ex or len(o[0])<len(ex[k][0])): ex[k]=o
def lim(X,x): l,a,_=X[x-1]; return a[len(a)-l]
def markc2(X,book,r):
    l,a,mk=r; m=len(a); bs=[b for b in mk if b in a]
    acts=[]
    for b in bs:
        k=a.index(b)+1
        if not k>m-l: note('Mk: mark not above pivot',(X,r,b))
        if k>=m: note('mark at top',(X,r,b))
        if m>2*l: note('mark in long row',(X,r,b))
        if k<=l: st['mark without source']+=1; continue
        lb,ab,_=X[b-1]
        if len(ab)!=2*lb-1: note('M4: marked row not short',(X,r,b))
        t=tr(X,r,b)
        if t is None: note('M3: trace undefined',(X,r,b)); continue
        v=t[-2]; s=book[v-1]; x=a[k-l]
        # in a hybrid row M2' is about the old lim(v); check the new
        if lim(X,v)>x: note('M2 fails',(X,r,b))
        if not s: continue
        ok3=all(t[-j+1]+1 in X[t[-j]-1][1] for j in range(3,len(t)+1))
        st['event len %d %s'%(len(t),'ok3' if ok3 else 'cond3 fails')]+=1
        if not ok3: note('cond3',(X,r,b,t,s))
        sizes=[len(book[u-1]) for u in t[:-1]]
        if ok3 and len(set(sizes))>1: st['sizes differ']+=1
        if ok3 and min(sizes)<len(s): note('rec smaller',(X,r,b,t,s,sizes))
        nx=a[k] 
        if nx<=b+len(s): note('next point too low',(X,r,b,t,s))
        if any(z in a for z in s): note('s already there',(X,r,b,t,s))
        if max(s)>=x: note('s not below x',(X,r,b,t,s))
        if ok3:
            for i in range(1,len(s)+1):
                tt=[u+i for u in t[:-1]]+[sorted(s)[i-1]]
                if any(piv(X[tt[h]-1])!=tt[h+1] for h in range(len(tt)-1)): note('new trace wrong',(X,r,b,t,s,i))
    return r
orig=iblp.markc; orig_native=iblp.native
def markc3(X,book,r):
    markc2(X,book,r)
    for b in r[2]:       # definition 13 (3), which iblp.markc leaves out
        pass
    return orig(X,book,r)
iblp.markc=markc3
def native3(X,r,N):
    l,a,_=r; m=len(a)
    if m-2*l not in(-1,0,1) or (m==2*l-1 and l<3): note('type',(X,r,N))
    return orig_native(X,r,N)
iblp.native=native3
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); t0=time.time(); cap=int(sys.argv[3])
    while time.time()-t0<float(sys.argv[2]):
        X=rd(DD)
        for k in range(200):
            if len(X)<=3: break
            if piv(X[-1])<1: X=X[:-1]; continue
            Y=iblp.expandX(X,1)
            if Y is None: note('undef',(X,)); break
            if len(Y)>cap: Y=Y[:rng.randint(max(4,len(X)-3),min(len(Y),cap))]
            n0=len(X); X=Y; st['calls']+=1
            for r in range(max(4,n0-1),len(X)+1):      # laws (W) and (Full)
                l,a,_=X[r-1]; m=len(a); st['rows']+=1; way=[r]
                while way[-1]>0: way.append(X[way[-1]-1][1][-2])
                if not set(a)<=set(way): note('W',(X[:r],r))
                if m<=2*l and l>1 and X[a[m-l]-1][1][-2]>a[m-l-1]: note('Full',(X[:r],r))
    print(dict(st))
    for k,v in ex.items(): print('--',k,len(v[0]),shX(v[0])[:1500],'|',*[shX((o,)) if isinstance(o,tuple) and len(o)==3 and isinstance(o[1],tuple) else o for o in v[1:]])
