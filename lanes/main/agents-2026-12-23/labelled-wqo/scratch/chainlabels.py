"""Families P_n with two labels on the points of the chain (0, 1) and one kind of leaf (9), made for the case that stops the cut:
in one branch, points of the chain with label 1 above them and points without it alternate.
P_n = rounds i=0..n-1: go down to a level; push points 0; set leaves; then an item: a point 1, over it inner rounds j (a point 0 or 1 on it, and a
leaf that goes out of the item with some reach), possibly nested; then back to the level before the item, or stay in it.
Levels, numbers and reaches are functions of (i, j, n). Order: a covering keeps the order, both labels, the leaf kind and <=_2.
Asks: is some P_m covered by P_n, m<n<=TOP?   Usage: chainlabels.py SEED COUNT TOP"""
import random,sys,time
from deficits import covers,Out
NAMES=['c','i','n-i','i/2','(n-i)/2','n','min','alt','sq','j','i-j','n-j','par']
def fn(rng,hi=2):
    k=rng.choice(NAMES); c=rng.randint(0,hi); s=rng.choice([0,0,1])
    def f(i,j,n):
        return max(0,{'c':c,'i':i,'n-i':n-i,'i/2':i//2,'(n-i)/2':(n-i)//2,'n':n,'min':min(i,n-i),'alt':(i%2)*i,'sq':(i*i)%(n+1),'j':j,'i-j':i-j,'n-j':n-j,'par':(i+j)%2}[k]+s)
    return f,(k,c,s)
def family(rng):
    down=(rng.choice('ba'),)+fn(rng); push=fn(rng); lab=fn(rng,1); pre=(rng.choice('ba'),)+fn(rng); inner=fn(rng); il=fn(rng,1)
    outs=[(rng.choice('ba'),)+fn(rng) for _ in range(rng.randint(1,2))]
    keep=rng.choice([0,0,0,1]); nest=rng.random()<.4; hang=rng.random()<.6; when=fn(rng,1); refl=rng.choice([0,0,1])
    def P(n):
        out=[];st=[]
        lev=lambda d,v:st[:v] if d=='b' else st[:max(0,len(st)-v)]
        def pt(l): out.append((l,frozenset(st))); st.append(len(out)-1)
        def leaf(s): out.append((9,frozenset(s)))
        for i in range(n):
            st[:]=lev(down[0],down[1](i,0,n))
            for j in range(max(1,min(push[0](i,0,n),3))): pt(lab[0](i,j,n)%2 if refl else 0)
            if hang: leaf(lev(pre[0],pre[1](i,0,n)))
            if when[0](i,0,n)%2 or when[1][0]=='c':
                base=len(st); full=list(st); pt(1); top=len(st)
                for j in range(min(inner[0](i,0,n),4)):
                    if not nest: st[:]=st[:top]
                    pt(il[0](i,j,n)%2)
                    for d,f,_ in outs:
                        v=f(i,j,n); leaf(full[:v] if d=='b' else full[:max(0,len(full)-v)])
                st[:]=st[:top]; pt(0)      # closes the item: a point above the point 1
                if not keep: st[:]=full
        return out
    return P,(down[0],down[2],push[1],pre[0],pre[2],inner[1],il[1],[(d,g) for d,_,g in outs],keep,nest,hang,when[1],refl)
if __name__=='__main__':
    sys.setrecursionlimit(20000)
    rng=random.Random(int(sys.argv[1])); N,top=map(int,sys.argv[2:4]); t0=time.time(); hist={}; none=[]; und=0
    for _ in range(N):
        P,d=family(rng); Ps=[P(n) for n in range(1,top+1)]; res=None; un=False
        for b in range(1,top):
            for a in range(b):
                try:
                    if covers(Ps[a],Ps[b]): res=(a+1,b+1); break
                except Out: un=True
            if res: break
        if res: hist[res[1]]=hist.get(res[1],0)+1
        elif un: und+=1
        else: none.append(d)
    print('families',N,'first covering at n =',dict(sorted(hist.items())),'undecided',und,'none',len(none),'s',round(time.time()-t0,1))
    for d in none[:6]: print('  NONE',d)
