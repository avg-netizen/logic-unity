"""Second search for labelled-wqo-4: P_n is made by a random program with nested loops (depth <=3), steps: go down to a level, push a chain
point with label 0/1, set a leaf at a level, open an item (go back to the level before it at its end).  Levels are linear in the loop
variables and n, from below or from above, or relative to the start of an open item.  Usage: chainprog.py SEED COUNT TOP"""
import random,sys,time
from deficits import covers,Out
def lin(rng,d):
    t=[rng.choice([0,0,0,1,1,-1]) for _ in range(d)]; m=rng.choice([0,0,1]) ; c=rng.choice([0,0,1,2])
    return (tuple(t),m,c)
def ev(l,vs,n): return max(0,sum(a*b for a,b in zip(l[0],vs))+l[1]*n+l[2])
def prog(rng,d,size):
    out=[]
    for _ in range(rng.randint(2,4)):
        k=rng.random()
        if k<.22 and d<3: out.append(('loop',lin(rng,d) if d else ((),1,0),prog(rng,d+1,size)))
        elif k<.40 and d<3: out.append(('item',rng.randint(0,1),prog(rng,d,size) if size>0 and d else []))
        elif k<.62: out.append(('leaf',rng.choice('baa'),lin(rng,d)))
        elif k<.74: out.append(('down',rng.choice('baa'),lin(rng,d)))
        else: out.append(('pt',rng.choice([0,0,1])))
    return out
def run(pr,n,cap=70):
    out=[];st=[]
    def lev(w,v): return v if w=='b' else max(0,len(st)-v)
    def go(p,vs):
        for x in p:
            if len(out)>cap: return
            if x[0]=='loop':
                for i in range(ev(x[1],vs,n)): go(x[2],vs+(i,))
            elif x[0]=='item':
                full=list(st); out.append((x[1],frozenset(st))); st.append(len(out)-1); go(x[2],vs)
                # restore only what is still open
                k=0
                while k<len(full) and k<len(st) and st[k]==full[k]: k+=1
                st[k:]=[]; out.append((0,frozenset(st)));
            elif x[0]=='leaf': out.append((9,frozenset(st[:lev(x[1],ev(x[2],vs,n))])))
            elif x[0]=='down': del st[lev(x[1],ev(x[2],vs,n)):]
            else: out.append((x[1],frozenset(st))); st.append(len(out)-1)
    go(pr,()); return out if len(out)<=cap else None
if __name__=='__main__':
    sys.setrecursionlimit(20000)
    rng=random.Random(int(sys.argv[1])); N,top=map(int,sys.argv[2:4]); t0=time.time(); hist={}; none=[]; late=[]; done=0; und=0; tries=0
    while done<N:
        tries+=1; pr=prog(rng,0,2)
        if not any(x[0]=='loop' for x in pr): continue
        Ps=[]
        for n in range(1,top+1):
            q=run(pr,n)
            if q is None: break
            Ps.append(q)
        if len(Ps)<3 or len(Ps[-1])<=len(Ps[0]): continue
        labs={l for l,_ in Ps[-1]}
        if labs!={0,1,9}: continue
        done+=1; res=None; un=False
        for b in range(1,len(Ps)):
            for a in range(b):
                try:
                    if covers(Ps[a],Ps[b]): res=b+1; break
                except Out: un=True
            if res: break
        if res:
            hist[res]=hist.get(res,0)+1
            if res>=5: late.append((res,pr))
        elif un: und+=1
        else: none.append((len(Ps),[len(p) for p in Ps],pr))
    print('families',N,'first covering at n =',dict(sorted(hist.items())),'undecided',und,'none',len(none),'s',round(time.time()-t0,1))
    for x in none[:5]: print('  NONE',x)
    for x in late[:5]: print('  LATE',x)
