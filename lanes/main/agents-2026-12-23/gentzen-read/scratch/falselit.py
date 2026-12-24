# second reader: does the step lemma of gentzen-rca/PLAN.md hold when an induction has a FALSE closed literal as conclusion?
import sys
src=open(sys.argv[1]).read().split("count={}; nodes=0;")[0]
fix=len(sys.argv)>2 and sys.argv[2]=='fix'
if fix:   # need1 leaves out false closed literals also at the conclusion of an induction
    old="if k=='ind': return frozenset({nf(inst(0,d[3],d[1]))})|"
    assert src.count(old)==1
    src=src.replace(old,"if k=='ind': return frozenset(nf(L) for L in [inst(0,d[3],d[1])] if not false(L))|")
exec(src); count={}
one=S(Z); A=('!',('b',0),('b',0))                # A(x) is x != x
r0=('ax',1,Z,Z,Z,Z)                              # 0=0
ind=('ind',A,7,one,r0,r0)                        # conclusion 1 != 1, premises do not contain A
d=('K',('=',one,one),('ax',1,Z,one,Z,Z),ind)     # cut on 1=1
print("ok",ok(d),"closed",not free(d),"need(ind)",set(need(ind)),"need(d)",set(need(d)))
print("rd",rd(d)[0])
try: check(d); print("step lemma holds here")
except AssertionError as e: print("STEP LEMMA FAILS:",e)
# random trees with inductions on arbitrary formulas and arbitrary premises
random.seed(5); old_rdv=rdv; bad={}; steps=0
def rdv(n):
    if n>0 and random.random()<.3:
        fresh[0]+=1; a=fresh[0]; A=rf(1,1) if random.random()<.4 else (random.choice('=!'),rt(1,1),rt(1,1))
        C=inst(0,('f',a),A); D=inst(0,S(('f',a)),A); T=inst(0,rt(1),A)
        prem=random.choice([rdv(n-1),('K',C,pf(C,n,0),pf(D,n,0)),pf(D,n,0)])
        e=('ind',A,a,rt(1),random.choice([pf(inst(0,Z,A),n,0),rdv(n-1)]),prem)
        C=inst(0,e[3],A)
        return e if random.random()<.5 else ('K',C,e,random.choice([pf(C,n,0),rdv(n-1)])) if random.random()<.5 else ('K',neg(C),random.choice([pf(C,n,0),rdv(n-1)]),e)
    return old_rdv(n)
for _ in range(6000):
    d=close(rdv(3))
    if not ok(d): continue
    if len(sys.argv)<=3:                  # with a third argument: no R in front, so that the kind Cut occurs
        for _ in range(dg(d)): d=('R',d)
    todo=[d]; b=0
    while todo and b<60:
        e=todo.pop(random.randrange(len(todo)))
        if size(e)>20000: continue
        r=rd(e)                               # not in the author's test: principal formula and witness are closed
        if r[0]!='Rep' and fv(r[1]) or r[0]=='Ex' and fv(r[2]): bad['open']=bad.get('open',0)+1
        try: todo+=check(e)
        except AssertionError as x: bad[str(x)]=bad.get(str(x),0)+1; break
        b+=1; steps+=1
print("random steps",steps,count,"failures",bad)
