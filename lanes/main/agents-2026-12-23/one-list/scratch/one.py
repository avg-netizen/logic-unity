# (1) One point: a middle gap shows only whether it is empty, if a gap below it is infinite (here: at least as long as the names).
from gaps import least,le,cmp
def show(eq,g,h,m,Lm):
    a,b,c,bad=cmp(eq,g,h,m,Lm); print('points',m,'terms <=',Lm,'beta',eq,'gaps',g,h,'types',a,b,'common',c,'order different',len(bad),flush=True)
print('lowest gap long, middle gap 1,2,3: expected no difference')
show((1,1),[4,1,1],[4,2,1],1,4); show((1,1),[4,1,2],[4,3,2],1,4); show((2,1),[4,1,1],[4,2,1],1,4); show((1,2),[4,1,1],[4,2,1],1,4); show((1,1,1),[4,1,1,1],[4,2,2,1],1,4); show((1,1),[4,1,1],[5,2,3],1,4)
show((1,1),[5,1,1],[5,2,1],1,5)
print('middle gap 0 against 1: expected a difference')
show((1,1),[4,0,1],[4,1,1],1,4)
print('lowest gap finite: expected a difference, if the names are long enough')
show((1,1),[0,1,1],[0,2,1],1,4); show((1,1),[1,1,1],[1,2,1],1,5)
# (2) The claim in the proof: if the lowest gap is long enough, the least point of a type has at most one exponent that is neither a term of beta nor in the lowest gap,
# and this one is the first element of its gap.
from gaps import world
def shape(eq,g,Lm):
    N,B=world(eq,g); L=least(eq,g,1,Lm); bs=sorted(set(B)); low=min(bs); bad=0
    for t,(p,) in L.items():
        ex=sorted(set(e for e in p if e not in bs and e>low))
        if len(ex)>1 or any(e-1 not in bs for e in ex): bad+=1
    print('shape of least points: beta',eq,'gaps',g,'terms <=',Lm,'types',len(L),'exceptions',bad,flush=True)
print('least points')
for eq,g,Lm in [((1,1),[4,2,2],4),((2,1),[4,3,2],4),((1,2),[4,2,3],4),((1,1,1),[4,2,2,2],4),((1,1),[5,2,2],5)]: shape(eq,g,Lm)
print('the same with a short lowest gap: exceptions expected'); shape((1,1),[1,3,1],5)
