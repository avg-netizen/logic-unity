# update.py: the updated table from the class files of the census: open tapes whose first rows are in out4, or a five-row beginning that passes `stays` (pass5.txt)
import collections
C='census/scratch/'
def rd(f,n):
    V={}
    for l in open(C+f):
        p=l.split(' -> ')[0].split()
        if len(p)<7: continue
        t=tuple(p[6:]); assert len(t)==n
        k='in' if '1' in p[0] else 'out' if p[0]=='00000' else 'open-'+('limit' if p[1]=='l' else 'chain')
        if t not in V or V[t].startswith('open'): V[t]=k
        elif not k.startswith('open'): assert k==V[t],(t,k,V[t])
    return V
b=('0,1,2/1','0,1,2,3/1'); O4={b+(x,'0,1,2,3,4,5/3') for x in ('1,3,4/1','0,1,3,4/1','2,3,4/1','1,2,3,4/1')}
ps=[l.split() for l in open('outside/scratch/pass5.txt')]
P5={b+tuple(w[w.index(next(x for x in w if x.startswith('cuts')))+1:][-3:]) for w in ps if 'stays=true' in w}
A5={b+tuple(w[-3:]) for w in ps}; un={b+tuple(w[-3:]) for w in ps if 'stable=false' in w}
print('tested',len(A5),'pass',len(P5),'not stable',len(un))
V4=rd('k4.txt',4); V5=rd('k5.all',5); V6=rd('k6.all',6) if 0 else None
def tot(V): return dict(collections.Counter(V.values()))
print(4,tot(V4)); print(5,tot(V5)); print('over out4, five rows',collections.Counter(k for t,k in V5.items() if t[:4] in O4))
V6=rd('k6.all',6); print(6,len(V6),tot(V6))
print('over out4, six rows',collections.Counter(k for t,k in V6.items() if t[:4] in O4))
print('over a passing five-row beginning',collections.Counter(k for t,k in V6.items() if t[:5] in P5))
hit=lambda t:t[:4] in O4 or t[:5] in P5
print('union',collections.Counter(k for t,k in V6.items() if hit(t)))
N=collections.Counter('out' if hit(t) and k.startswith('open') else k for t,k in V6.items()); print('new',N, 'not known',N['open-limit']+N['open-chain'])
print('of the 14 with an open search: over out4',sum(1 for t in A5-P5-un if t[:4] in O4),len(A5-P5-un))
print('covered over an outside five-row beginning',sum(1 for t,k in V6.items() if k=='in' and V5[t[:5]]=='out'), 'beginnings',len({t[:5] for t,k in V6.items() if k=='in' and V5[t[:5]]=='out'}))
print('open six-row tapes by reason after',N)
print('covered over open4/long',collections.Counter((V4[t[:4]],k) for t,k in V6.items() if V4[t[:4]]!='in'))
