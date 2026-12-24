# five.py: the 405 tapes with 5 rows that a finished search puts outside OrdC (census), sorted by what is known on their rank
import collections
rows=lambda l:[(tuple(map(int,r.split('/')[0].split(','))),int(r.split('/')[1])) for r in l.split()[1:]]
T=[rows(l) for l in open('../../outside/scratch/out5.in') if l.strip()]
low=lambda P:all(len(r)<=4 for r,_ in P[:-1])
succ=lambda P:any(r[:3]==(0,1,2) and len(r)==5 for r,_ in P)
stem=lambda P:P[2][0]==(0,1,2,3,4)
C=collections.Counter()
for P in T:
    k='low' if low(P) else 'stem' if stem(P) else 'row (0,1,2,x,y), third row short' if succ(P) else 'no row (0,1,2,x,y)'
    C[k]+=1
    if k not in('low',): C[k,'last row (0,1,2,..)/3' if P[-1][0][:3]==(0,1,2) and P[-1][1]==3 else 'other last row']+=1
for x in C.items(): print(x)
sh=lambda P:' '.join(','.join(map(str,r))+'/%d'%l for r,l in P[2:])
for P in T:
    if stem(P): print(sh(P))
