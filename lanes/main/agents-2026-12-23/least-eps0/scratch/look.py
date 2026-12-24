from inv import *
p=base+((0,1,2,3,4),(2,4,5))
for k in range(521): p=nxt(p)
print(len(p)); print(" ".join(f"{i+1}:{','.join(map(str,s))}" for i,s in enumerate(p[:130])))
F=[(i+1,s) for i,s in enumerate(p) if len(s)==5]
print(len(F),F[:40])
from collections import Counter
print(Counter(len(s) for s in p))
print("012-type 4:",[ (i+1,s) for i,s in enumerate(p) if len(s)==4 and s[0]==0][:20])
C={s[2] for _,s in F}
H=[(i+1,s) for i,s in enumerate(p) if len(s)>=4 and s[0] in C]
print(len(H),H[:20])
q=Counter((s[0],s[1]) for _,s in F); print(q.most_common(10))
