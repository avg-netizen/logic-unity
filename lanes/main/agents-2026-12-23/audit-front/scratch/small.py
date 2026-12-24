"""Second reader's own computation (not the author's fronts.py).
Ordinals below w^3 are triples (a2,a1,a0) = w^2*a2 + w*a1 + a0. A copy along alpha, by the inequalities of `Cop`.
Lists the minimal copies among coefficients <= K. This is a search in a box, no proof."""
from itertools import combinations, product
K=3
def add(x,y):
    for i in range(3):
        if y[i]: return x[:i]+(x[i]+y[i],)+y[i+1:]
    return x
def sub(b,a):            # the c with a + c = b, for a <= b
    for i in range(3):
        if a[i]!=b[i]: return (0,)*i+(b[i]-a[i],)+b[i+1:]
    return (0,0,0)
def cop(D,al,r):
    m,maps=D
    if any(x>=al for x in r): return False
    for M in maps:
        for (i,j) in M:
            if i>j or add(r[j],sub(al,r[i]))>al: return False
            for (i2,j2) in M:
                if i<=i2 and add(r[j],sub(r[i2],r[i]))>r[j2]: return False
    return True
box=sorted(product(range(K+1),repeat=3))
def minimal(D,al):
    cs=[r for r in combinations([x for x in box if x<al and x[0]==0],D[0]) if cop(D,al,r)]
    return [r for r in cs if not any(s!=r and all(a<=b for a,b in zip(s,r)) for s in cs)]
def show(x):
    t=[f"{c}" if n=='' else n+(f"*{c}" if c>1 else '') for c,n in zip(x,('w^2','w','')) if c]
    return '+'.join(t) or '0'
W={'w':(0,1,0),'w*2':(0,2,0),'w*3':(0,3,0),'w^2':(1,0,0)}
P={'exD':(4,[[(0,1),(3,3)],[(2,3)]]),'E':(3,[[(0,1),(2,2)],[(1,2)]]),'no maps':(4,[])}
for n,D in P.items():
    for a,al in W.items(): print(n,'along',a,':',[', '.join(map(show,r)) for r in minimal(D,al)])
