# three counters: lower one, the later ones become anything. Rank w^2.a + w.b + c
VARS=3
def step(a,b,c,a2,b2,c2): return (a2==a)&(b2==b)&(c2+1==c) | (a2==a)&(b2+1==b) | (a2+1==a)
