# Hydra, trees of height <= 2 with at most 2 heads on each subtree, ANY head may be cut, any number of copies.
# a, b, c = number of subtrees with 2, 1, 0 heads. Rank w^2.a + w.b + c
VARS=3
def step(a,b,c,a2,b2,c2): return (c2+1==c)&(a2==a)&(b2==b) | (b2+1==b)&(a2==a)&(c2>=c) | (a2+1==a)&(b2>=b)&(c2==c)
def order(a,b,c,a2,b2,c2): return (a<a2) | (a==a2)&(b<b2) | (a==a2)&(b==b2)&(c<=c2)
