# McCarthy's 91 function with small numbers (4, 1, 2 for 100, 10, 11) as a loop: while c>0: if n>4 then (n-10,c-1) else (n+11,c+1)
VARS=2
def step(n,c,n2,c2): return (c>0)&((n>4)&(n2+1==n)&(c2+1==c) | (n<=4)&(n2==n+2)&(c2==c+1))
