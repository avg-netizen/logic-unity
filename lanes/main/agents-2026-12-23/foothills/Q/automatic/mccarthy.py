# McCarthy's 91 function as a loop: while c>0: if n>100 then (n-10,c-1) else (n+11,c+1)
VARS=2
def step(n,c,n2,c2): return (c>0)&((n>100)&(n2+10==n)&(c2+1==c) | (n<=100)&(n2==n+11)&(c2==c+1))
