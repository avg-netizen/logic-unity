# Goodstein: (B,N) -> (B', N with B replaced by B' everywhere, less 1), any B' > B
KIND='number'
def up(B,C,N):
    r=e=0
    while N: N,d=divmod(N,B); r+=d*C**up(B,C,e) if d else 0; e+=1
    return r
TOP={2:16,3:27,4:40}
def elements(n):   # size = number of the pair in the list
    L=[(B,N) for B in TOP for N in range(1,TOP[B])]
    L.sort(key=lambda x:(x[1],x[0])); return [L[n-1]] if n<=len(L) else []
def calls(x,n):
    B,N=x
    return [(B+1+n,up(B,B+1+n,N)-1)] if N else []
