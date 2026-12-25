# chain.py: D_{k+1} passes D_k + (0,1,2,n,n+1)/2 (rank + 1), D_k + (0,1,2,3,n,n+1)/3 (all sums D_k + D_k + ...); D_k never passes D_{k+1}.
from rules import *
from fam import D
from over import rc
for k in range(1,7):
    n=2*k+4; T=D(k)
    print(k,'n',n,'succ',rc(D(k+1),T+[((0,1,2,n,n+1),2)],3000),'| limit of sums',rc(D(k+1),T+[((0,1,2,3,n,n+1),3)],3000),'| limit (0,1,2,n-1,..)',rc(D(k+1),T+[((0,1,2,n-1,n,n+1),3)],3000),'| D_k from D_{k+1}',rc(D(k+1),T,3000),'| back',rc(T,D(k+1),3000))
