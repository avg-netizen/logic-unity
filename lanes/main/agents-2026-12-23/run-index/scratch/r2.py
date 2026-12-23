# G_e of the literal tapes, three ways of counting: d=0, d=1 (2^(k+1) copies), and k+1 copies with d=0
import sys
sys.setrecursionlimit(10000)
def G(e,k,d,copies,cap=10**400):
    if e==0:return k+1
    if e==1:return k+d+copies(k)
    m=k+d
    for _ in range(copies(k)):
        if m>1200:return '>2^'+str(m if m<10**30 else 'big')
        m=G(e-1,m,d,copies)
        if isinstance(m,str):return m
    return m
def F(e,k):
    if e==0:return k+1
    if e==1:return 2*k+1
    if e==2:return 2**(k+1)*(k+1)-1
    m=k
    for _ in range(k+1):
        if m>1200:return '>2^'+str(m if m<10**30 else 'big')
        m=F(e-1,m)
        if isinstance(m,str):return m
    return m
def sh(x):
    if isinstance(x,int) and x.bit_length()>60:return '~2^%d'%(x.bit_length()-1)
    return x
for e in(1,2,3):
    print('e',e)
    for k in range(5):
        print(k,'d=0',sh(G(e,k,0,lambda k:2**(k+1))),'d=1',sh(G(e,k,1,lambda k:2**(k+1))),'k+1 copies',sh(G(e,k,0,lambda k:k+1)),'F_e',sh(F(e,k)),'F_e+1',sh(F(e+1,k)))
