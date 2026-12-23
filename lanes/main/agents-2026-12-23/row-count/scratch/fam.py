# the family with free labels: m levels, then rows S t_i z / S t_j p / S t_l q with l < j < i free
from mem import *
import random
def nr(s): return len(s.split())
def setup(m,b0=None):
    b=b0 or 2*m; s='B B R N3 K4'; t=5; T=[]
    for lv in range(m):
        T.append(t)
        s+=''.join('') 
        if lv==m-1: s+=' F%d'%t; break
        for i in range(b-1): s+=' F%d'%t; s+=' K%d'%nr(s)
        s+=' F%d'%t; z=nr(s)          # (F K)^b without the last K
        s+=' S%d,%d'%(t,z); y=z+1; s+=' K%d'%y; h=y+1
        for i in range(b-2): s+=' F%d'%h; s+=' K%d'%nr(s)
        s+=' K%d'%y; t=nr(s); b-=2
    return s,T
for m in (2,3,4,5):
    s,T=setup(m); print(m,nr(s),T,member(mk(s))[0], s if m<4 else '')
m=5; s,T=setup(m); z=nr(s); random.seed(2); good=0
for tr in range(30):
    r=s; n=z
    for i in range(m-1,0,-1):
        r+=' S%d,%d'%(T[i-1],z); n+=1; p=n
        for j in range(i-1,0,-1):
            r+=' S%d,%d'%(T[j-1],p); n+=1; q=n
            if j>1: r+=' S%d,%d'%(T[random.randint(1,j-1)-1],q); n+=1
    good+=member(mk(r))[0]
print('random members',good,'of 30, rows',n)
