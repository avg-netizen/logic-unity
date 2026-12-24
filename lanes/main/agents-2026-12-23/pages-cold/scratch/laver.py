# The numbers of the Track A page (section 2, 3) and of the chart example, from Laver tables computed here.
import numpy as np
def table(N):
    n=1<<N; T=np.zeros((n+1,n+1),dtype=np.int32); T[n,1:]=np.arange(1,n+1)
    for a in range(n-1,0,-1):
        per=[a+1]; 
        while per[-1]!=n: per.append(T[per[-1],a+1])
        k=len(per); T[a,1:]=np.tile(per,n//k)
    return T
T={N:table(N) for N in range(1,13)}
for N in range(1,6): # left distributive
    t=T[N]; n=1<<N
    for a in range(1,n+1):
        for b in range(1,n+1): assert (t[a][t[b][1:]]==t[t[a][b]][t[a][1:]]).all()
val=lambda x,N: N if x%(1<<N)==0 else (x&-x).bit_length()-1     # number of the critical point; N means "at least N"
N=12; t=T[N]; n=1<<N
mv=lambda a,k: val(int(t[a][1<<k]),N) if k<N else N               # word a sends critical point number k to this number
u=[1]
for i in range(6): u.append(int(t[1][u[-1]]))
F=[val(x,N) for x in u]; print('numbers of crit u_i (12 = at least 12):',F)
print('j   on 0,1,2:',[mv(1,k) for k in range(3)],'  j.j on 0,1:',[mv(u[1],k) for k in range(2)])
print('u_0..u_3 on 3:',[mv(u[i],3) for i in range(4)],'  u_0,u_1,u_2 on 0:',[mv(u[i],0) for i in range(3)])
print('two omissions on mark 0:',mv(1,mv(1,0)),mv(u[1],mv(1,0)),'  reuse:',mv(1,mv(1,0)),mv(int(t[1][1]),mv(1,0)))
print('u_0(0)=',mv(1,0),' u_0(2)=',mv(1,2))
# supports: i with u_i(k) != u_{i+1}(k)
for k in (0,3): print('support of mark',k,':',[i for i in range(6) if mv(u[i],k)!=mv(u[i+1],k)])
# composition in A_N: (a o b).x = a.(b.x); idempotents; the sequence 2,2,6,14
def comp(N,a,b):
    t=T[N]; w=t[a][t[b][1:]]; return [c for c in range(1,(1<<N)+1) if (t[c][1:]==w).all()]
for N1,x in zip((1,2,3,4),(2,2,6,14)): print('A_%d:'%N1,x,'o',x,'=',comp(N1,x,x),end='; ')
print('coherent:',all(b%(1<<k)==a%(1<<k) for (a,b,k) in ((2,2,1),(2,6,2),(6,14,3))))
# chart of the stem 0,1,2,4,256
print('j: 0->1,1->2,2->4:',[mv(1,k) for k in (0,1,2)])
s={mv(a,2) for a in range(1,n) if val(a,N)==0 and mv(a,0)==2 and mv(a,1)==4}
print('words with critical point 0, 0->2, 1->4: they send 2 to',s,'(12 = at least 12)')
s={mv(a,k) for a in range(1,n) for k in [2] if val(a,N)==0 and mv(a,0)==1 and mv(a,1)==2}; print('words with 0->1, 1->2 send 2 to',s)
