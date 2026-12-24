"""fam.py: the family W(h,j) of NOTE.md: move s s [s] w, w = a kid, a chain of h links (each names the event before), a kid, a link to the event j (0..h).
Same forest of section 1 for all j? values? and the labels by bounded naming depth."""
import star,skel
from star import comp,ecmp,rows
def W(h,j): return ('m','s','s',('s',),(0,)+tuple(1+i for i in range(h))+(0,)+(1+j,))
for h in range(1,8):
    F=[tuple(map(str,skel.forest(rows(0,W(h,j))))) for j in range(h+1)];V=[comp(W(h,j),0) for j in range(h+1)]
    ups=all(ecmp(V[j],V[j+1])<0 for j in range(h))
    print(h,'rows',{len(rows(0,W(h,j))) for j in range(h+1)},'different forests',len(set(F)),'values strictly increasing in j',ups)
    U=[rows(0,W(h,j)) for j in range(h+1)]
    dif={k for j in range(h) for k in range(len(U[0])) if U[j][k]!=U[j+1][k]}
    print('   rows that differ',sorted(dif),'of',len(U[0]))
print(comp(W(3,1),0),comp(W(3,2),0))
