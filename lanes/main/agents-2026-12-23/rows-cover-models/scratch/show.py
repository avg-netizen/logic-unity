import sys
sys.argv=[sys.argv[0]]
import ptr,skel
q=('m','s',('m','s','s',(),()),('s','s'),(0,2,3,1,5))
U=skel.rows(0,q);p=ptr.P(U)
print(q,skel.theta(q))
for i in range(p.n): print(i,p.sh[i],'names',p.nm[i],'fe',p.fe[i]-4 if p.fe[i]>3 else {0:'0',3:'out'}[p.fe[i]],'PC' if p.pc[i] else 'KID' if p.kd[i] else '',U[i][0])
