"""(Full): every suitable row of a tape reached by calls has an empty chain (nothing left to complete).
full.py seed seconds cap.  Random walks on tapes alone (no diagram), and the control on all 5-row tapes."""
import time; from inv import *
def chainof(t,i):
    s,l=t[0][i-1],t[1][i-1]; xs=[s[l]]
    while xs[-1]>s[l-1]: xs.append(t[0][xs[-1]-1][-3])
    return xs[1:-1]
def full(t,last=False):
    n=len(t[0]); return [i for i in range(1,n+1 if last else n+1) if B.suitable(t,i) and chainof(t,i)]
if __name__=='__main__':
    seed,sec,cap=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); rng=random.Random(seed); t0=time.time(); c0=collections.Counter(); bad=[]
    S=[('D',DD),('p_start',B.P_START),('p_init',B.P_INIT)]
    print('start tapes not full:',[(n,full(s)) for n,s in S])
    while time.time()-t0<sec:
        nme,t=rng.choice(S); w=rng.choice((.05,.2,.4))
        for k in range(3000):
            c=B.case(t)
            if c=='zero': break
            m=1 if c!='limit' else 0 if rng.random()<w else rng.choice((1,1,2))
            q=tcall(t,m)[0]
            if len(q[0])>cap:
                if c!='limit': break
                q=tcall(t,0)[0]
            t=q; c0[c]+=1; c0['suitable rows seen']+=sum(B.suitable(t,i) for i in range(1,len(t[0])+1))
            f=full(t)
            if f: bad.append((nme,k,c,f[0],sh(t)[:300])); break
    print('seed',seed,dict(c0),'failures',len(bad),bad[:2])
