# big.py: the row of P, (b,i,a,a+1,a+2)/2 after the pair (b,i,a,a+1)/1, at sites of the frame: is its call the same rows for all sites with b = c, and what comes if b is an aim ?
import random, collections
from frame import *
from chunks import units3
random.seed(7); out=collections.Counter(); ex={}
for _ in range(3000):
    st=(S[:2],0,1,(0,1),2,3,0); nested=False
    for step in range(random.randint(1,5)):
        H,h,b0,N,b,i,j=st
        us=[[random.randint(0,2) for _ in range(random.randint(0,2))] for _ in range(random.randint(0,2))]
        T=H+root(N,b,i,j)+units3(h,b0,b,i,i+j+1,us); a=len(T)+1
        if len(T)>60: break
        X=T+[((b,i,a,a+1),1)]; k=a+1; Z=X+[((b,i,a,k,k+1),2)]
        if stable(Z):
            got=call(Z); new=got[len(X):]; nm={h:'h',b0:'b0',b:'b',i:'i',a:'a',k:'k',k+1:'k+1',k+2:'k+2',k+3:'k+3',k+4:'k+4'}
            keep=got[:len(X)]==X
            sig=' '.join('('+','.join(nm.get(x,'*') for x in r)+')/%d'%l for r,l in new) if len(N)==2 else 'aim: %d rows, longest %d'%(len(new),max(len(r) for r,l in new))
            key=(len(N)-2,nested,keep,sig); out[key]+=1; ex.setdefault(key,show(Z))
        t=T[-1]
        if len(N)==2 and t[1]==4 and random.random()<.5:
            e=t[0]; got=call(T); st=(got,e[4],e[5],(e[4],e[5]),e[6],len(got)+1,0); nested=True; continue
        st=(T,h,b0,tuple(N)+(b,),i,a,j+1)
for k,v in sorted(out.items(),key=lambda x:-x[1])[:14]: print(v,'aims',k[0],'nested',k[1],'kept',k[2],'|',k[3][:160])
