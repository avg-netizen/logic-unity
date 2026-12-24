#!/usr/bin/env python3
"""anyb.py: the tests of ../../unique-reading/scratch/uread.py for other base steps: T(j) = T5 with entries >= 5 raised by j-5.
Usage: anyb.py NAME; LIM, RL as in uread.py. Families: eps (control), feedTwo, large = largeRows eps, der = upgrade eps, one = the stub alone, bad0..bad3 = steps with a row (0,1,2,3,..) (condition S3 violated),
no2, no2b = first row does not begin with 3 (condition S2 violated)."""
import sys,os
name=sys.argv[1] if len(sys.argv)>1 else 'eps'
S=os.path.dirname(os.path.abspath(__file__));f=os.path.join(S,'../../unique-reading/scratch/uread.py')
src=open(f).read()
st=((3,4,5,6),1)
def nd(a,b): return ((0,1,2,a,b,b+1),3)
def bk(a,b): return ((3,4,a,b,b+1),2)
FAM={'eps':[st,nd(5,6)],'feedTwo':[st,bk(5,6)],'one':[st],
 'large':None,'der':[st,nd(5,6),bk(5,7),nd(5,8)],
 'bad0':[st,nd(3,6)],'bad1':[st,nd(5,6),nd(3,7)],'bad2':[st,nd(3,6),nd(3,7)],'bad3':[st,nd(3,6),nd(5,7),((3,4,5,7,8),2),nd(3,9)],
 'no2':[nd(5,5)],'no2b':[nd(4,5),nd(5,6)],'no2c':[nd(3,5)]}
hook='''
def _bl(j,k): return Bl([],j,k)
def _T(k,j,n=%r):
    if k==0:
        return up(5,j-5,FAM[n])
    A=_T(k-1,j);n1=len(A)
    return list(A)+_bl(j,j+n1)+[((3,4,j,j+n1+2,j+n1+4,j+n1+5),3),node(j,j+n1+5)]
FAM['large']=list(Tb(1,5));_T=lru_cache(None)(_T);Tb=_T;T['T']=_T
''' % name
key='Tb=lru_cache(None)(Tb)\n';assert src.count(key)==1
sys.argv=['uread.py']
exec(compile(src.replace(key,key+hook),f,'exec'),{'__file__':f,'__name__':'__main__','FAM':FAM})
