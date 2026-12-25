"""mkbatch.py L p0 pn tail OUT: one line per pair of neighbours, for tape-tool --batch"""
import sys; sys.path.insert(0,'.')
from near import *
L=int(sys.argv[1]); o=(sys.argv[2],sys.argv[3],int(sys.argv[4]))
st=sorted({A for n in range(1,L+1) for A in standard(2,n)})
def tx(p): return ''.join('('+','.join(map(str,r))+')'+('' if (len(r)%2 or len(r)==4) else '/%d'%l) for r,l in zip(*p))
with open(sys.argv[5],'w') as h, open(sys.argv[5]+'.key','w') as k:
    for a,b in zip(st,st[1:]):
        h.write('--limit 20 %s %s\n'%(tx(build(a,*o)),tx(build(b,*o)))); k.write(ms(a)+' < '+ms(b)+'\n')
