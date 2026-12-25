# distinct exact values of the order-1 patterns with at most L points (r1.py of patterns-matrices), against the 84 classes of po 1 8 6 3
import sys; sys.argv=['r1.py','0']; sys.path.insert(0,'../../patterns-matrices/scratch')
src=open('../../patterns-matrices/scratch/r1.py').read().split("\nif __name__")[0]
i=src.index('def place'); j=src.index('\n',src.index('return prev',i)); ns={}
import itertools
exec(src[:j],ns)
k=src.find('def least_index'); 
if 'least_index' not in ns: e=src.find('\ndef ',k+5); exec(src[k:e if e>0 else None],ns)
def rows(L):
    out=[(0,)]
    for n in range(1,L+1):
        yield from out; out=[s+(v,) for s in out for v in range(s[-1]+2)]
R=[s for s in rows(6)]; print(len(R),'patterns,',len({ns['place'](None,ns['forest'](s)) for s in R}),'different values')
