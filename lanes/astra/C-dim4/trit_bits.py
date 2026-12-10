"""Check equal-length two-letter ternary subalphabets before constructing moment LPs."""
import sys
from mixed_flow import bits, path_between
from rewriting import T

def probe(k,pair,degree=4):
    from math import comb
    sel={int('1'+''.join(pair[c=='t'] for c in bits(i)),3) for i in range(1<<k,2<<k)}
    nedge=0;allrules=0; examples=0
    for a in sel:
        n=a
        while n>1:
            n=T(n)
            if n in sel:
                nedge+=1
                break
    print(k,pair,len(sel),nedge,'vs moments',sum(comb(k,j) for j in range(1,degree+1)),flush=True)
if __name__=='__main__':
    for k in map(int,sys.argv[2:]):probe(k,sys.argv[1])
