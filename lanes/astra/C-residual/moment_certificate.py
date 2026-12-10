"""Recover positive integer weights on the LP support and verify all degree-three bit moments."""
from functools import reduce
from math import gcd
from pathlib import Path
import json
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix
from moment_probe import run
from prefix_geometry import bits,derive,NAMES


def recover():
    edges=[(a,b) for a,b,_ in run(8,3)]
    masks=[m for m in range(1,256) if m.bit_count()<=3]
    matrix=[[int(a&m==m)-int(b&m==m) for a,b in edges] for m in masks]
    basis=DomainMatrix.from_list(matrix,ZZ).nullspace().to_list()
    assert len(basis)==1
    weights=[int(x) for x in basis[0]]
    g=reduce(gcd,weights)
    if weights[0]<0: g=-g
    return [[a,b,x//g] for (a,b),x in zip(edges,weights)]


def verify(cert):
    assert all(w>0 and 256<=a<512 and 256<=b<512 for a,b,w in cert)
    for mask in range(256):
        if mask.bit_count()<=3:
            assert sum(w*((a&mask==mask)-(b&mask==mask)) for a,b,w in cert)==0
    paths=[derive("<"+bits(a)+">","<"+bits(b)+">") for a,b,_ in cert]
    assert any(set(NAMES)=={r for r,_ in path} for path in paths)
    print("edges",len(cert),"paths",sum(map(len,paths)),"maximum weight digits",
          len(str(max(w for a,b,w in cert))),"all-rule edges",sum(set(NAMES)=={r for r,_ in path} for path in paths))


if __name__=="__main__":
    target=Path(__file__).with_name("bit_moments.json")
    if target.exists():
        cert=json.loads(target.read_text())
    else:
        cert=recover()
        verify(cert)
        target.write_text(json.dumps(cert,indent=1)+"\n")
    verify(cert)
