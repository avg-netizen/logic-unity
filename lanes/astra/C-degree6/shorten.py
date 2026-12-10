"""Use a low-dimensional affine lattice to cancel the transposed-solve congruence."""
import argparse
from math import gcd
from flint import fmpz_mat
from congruence import HERE, read_residues, system


def nearest_lattice(basis, target):
    col=basis.transpose()
    coords=col.solve(fmpz_mat([[v] for v in target]))
    rounded=[[(2*int(v.p)+int(v.q))//(2*int(v.q))] for v in coords.entries()]
    return [int(v) for v in (col*fmpz_mat(rounded)).entries()]


def shorten(dim):
    _,_,_,_,q,_,free=system()
    D,*c=read_residues()
    assert len(free)==len(c)
    unit=next(i for i,v in enumerate(c) if gcd(v,D)==1)
    chosen=[unit]+[i for i in range(len(free)) if i!=unit][:dim-1]
    inv=pow(c[unit],-1,D)
    rows=[[0]*dim for _ in range(dim)]
    rows[0][0]=D
    for j,i in enumerate(chosen[1:],1):
        rows[j][j]=1
        rows[j][0]=(-c[i]*inv)%D
    print("reducing",dim,"dim lattice, modulus bits",D.bit_length(),flush=True)
    basis=fmpz_mat(rows).lll(delta=.81)
    height=max(abs(int(v)).bit_length() for v in basis.entries())
    print("basis max entry bits",height,flush=True)
    # Use a scale comfortably exceeding the maximum possible rounding error.
    scale=1<<(height+dim.bit_length()+2)
    w=[q[i]*scale for i in free]
    target=(-sum(v*z for v,z in zip(c,w))*inv)%D
    delta=[target]+[0]*(dim-1)
    close=nearest_lattice(basis,delta)
    for j,i in enumerate(chosen):
        w[i]+=delta[j]-close[j]
    assert min(w)>0 and sum(v*z for v,z in zip(c,w))%D==0
    with (HERE/f"free_weights_{dim}.txt").open("x") as out:
        for z in w:
            out.write(f"{z:x}\n")
    print("free weight max bits",max(w).bit_length(),flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("dim",type=int)
    shorten(p.parse_args().dim)
