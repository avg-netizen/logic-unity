"""Find short integer flows on the established support using a congruence and LLL."""
from math import gcd, lcm
from pathlib import Path
import argparse
import json

import numpy as np
from flint import fmpz_mat
from scipy.linalg import qr

HERE = Path(__file__).resolve().parent


def congruence_basis(residues, modulus):
    """A row basis for the integer vectors orthogonal to residues modulo modulus."""
    common = gcd(modulus, *residues)
    modulus //= common
    residues = [x // common for x in residues]
    size = len(residues)
    if modulus == 1:
        return fmpz_mat(np.eye(size,dtype=int).tolist())
    coprime = next((i for i,c in enumerate(residues) if gcd(c,modulus)==1), None)
    if coprime is None:
        # A unimodular change of coordinates sends the residue column to (g,0,...,0).
        from gmpy2 import gcdext
        rows = np.eye(size,dtype=int).astype(object)
        for i in range(1,size):
            a, b = residues[0], residues[i]
            if not b:
                continue
            g,u,v = map(int,gcdext(a,b))
            left, right = rows[0].copy(), rows[i].copy()
            rows[0] = u*left+v*right
            rows[i] = -(b//g)*left+(a//g)*right
            residues[0], residues[i] = g,0
        rows[0] *= modulus
    else:
        rows = np.eye(size,dtype=int).astype(object)
        inverse = pow(residues[coprime],-1,modulus)
        for i in range(size):
            rows[i,coprime] = (-residues[i]*inverse)%modulus
        rows[coprime,coprime] = modulus
    return fmpz_mat(rows.tolist())


def nearest(basis, target, scale):
    """Round real-lattice coordinates exactly, with target recorded as an integer ratio."""
    columns = basis.transpose()
    coordinates = columns.solve(fmpz_mat([[z] for z in target]))
    rounded = []
    for z in coordinates.entries():
        n, d = int(z.p), int(z.q)*scale
        rounded.append([(2*n+d)//(2*d)])
    return [int(z) for z in (columns*fmpz_mat(rounded)).entries()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--groups", type=int, default=4)
    parser.add_argument("--scale-digits", type=int, default=17)
    parser.add_argument("--output", type=Path, default=HERE/"positive_k13_short.json")
    args = parser.parse_args()
    obj = json.loads((HERE / "positive_k13.json").read_text())
    cert = obj["certificate"]
    k,d = obj["length"],obj["degree"]
    src,dst = (np.array([e[i] for e in cert]) for i in (0,1))
    w = [e[2] for e in cert]
    largest = max(w)
    masks = np.array([m for m in range(1<<k) if 0<m.bit_count()<=d])
    has = lambda ends: (masks[:,None] & ends[None,:]) == masks[:,None]
    A = has(src).astype(np.int8) - has(dst).astype(np.int8)
    _, R, piv = qr(A*np.array([z/largest for z in w]), pivoting=True, mode="economic")
    rank = len(masks)
    assert min(abs(R.diagonal()))>1e-12
    base, free = np.sort(piv[:rank]),np.sort(piv[rank:])
    B = fmpz_mat(A[:,base].tolist())
    print("basis",len(base),"free",len(free), flush=True)
    rng = np.random.default_rng(239)
    probe = fmpz_mat([[int(z)] for z in rng.integers(-100,101,rank)])
    v = B.transpose().solve(probe).entries()
    denom = lcm(*(int(z.q) for z in v))
    lifted = np.array([int(z.p)*(denom//int(z.q)) for z in v], dtype=object)
    residues = (lifted @ A[:,free]) % denom
    print("congruence digits",len(str(denom)), flush=True)
    groups = np.array_split(np.arange(len(free)), args.groups)
    lattices = []
    for i,jj in enumerate(groups):
        basis = congruence_basis(list(residues[jj]), denom).lll(delta=.85)
        lattices.append(basis)
        print("LLL",i,len(jj),"maximum entry digits",max(len(str(abs(z))) for z in basis.entries()),flush=True)
    scale = 10**args.scale_digits
    for _ in range(8):
        free_weights = []
        for basis,jj in zip(lattices,groups):
            target = [w[free[j]]*scale for j in jj]
            free_weights.extend(nearest(basis,target,largest))
        assert sum(c*z for c,z in zip(residues,free_weights))%denom == 0
        rhs = -A[:,free] @ np.array(free_weights,dtype=object)
        bw = B.solve(fmpz_mat([[int(z)] for z in rhs])).entries()
        remaining = lcm(*(int(z.q) for z in bw))
        exact = [0]*len(w)
        for i,z in zip(base,bw):
            exact[i] = int(z.p)*(remaining//int(z.q))
        for i,z in zip(free,free_weights):
            exact[i] = z*remaining
        if min(exact)>0:
            g = gcd(*exact)
            for e,z in zip(cert,exact):
                e[2]=z//g
            assert not any(A @ np.array([e[2] for e in cert],dtype=object))
            print("positive; residual denominator",remaining,"weight digits",len(str(max(exact)//g)),flush=True)
            args.output.write_text(json.dumps(obj,separators=(",",":"))+"\n")
            return
        print("retry scale", scale,"minimum weight", min(exact),flush=True)
        scale *= 10
    raise ArithmeticError("positive rounding not found")


if __name__=="__main__":
    main()
