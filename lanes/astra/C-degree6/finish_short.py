"""Recover exact basic weights from a chosen free vector and serialize the portable JSON."""
import argparse
import json
from math import gcd,lcm
import numpy as np
from gmpy2 import mpz
from congruence import HERE, system
from recover import reconstruct


def finish(dim, action, bits):
    k,masks,src,dst,_,piv,free=system()
    r=len(masks)
    weights=[0]*len(src)
    w=[int(line,16) for line in (HERE/f"free_weights_{dim}.txt").read_text().splitlines()]
    assert len(w)==len(free)
    for i,z in zip(free,w):
        weights[i]=z
    if action=="prepare":
        net=[0]*(1<<k)
        for i,z in zip(free,w):
            net[src[i]]-=z
            net[dst[i]]+=z
        for j in range(k):
            b=1<<j
            for x in range(1<<k):
                if not x&b:
                    net[x]+=net[x+b]
        mod=1<<bits
        vals=np.array([list((net[m]%mod).to_bytes(bits//8,"little")) for m in masks],dtype="u1")
        with (HERE/f"short_{dim}_rhs.bin").open("xb") as f:
            np.ascontiguousarray(vals.T).tofile(f)
        return
    digits=np.memmap(HERE/f"short_{dim}_digits.bin",mode="r",shape=(bits//8,r),dtype="u1")
    D=1
    for i in range(30):
        z=mpz.from_bytes(digits[:,i].tobytes(),"little")
        frac=reconstruct(z,bits)
        assert frac
        D=lcm(D,int(frac[1]))
    mod=1<<bits
    for i in free:
        weights[i]*=D
    for i,record in enumerate(np.ascontiguousarray(digits.T)):
        residue=(int.from_bytes(record.tobytes(),"little")*D)%mod
        assert residue.bit_length()<bits//2 and residue>0
        weights[piv[i]]=residue
    g=gcd(*weights)
    weights=[z//g for z in weights]
    net=[0]*(1<<k)
    for a,b,z in zip(src,dst,weights):
        net[a]+=z
        net[b]-=z
    for j in range(k):
        b=1<<j
        for x in range(1<<k):
            if not x&b:
                net[x]+=net[x+b]
    assert all(net[m]==0 for m in [0,*masks])
    pairs=[[(1<<k)+int(a),(1<<k)+int(b),w] for a,b,w in zip(src,dst,weights)]
    file=HERE/f"positive_k16_{dim}.json"
    with file.open("x") as out:
        json.dump({"length":k,"degree":6,"certificate":pairs},out,separators=(",",":"))
        out.write("\n")
    print("remaining denominator",D,"max weight bits",max(weights).bit_length(),"file",file.name)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("dim",type=int)
    p.add_argument("action",choices=("prepare","finish"))
    p.add_argument("--bits",type=int,default=1024)
    a=p.parse_args()
    finish(a.dim,a.action,a.bits)
