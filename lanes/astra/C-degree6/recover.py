"""Rational reconstruction of the binary lifts and writing explicit integer edge weights."""
import argparse
from math import gcd, lcm
from pathlib import Path
import struct
import numpy as np
from gmpy2 import isqrt, mpz

HERE = Path(__file__).resolve().parent


def reconstruct(value, bits):
    modulus = mpz(1) << bits
    bound = isqrt(modulus//2)
    r0, r1, t0, t1 = modulus, value % modulus, 0, 1
    while r1 > bound:
        q, r = divmod(r0, r1)
        r0, r1, t0, t1 = r1, r, t1, t0-q*t1
    if t1 < 0:
        t1, r1 = -t1, -r1
    if t1 > bound or gcd(t1,r1)!=1 or (value*t1-r1)%modulus:
        return None
    return r1, t1


def recover(bits):
    with (HERE/"system.bin").open("rb") as f:
        k, r, e = map(int,np.fromfile(f,"<i4",3))
        masks, src, dst = [np.fromfile(f,"<i4",n) for n in (r,e,e)]
        rounded=np.fromfile(f,"<i8",e).tolist()
    with (HERE/"inverse.bin").open("rb") as f:
        piv=np.fromfile(f,"<i4",r)
    digits=np.memmap(HERE/"digits.bin",mode="r",dtype="u1",shape=(bits//8,r))
    denom=1
    for i in range(12):
        val=mpz.from_bytes(digits[:,i].tobytes(), "little")
        frac=reconstruct(val,bits)
        if not frac or frac!=reconstruct(val,bits-256):
            print("insufficient reconstruction precision",bits,i,flush=True)
            return False
        denom=lcm(denom,int(frac[1]))
    print("precision",bits,"common denominator bits",denom.bit_length(),flush=True)
    mod=mpz(1)<<bits
    modulo=mod-1
    D=mpz(denom)
    corrected=[mpz(q)*D for q in rounded]
    for base in range(0,r,128):
        rows=np.ascontiguousarray(digits[:,base:base+128].T)
        for j, row in enumerate(rows):
            numerator=(mpz.from_bytes(row.tobytes(),"little")*D)&modulo
            if numerator>mod//2:
                numerator-=mod
            if abs(numerator).bit_length()>bits//2:
                print("denominator incomplete or precision insufficient at",base+j,flush=True)
                return False
            corrected[piv[base+j]]+=numerator
    assert min(corrected)>0, "negative corrected weight"
    g=gcd(*corrected)
    corrected=[int(v)//g for v in corrected]
    # Check balance before serializing.
    net=[0]*(1<<k)
    for a,b,w in zip(src,dst,corrected):
        net[a]+=w
        net[b]-=w
    for j in range(k):
        step=1<<j
        for lo in range(0,1<<k,2*step):
            for i in range(lo,lo+step):
                net[i]+=net[i+step]
    assert all(net[m]==0 for m in [0,*masks])
    with (HERE/"positive_k16.bin").open("xb") as f:
        f.write(b"LUC6INT1"+struct.pack("<III",k,6,e))
        for a,b,w in zip(src,dst,corrected):
            nb=(w.bit_length()+7)//8
            f.write(struct.pack("<III",(1<<k)+int(a),(1<<k)+int(b),nb))
            f.write(w.to_bytes(nb,"little"))
    print("positive certificate",e,"weights, max bits",max(corrected).bit_length(),flush=True)
    return True


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("bits",type=int)
    a=p.parse_args()
    assert a.bits%8==0 and a.bits>256
    raise SystemExit(0 if recover(a.bits) else 2)
