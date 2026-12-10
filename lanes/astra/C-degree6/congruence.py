"""Use an exact transposed solve to obtain one congruence on the free weights."""
from math import gcd, lcm
from pathlib import Path
from gmpy2 import mpz
import numpy as np
from recover import HERE, reconstruct

def system():
    with (HERE/"system.bin").open("rb") as f:
        k,r,e=map(int,np.fromfile(f,"<i4",3))
        masks,src,dst=[np.fromfile(f,"<i4",n) for n in (r,e,e)]
        q=np.fromfile(f,"<i8",e).tolist()
    with (HERE/"inverse.bin").open("rb") as f:
        piv=np.fromfile(f,"<i4",r)
    free=np.setdiff1d(np.arange(e),piv)
    return k,masks,src,dst,q,piv,free

def run(bits=32768):
    k,masks,src,dst,q,piv,free=system()
    r=len(masks)
    data=np.memmap(HERE/"probe_digits.bin",mode="r",shape=(bits//8,r),dtype="u1")
    denom=1
    for i in range(20):
        val=mpz.from_bytes(data[:,i].tobytes(),"little")
        frac=reconstruct(val,bits)
        assert frac and frac==reconstruct(val,bits-256)
        denom=lcm(denom,int(frac[1]))
    print("transposed denominator bits",denom.bit_length(),flush=True)
    mod=mpz(1)<<bits
    values=[0]*(1<<k)
    for start in range(0,r,128):
        for j,row in enumerate(np.ascontiguousarray(data[:,start:start+128].T)):
            v=(mpz.from_bytes(row.tobytes(),"little")*denom)%mod
            if v>mod//2:
                v-=mod
            assert abs(v).bit_length()<bits//2
            values[masks[start+j]]=int(v)
    for j in range(k):
        b=1<<j
        for x in range(1<<k):
            if x&b:
                values[x]+=values[x^b]
    state=170413
    for i in piv:
        state=(state*1664525+1013904223)%2**32
        assert values[src[i]]-values[dst[i]]==denom*((state>>24)-128)
    residues=[(values[src[i]]-values[dst[i]])%denom for i in free]
    size=(denom.bit_length()+7)//8
    with (HERE/"congruence.bin").open("xb") as f:
        f.write(size.to_bytes(4,"little"))
        for z in [denom,*residues]:
            f.write(z.to_bytes(size,"little"))
    print("free columns",len(free),"gcd",gcd(denom,*residues),flush=True)

def read_residues():
    with (HERE/"congruence.bin").open("rb") as f:
        size=int.from_bytes(f.read(4),"little")
        data=f.read()
    return [int.from_bytes(data[j:j+size],"little") for j in range(0,len(data),size)]

if __name__=="__main__":
    run()
