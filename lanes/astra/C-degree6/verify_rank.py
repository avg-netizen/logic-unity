"""Certify the rank of the nonconstant moment rows on the published positive support."""
from pathlib import Path
import argparse
import json

HERE=Path(__file__).resolve().parent


def rank(path):
    data=json.loads(path.read_text())
    k,d=data["length"],data["degree"]
    assert (k,d)==(16,6)
    masks=[m for m in range(1,1<<k) if m.bit_count()<=d]
    edges=data["certificate"][:len(masks)+2]
    assert all(w>0 for a,b,w in edges)
    width=len(edges)
    planes=[]
    for end in (0,1):
        planes.append([int(bytes(48+((edge[end]>>j)&1) for edge in edges),2)
                       for j in range(k)])
    pivots={}
    for m in masks:
        a=b=(1<<width)-1
        remaining=m
        while remaining:
            bit=remaining&-remaining
            j=bit.bit_length()-1
            a &= planes[0][j]
            b &= planes[1][j]
            remaining ^= bit
        row=a^b
        while row:
            index=row.bit_length()
            prev=pivots.get(index)
            if prev is None:
                pivots[index]=row
                break
            row ^= prev
    assert len(pivots)==len(masks)
    print("rank modulo 2",len(pivots),"on",width,"positive columns")

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("certificate",type=Path,nargs="?",default=HERE/"positive_k16_96.json")
    rank(p.parse_args().certificate)
