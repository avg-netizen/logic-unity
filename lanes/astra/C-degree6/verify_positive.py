"""Independent pure-Python check of explicit integer weights, first returns and rewrites."""
from hashlib import sha256
from math import gcd
from pathlib import Path
import argparse
import json
import struct

HERE=Path(__file__).resolve().parent
RULES=(("f>",">"),("t>","2>"),("f0","0f"),("f1","0t"),("f2","1f"),
       ("t0","1t"),("t1","2f"),("t2","2t"),("<0","<t"),("<1","<ff"),("<2","<ft"))


def first_return(a, k):
    n=a
    for hops in range(1,10001):
        n=(3*n+1)//2 if n%2 else n//2
        if n.bit_length()==k+1:
            return n,hops
        if n==1:
            return None
    raise ArithmeticError(("orbit bound",a))


def word(n):
    return "<"+bin(n)[3:].translate(str.maketrans("01","ft"))+">"


def replay(a,b):
    s, target=word(a),word(b)
    used=dynamic=0
    for count in range(10001):
        if s==target:
            return count,used,dynamic
        for rule in (2,3,4,5,6,7,8,9,10,0,1):
            lhs,rhs=RULES[rule]
            pos=s.find(lhs)
            if pos>=0:
                assert s[pos:pos+len(lhs)]==lhs
                s=s[:pos]+rhs+s[pos+len(lhs):]
                used |= 1<<rule
                dynamic += rule<=1
                break
        else:
            raise ValueError(("stuck",a,b,s))
    raise ArithmeticError(("rewrite bound",a,b))


def verify(file):
    if file.suffix==".json":
        obj=json.loads(file.read_text())
        k,d,edges=obj["length"],obj["degree"],obj["certificate"]
        n=len(edges)
        assert (k,d)==(16,6) and 0<n<=1<<k
        assert all(len(edge)==3 and all(type(v) is int for v in edge) for edge in edges)
    else:
        edges=[]
        with file.open("rb") as f:
            assert f.read(8)==b"LUC6INT1"
            k,d,n=struct.unpack("<III",f.read(12))
            assert (k,d)==(16,6) and 0<n<=1<<k
            for _ in range(n):
                a,b,size=struct.unpack("<III",f.read(12))
                digits=f.read(size)
                assert size>0 and len(digits)==size and digits[-1]>0
                edges.append((a,b,int.from_bytes(digits,"little")))
            assert f.read(1)==b""
    assert len({a for a,_,_ in edges})==n
    base=1<<k
    graph={a:e for a in range(base,2*base) if (e:=first_return(a,k)) is not None}
    net=[0]*base
    total_rewrites=covering=longest=max_T=0
    shortest=None
    for a,b,w in edges:
        assert base<=a<2*base and base<=b<2*base and w>0
        endpoint,hops=graph[a]
        assert b==endpoint
        steps,used,dynamic=replay(a,b)
        assert dynamic==hops
        max_T=max(max_T,hops)
        total_rewrites+=steps
        longest=max(longest,steps)
        if used==(1<<len(RULES))-1:
            covering+=1
            sample=(steps,a,b,hops)
            shortest=sample if shortest is None else min(shortest,sample)
        net[a-base]+=w
        net[b-base]-=w
    assert covering>0 and gcd(*(w for _,_,w in edges))==1
    # Recursively select the one-branch for a required bit, or sum both branches
    # for an omitted bit. Each leaf is one monomial in the original bit basis.
    def moments(hist, degree):
        if len(hist)==1:
            assert hist[0]==0
            return 1
        half=len(hist)//2
        lower,upper=hist[:half],hist[half:]
        count=moments([a+b for a,b in zip(lower,upper)],degree)
        if degree:
            count+=moments(upper,degree-1)
        return count
    checked=moments(net,d)
    assert checked==14893
    weights=[w for _,_,w in edges]
    print("sha256",sha256(file.read_bytes()).hexdigest())
    print("first returns available",len(graph),"weighted",n,"balanced masks",checked)
    print("weight bit lengths min/max/total",min(weights).bit_length(),
          max(weights).bit_length(),sum(weights).bit_length())
    if max(weights).bit_length()<=512:
        print("weight min/max/total",min(weights),max(weights),sum(weights))
    print("rewrite steps",total_rewrites,"covering paths",covering,"longest",longest,"max T steps",max_T)
    print("shortest covering path (rewrites, source, target, T steps)",shortest)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("file",type=Path,nargs="?",default=HERE/"positive_k16_96.json")
    verify(parser.parse_args().file)
