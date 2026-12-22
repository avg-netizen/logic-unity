#!/usr/bin/env python3
"""Fixed-length balances on T or the leading-1 return, with prefix residues.

See Carries.md. All arithmetic is exact. The construction is intended for
small parameters. In particular its compensating walk can be quadratic in
the number of graph vertices.
"""
import argparse
from collections import Counter
from fractions import Fraction
import json
from math import comb, factorial, gcd
from pathlib import Path

from construct import connector, lift, progression
from width_five import require


def leading(m, section, upper):
    """Supply a cycle and verify the price bound on every leading arc."""
    require(m >= 2, "need two leading trits")
    H = 3**(m-1)
    arcs, duration, drop = {}, {}, {}
    for p in range(H, (2 if section else 3)*H):
        t = 2 if section and 3*p >= 4*H else 1
        d = int(p < 2*H)
        duration[p], drop[p] = t, d
        a, b = 3**d, 2**t
        arcs[p] = range(a*p//b, (a*(p+1)-1)//b+1)
    order, seen, p = [], {}, H
    while p not in seen:
        seen[p] = len(order)
        order.append(p)
        p = arcs[p][0 if upper else -1]
    C = order[seen[p]:]
    ratio = Fraction(sum(drop[p] for p in C), sum(duration[p] for p in C))
    sign = 1 if upper else -1
    gain = {p: sign*(ratio.denominator*drop[p]-ratio.numerator*duration[p]) for p in arcs}
    potential = dict.fromkeys(arcs, 0)
    for _ in arcs:
        updated = {p: max(0, gain[p]+max(potential[q] for q in arcs[p])) for p in arcs}
        if updated == potential:
            break
        potential = updated
    require(all(potential[p] >= gain[p] + potential[q] for p in arcs for q in arcs[p]),
            "uncertified leading cycle")
    i = next(i for i, p in enumerate(C) if duration[p] == 1)
    C = C[i:]+C[:i]
    # The two-step return takes an odd departure, then an even one.
    return ratio, [(p, q, (drop[p],)+(0,)*(duration[p]-1)) for p, q in zip(C,C[1:]+C[:1])]


def low_cycle(cycle, M):
    """Extend the prescribed parity itinerary periodically over the low residues."""
    a = (M & -M).bit_length()-1
    odd = M >> a
    seq = sum((word for _, _, word in cycle), ())
    def period(x):
        for e in seq:
            x = ((3**e*x+e)*pow(2,-1,odd)) % odd
        return x
    x = 1
    seen = set()
    while x not in seen:
        seen.add(x)
        x = period(x)
    start = x
    result, index = [], 0
    while True:
        for p, q, word in cycle:
            # Read a+t prescribed parities backwards to specify the low binary bits.
            z = 0
            for j in reversed(range(a+len(word))):
                e = seq[(index+j) % len(seq)]
                z = ((2*z-e)*pow(3**e,-1,2**(a+len(word)-j))) % 2**(a+len(word)-j)
            n = z + 2**(a+len(word))*(((x-z)*pow(2**(a+len(word)),-1,odd)) % odd)
            require(n%3, "expected a unit")
            y = n
            for e in word:
                require(y % 2 == e, "wrong binary lift")
                y = (3**e*y+e)//2
            x = y%odd
            result.append((p,q,word,n,y))
            index += len(word)
        if x == start:
            break
    for A,B in zip(result,result[1:]+result[:1]):
        require(A[-1]%M == B[-2]%M, "low cycle failed to close")
    return result


def endpoints(cycle, Q, m, k):
    """Choose a common top length and enough low digits for the step constants."""
    low = low_cycle(cycle,Q*3**m)
    Z = m+k
    while any(max(x,y) >= 3**Z for _,_,_,x,y in low):
        Z += 1
    t = m
    while True:
        out = []
        for p,q,word,x,y in low:
            a, b = 2**len(word), 3**sum(word)
            scale = 3**(t-m)
            h = Q*(1+max(p*scale//(a*Q),q*scale//(b*Q)))
            if a*h >= (p+1)*scale or b*h >= (q+1)*scale:
                break
            out.append((a*h,b*h,x,y,word))
        else:
            return t,Z,out
        t += 1


def block_family(K):
    """A rooted generating set, plus a closed Euler walk balancing its counts."""
    V = 2*K
    s = 1
    while 3**s < V:
        s += 1
    P = [connector(0,j,s,V) for j in range(V)]
    R = [connector(j,0,s,V) for j in range(V)]
    blocks = [P[j]+R[j] for j in range(V)]
    blocks.extend(P[z%V]+(z,)+R[z//3] for z in range(3*V))
    used = [0]*(3*V)
    for block in blocks:
        for z in block:
            used[z] += 1
    remaining = [max(used)+1-v for v in used]
    trail, rev = [], []
    pos = 0
    while True:
        for z in range(pos,3*V,V):
            if remaining[z]:
                trail.append(z)
                remaining[z] -= 1
                pos = z//3
                break
        else:
            if not trail:
                break
            z = trail.pop()
            rev.append(z)
            pos = z%V
    require(not any(remaining), "Euler walk missed edges")
    blocks.append(tuple(reversed(rev)))
    return blocks


def local(K, blocks, degree, offset):
    """Moment vectors of one block relative to an equal length of zeroes."""
    N = 3*K
    data = []
    for block in blocks:
        row = [Counter() for _ in range(degree+1)]
        j = 0
        for i,z in enumerate(block):
            require(z%(2*K)==j,"disconnected block")
            j = z//3
            for d in range(degree+1):
                # Subtract both former zero words even on the shifted output.
                row[d][z%N] += i**d
                row[d][z//2] -= (i+offset)**d
                row[d][0] += (i+offset)**d-i**d
        require(j==0,"open block")
        data.append(row)
    return data


def background(bounds, k, K, Z, top_start, t, d):
    N = 3*K
    out = Counter()
    def part(x,y,start,count):
        for i in range(start,start+count):
            out[x%N] += i**d
            out[y%N] -= i**d
            x,y = x//3,y//3
    for A,B,x,y,_ in bounds:
        part(x,y,0,Z)
        part(A*3**(k-1),B*3**(k-1),top_start-k+1,t)
    return out


def moment(d, weights, count, S, block_len, Z, moments, base, N):
    """Sum over all D+1 offsets and over the repeated copies inside each row."""
    total = [0]*N
    for w,v in base.items():
        total[w] = v*sum(map(sum, weights))
    progression_sums = [progression(count,block_len,j) for j in range(d+1)]
    for j, group in enumerate(weights):
        shift = Z+j*S
        for u in range(d+1):
            coef = 0
            for value in progression_sums[d-u]:
                coef = coef*shift+value
            coef *= comb(d,u)
            for weight,row in zip(group,moments):
                for w,v in row[u].items():
                    if v:
                        total[w] += coef*weight*v
    return total


def fixed(k=2,m=2,Q=4,degree=1,section=True,upper=True,minimum=1):
    require(min(k,Q)>0 and m>=max(2,k-1) and degree>=0 and minimum>=1,"bad parameters")
    ratio, cycle = leading(m,section,upper)
    K = Q*3**(k-1)
    V = 2*K
    t,Z,bounds = endpoints(cycle,Q,m,k)
    blocks = block_family(K)
    B = max(map(len,blocks))
    moments = local(K,blocks,degree,sum(bounds[0][-1]))
    count = 1
    while True:
        S = count*B
        start = Z+(degree+1)*S+k+1
        L = max(start+t,minimum)
        start = L-t
        weights = [[1]*len(blocks) for _ in range(degree+1)]
        for d in range(degree+1):
            base = background(bounds,k,K,Z,start,t,d)
            residual = moment(d,weights,count,S,B,Z,moments,base,3*K)
            den,g = lift([-v for v in residual],K,False)
            correction = [-sum(g[j::V]) for j in range(V)] + g + [0]
            require(not sum(correction), "root mass changed")
            factor = den*count*factorial(d)*S**d
            for j,row in enumerate(weights):
                coeff = (-1)**(d-j)*comb(d,j) if j<=d else 0
                weights[j] = [factor*w+coeff*f for w,f in zip(row,correction)]
            if min(map(min,weights))<=0:
                break
            divisor = gcd(*(v for group in weights for v in group))
            weights = [[w//divisor for w in group] for group in weights]
        else:
            break
        count *= 2
    data = {'k':k,'m':m,'Q':Q,'degree':degree,'section':section,
            'L':L,'ratio':str(ratio),'B':B,'count':count,'top':start,
            'blocks':[''.join(str(z%3) for z in block) for block in blocks],
            'rows':[]}
    for j,group in enumerate(weights):
        for i,w in enumerate(group):
            data['rows'].append((hex(w),bounds[0][0],bounds[0][2],Z+j*S,i))
    total = sum(map(sum,weights))
    for A,_,x,_,_ in bounds[1:]:
        data['rows'].append((hex(total),A,x,0,-1))
    return data


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--width',type=int,default=2)
    parser.add_argument('--ends',type=int,default=2)
    parser.add_argument('--modulus',type=int,default=4)
    parser.add_argument('--degree',type=int,default=1)
    parser.add_argument('--minimum-length',type=int,default=1)
    parser.add_argument('--shortcut',action='store_true')
    parser.add_argument('--lower',action='store_true')
    parser.add_argument('--emit',type=Path)
    opt = parser.parse_args()
    cert = fixed(opt.width,opt.ends,opt.modulus,opt.degree,not opt.shortcut,not opt.lower,opt.minimum_length)
    print(len(cert['rows']),"rows of length",cert['L'],"fraction",cert['ratio'])
    if opt.emit:
        opt.emit.write_text(json.dumps(cert,separators=(',',':'))+'\n')

