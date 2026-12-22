#!/usr/bin/env python3
"""Independent top-down verification of fixed-length certificates.

No graph or optimizer is needed. A row specifies a single compressed input.
The checker computes the image, including its carries, from that input.
"""
import argparse
from collections import Counter
from fractions import Fraction
import json
from math import comb
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digits(n):
    out = []
    while n:
        n,d = divmod(n,3)
        out.append(str(d))
    return ''.join(reversed(out)) or '0'


def quotient(word, divisor):
    """Divide an MSB-first block with leading zeroes, requiring zero remainder."""
    digits_out = []
    carry = 0
    for ch in word:
        d,carry = divmod(3*carry+int(ch),divisor)
        digits_out.append(str(d))
    check(not carry,"inexact block division")
    return ''.join(digits_out)


def power_sums(x,step,count,max_degree):
    """Power sums for x, x-step, ... using consecutive differences."""
    out = [count]
    h = -step
    for j in range(1,max_degree+1):
        v = (x+count*h)**(j+1)-x**(j+1)
        v -= sum(comb(j+1,a)*h**(j+1-a)*out[a] for a in range(j))
        q,r = divmod(v,(j+1)*h)
        check(not r,"power sums should be integral")
        out.append(q)
    return out


def verify(data):
    k,m,Q,D,L = (data[x] for x in ('k','m','Q','degree','L'))
    B,count,H = (data[x] for x in ('B','count','top'))
    is_return = data['section']
    check(min(Q,k,count,B)>0 and L>H>=m>=max(k-1,2) and D>=0,'invalid parameters')
    M,N = Q*3**m,Q*3**k
    hist = [Counter() for _ in range(D+1)]
    boundary = Counter()
    steps = odd = 0
    # A run is a nonempty string read left to right, repeated a given number of times.
    def read(weight,high,low,offset,word):
        head, tail = digits(high),digits(low)
        check(len(head)+H==L and len(head)>=m,"top length mismatch")
        p = int(head[:m],3)
        check(not is_return or head[0]=='1',"outside the return section")
        check(len(tail)<=offset,"overlap at low end")
        gap = H-offset-(B*count if word else 0)
        check(gap>=k,"overlap at high end")
        check(high%Q==0 and offset>=m,"cannot read bottom register directly")
        if word:
            check(len(word)<=B,"bad block length")
            x = 0
            for c in word:
                x = (3*x+int(c))%Q
            check(not x,"nonzero contribution to bottom register")
        boundary[p,low%M] += weight
        check(low%3,"non-unit input")
        state = 0
        position = L
        def take(text,reps=1,period=None):
            nonlocal state,position
            if not reps:
                return
            before = state
            n = period or len(text)
            for c in text:
                position -= 1
                edge = state*3+int(c)
                state = edge%(N//3)
                if position <= L-k:
                    # Bin zero follows from the common length on both sides.
                    # Skip it also inside the omitted leading zeroes of a run.
                    if not edge:
                        continue
                    for j,v in enumerate(power_sums(position,n,reps,D)):
                        hist[j][edge] += weight*v
                else:
                    check(reps==1,"repeated leading digits")
            check(reps==1 or before==state,"prefix residue not periodic")
            position -= (reps-1)*n
        take(head)
        take('0'*k)
        take('0',gap-k)
        if word:
            check(state==0,'nonzero carry into block')
            take('0',B-len(word))
            take(word,count,B)
        take('0',offset-len(tail))
        take(tail)
        check(position==0,"misaligned runs")
    for hexweight,A,x,off,idx in data['rows']:
        weight = int(hexweight,16)
        check(weight>0 and A>0 and x>0 and -1<=idx<len(data['blocks']),"bad row")
        if idx>=0:
            text = data['blocks'][idx]
            check(text and set(text)<=set('012') and len(text)<=B,"malformed stored block")
            word = text[::-1]
        else:
            word = ''
            off = len(digits(x))+m+3
        read(weight,A,x,off,word)
        # All higher parts divide exactly for the full one- or two-step itinerary.
        t = 2 if is_return and digits(A)[:2] in ('11','12') else 1
        check(A%2**t==0,"inexact top division")
        y,total = x,0
        for _ in range(t):
            e = y%2
            y = (3**e*y+e)//2
            total += e
        read(-weight,3**total*(A//2**t),y,off+total,quotient(word,2**t))
        steps += weight*t
        odd += weight*total
    check(steps>0 and not any(boundary.values()),"unbalanced end pair")
    for d,row in enumerate(hist):
        check(not any(row.values()),f"moment {d} failed")
    ratio = Fraction(odd,steps)
    check(ratio==Fraction(data['ratio']),"wrong fraction")
    print(f"{'R' if is_return else 'T'}, k={k}, m={m}, Q={Q}, d={D}. "
          f"{len(data['rows'])} weighted steps at length {L}. "
          f"{len(hist[0])+1} interior bins and {len(boundary)} joint end bins agree. Odd fraction {ratio}.")
    return ratio


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',nargs='?',type=Path)
    opt = parser.parse_args()
    if opt.source:
        verify(json.loads(opt.source.read_text()))
    else:
        from fixed import fixed
        verify(fixed())

