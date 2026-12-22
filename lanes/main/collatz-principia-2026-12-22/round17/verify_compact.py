#!/usr/bin/env python3
"""Whole-integer replay of the two small balances from Compact.lean."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import re

from verify import number, step, require


def rows(tag):
    source = Path(__file__).with_name("Compact.lean").read_text(encoding="utf-8")
    data = source.split(f"def {tag}Rows : List Edge :=",1)[1].split("theorem",1)[0]
    pattern = r"⟨\[([012,]+)\], \[([012,]+)\], 1, (\d+)⟩"
    require(re.sub(pattern,"",data).replace(",","").split()==["[","]"],"bad syntax")
    for a,b,w in re.findall(pattern,data):
        yield a.replace(",",""),b.replace(",",""),int(w)


def replay(tag, length, width, modulus, count):
    endpoints, counts, positions = Counter(), Counter(), Counter()
    seen = set()
    total = odd = duration = 0
    for a,b,w in rows(tag):
        require(a not in seen and w>0 and step(a)==b, "invalid return")
        seen.add(a)
        n = number(a)
        total += w
        t = 1 if n<4*3**(length-2) else 2
        for _ in range(t):
            e = n%2
            odd += w*e
            duration += w
            n = (3**e*n+e)//2
        require(n==number(b), "shortcut mismatch")
        for word,weight in ((a,w),(b,-w)):
            x = number(word)
            require(len(word)+1==length and x%3, "invalid length or unit")
            endpoints[x//3**(length-2),x%(9*modulus)] += weight
            for i in range(length+1-width):
                z = (x//3**i)%(3**width*modulus)
                counts[z] += weight
                positions[z] += i*weight
    require(len(seen)==count, "wrong size")
    require(all(not any(h.values()) for h in (endpoints,counts,positions)),"failed balance")
    fraction = Fraction(odd,duration)
    require(fraction==Fraction(2,3), "wrong fraction")
    print(f"{count} single R steps, length {length}, width {width}, modulus {modulus}. "
          f"All end, count and position bins agree. Weight {total}. Odd fraction {fraction}.")


if __name__ == "__main__":
    replay("one",10,1,2,8)
    replay("two",24,2,4,50)

