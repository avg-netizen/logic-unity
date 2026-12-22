#!/usr/bin/env python3
"""Short regression tests, including uncompressed replays and negative controls."""
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from itertools import product
import random
import unittest

from construct import construct
from fixed import fixed, leading
import verify
import verify_constructed as padded
import verify_fixed as single
from width_five import graph_bound, shortcut


def expanded_fixed(data):
    """Independent whole-integer replay for small fixed-length cases only."""
    k, m, Q, D = (data[name] for name in ('k','m','Q','degree'))
    L, top, B, count = (data[name] for name in ('L','top','B','count'))
    totals = Counter()
    odd = steps = 0
    for weight,A,x,offset,index in data['rows']:
        w = int(weight,16)
        n = A*3**top + x
        if index >= 0:
            unit = int(data['blocks'][index][::-1], 3)
            n += unit*3**offset*((3**(count*B)-1)//(3**B-1))
        duration = 1
        if data['section'] and n >= 4*3**(L-2):
            duration = 2
        y = n
        for _ in range(duration):
            odd += w*(y%2)
            steps += w
            y = shortcut(y)
        for z,sign in ((n,w),(y,-w)):
            if not 3**(L-1) <= z < (2 if data['section'] else 3)*3**(L-1):
                raise ValueError("wrong length or section")
            totals['boundary', z//3**(L-m), z%(Q*3**m)] += sign
            for i in range(L-k+1):
                for d in range(D+1):
                    totals['word', z%(Q*3**k), d] += sign*i**d
                z //= 3
    if any(totals.values()):
        raise ValueError("expanded discrepancy")
    return Fraction(odd,steps)


class Checks(unittest.TestCase):
    def test_actual_shortcuts(self):
        for size in range(1,8):
            for chars in product('012', repeat=size):
                word = ''.join(chars)
                n = verify.number(word)
                n = shortcut(n) if word[0]=='0' else shortcut(shortcut(n))
                self.assertEqual(n,verify.number(verify.step(word)))

    def test_small_fixed(self):
        for k,Q,d,section in ((1,1,0,False),(1,1,1,True),(1,1,2,True),(1,2,0,True)):
            data = fixed(k,2,Q,d,section)
            with redirect_stdout(StringIO()):
                ratio = single.verify(data)
            self.assertEqual(ratio,expanded_fixed(data))

    def test_repeated_words(self):
        rng = random.Random(12321)
        for width in (3,5,7):
            for parity in (0,1):
                for _ in range(6):
                    digits = str(2*parity)
                    history = digits*width  # first trit resets carry, the rest reset the window
                    run = ''.join(rng.choice('012') for _ in range(7))+history
                    block = ((run,rng.randrange(2,33)),('212',1))
                    X = int(''.join(t*r for t,r in block)[::-1],3)
                    h = rng.randrange(width,2*width+31)
                    n = (2*X+2*parity)*3**h-parity
                    for y,pad,reader in ((n,h,padded.doubled(block,parity)),
                                         (shortcut(n),h+parity,block)):
                        fast = [Counter() for _ in range(5)]
                        length = padded.record(fast,width,1,digits,pad,reader)
                        value = single.digits(y)[::-1]
                        self.assertEqual(length,len(value))
                        text = '<'*(width//2)+value+'>'*(width//2)
                        slow = [Counter() for _ in range(5)]
                        for i in range(length):
                            for d in range(5):
                                slow[d][text[i:i+width]] += i**d
                        self.assertEqual(slow,fast)

    def test_changed_fixed_mass(self):
        data = fixed()
        mass,*row = data['rows'][0]
        data['rows'][0] = (hex(1+int(mass,16)),*row)
        with self.assertRaisesRegex(ValueError,'unbalanced end pair'):
            single.verify(data)

    def test_changed_padded_mass(self):
        rows = list(construct(3,degree=2))
        w,*rest = rows[0]
        rows[0] = (w+1,*rest)
        with self.assertRaisesRegex(ValueError,'unbalanced moment'):
            padded.verify(3,rows,degree=2)

    def test_incomplete_repeats(self):
        with self.assertRaisesRegex(ValueError,'carry not periodic'):
            list(padded.doubled([('2',5)],0))
        with self.assertRaisesRegex(ValueError,'window history not periodic'):
            padded.record([Counter()],5,1,'0',4,[('12',4)])

    def test_extremes(self):
        for m in range(2,7):
            for hi in (True,False):
                x,_ = leading(m,False,hi)
                self.assertEqual(x,leading(m,True,hi)[0])
                if m%2==0:
                    self.assertEqual(x,graph_bound(m+1,hi)[0])
                self.assertEqual(hi,3**x.numerator>2**x.denominator)


if __name__ == '__main__':
    unittest.main(verbosity=2)
