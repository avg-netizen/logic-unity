"""Exact arithmetic filter for the missing +--+ comparison pattern.

A suffix with multiplier A (a product of powers of 2 and 3) and offset b
has value p*2**k*A+b after a prefix of value p and k copies of f.
Reachability of integers is checked in a compressed finite Collatz tree.
"""

from array import array
import sys


def step(n):
    return n // 2 if n % 2 == 0 else (3*n+1)//2


def finite_tree(bound):
    # Link each integer to the next member of the finite interval on its orbit.
    parent = array('I', [0]) * (bound+1)
    first = array('I', [0]) * (bound+1)
    sibling = array('I', [0]) * (bound+1)
    for n in range(2, bound+1):
        m = step(n)
        while m > bound:
            m = step(m)
        parent[n] = m
        sibling[n] = first[m]
        first[m] = n
    # Entry and exit times identify ancestry exactly. Verify every node visited.
    enter = array('I', [0]) * (bound+1)
    leave = array('I', [0]) * (bound+1)
    serial = 0
    stack = [1]
    while stack:
        n = stack.pop()
        if n < 0:
            leave[-n] = serial
            continue
        serial += 1
        enter[n] = serial
        stack.append(-n)
        child = first[n]
        while child:
            stack.append(child)
            child = sibling[child]
    assert serial == bound
    return parent, enter, leave


def search(limit, p, squared=False):
    base = 4 if squared else 2
    parent, enter, leave = finite_tree(base**3*limit)
    # All slopes of suffixes starting at a given value at exponent zero.
    slopes = [[] for _ in range(limit+1)]
    two = 1
    while two*p <= limit:
        a = two
        while a*p <= limit:
            for start in range(a*p, min(a*(p+1), limit+1)):
                slopes[start].append(p*a)
            a *= 3
        two *= 2
    tested = 0
    hits = []
    for x in range(1, limit+1):
        if not slopes[x]:
            continue
        y = x
        while y:
            if y <= limit and slopes[y]:
                for a in slopes[x]:
                    x1, x2, x3 = (x+(base**k-1)*a for k in (1, 2, 3))
                    l1, h1 = enter[x1], leave[x1]
                    l2, h2 = enter[x2], leave[x2]
                    t3 = enter[x3]
                    for b in slopes[y]:
                        tested += 1
                        y1 = y+(base-1)*b
                        if not l1 <= enter[y1] <= h1:
                            continue
                        y2, y3 = y+(base**2-1)*b, y+(base**3-1)*b
                        if squared:
                            matches = enter[y2] <= l2 <= leave[y2] and t3 <= enter[y3] <= leave[x3]
                        else:
                            matches = l2 <= enter[y2] <= h2 and enter[y3] <= t3 <= leave[y3]
                        if matches and x3 != y3:
                            hits.append((x, a, y, b))
            y = parent[y]
    print("limit, prefix value, base, ordered candidates tested, hits", limit, p, base, tested, hits)


if __name__ == "__main__":
    search(int(sys.argv[1]), int(sys.argv[2]), "--squared" in sys.argv[3:])
