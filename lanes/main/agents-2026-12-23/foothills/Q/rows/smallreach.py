"""python3 smallreach.py l1,l2 S: the words `back t` of smallonto.py (t normal, <= S points, below the size of 0 N):
do smaller values have smaller words; are they reached from 0 N; does the limit ever stop a leaf (against the call without limits)?"""
import sys
A = sys.argv
import smallonto as o
from rowrank import word
from limits import call
lim, S, g, size = o.lim, o.S, o.g, o.size; N = o.n + 2; no = [None] * o.n
def reached(x):
    """calls from 0 N down to x, always with the least number of copies that stays at or above x"""
    w = tuple(call((0, N), len(x), [None] * (N - 1)))
    if not w >= x: return False
    while w > x:
        if w[:len(x)] == x: w = w[:len(x) + 1] if len(w) > len(x) + 1 else w
        if w[-1] == 0: w = w[:-1]
        else:
            n = 0
            while call(w, n, lim) < x and n < len(x) + 3: n += 1
            w = call(w, n, lim)
        if w < x: return False
    return w == x
T = sorted(t for s in range(S + 1) for t in o.rows(s) if all(e[0] == 0 for e in t) and t < size and g(t) == t)
B = [tuple(word(o.back(t))) for t in T]
if __name__ == "__main__":
  dis = [(B[i], B[i + 1]) for i in range(len(B) - 1) if not B[i] < B[i + 1]]
  nr = [b for b in B if b and not reached(b)]
  fe = [b for b in B if b and call(b, 2, lim) != call(b, 2, no)]
  print(lim, "values", len(T), "| words not in order", len(dis), dis[:3], "| not reached", len(nr), nr[:4], "| limit felt", len(fe), fe[:3], flush=True)
