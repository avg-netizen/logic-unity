"""Pass tables. Points have kinds; a last leaf of kind i>=1 goes down over the points whose kind lies in P(i), stops at the first
other one (or at the bottom), and is replaced by k raised copies of what it passed, with points of kind i-1. A leaf of kind 0
copies its parent. Forests are nested tuples ((kind, contents), ...).
A run X -> ... -> Y with X <= Y is a certificate for an endless run, if <= is kept by the steps:
  X <= Y : siblings may be inserted, and the contents of a point of kind q may be lifted into a new point of the SAME kind q.
usage: tables.py start-size max-size copies"""
import sys, itertools
from functools import lru_cache
sys.setrecursionlimit(10000)
@lru_cache(None)
def size(X): return sum(1+size(y) for _, y in X)
def step(X, P, k):
    fr = []; Y = X
    while Y[-1][1]: fr.append((Y[:-1], Y[-1][0])); Y = Y[-1][1]
    S, i = Y[:-1], Y[-1][0]
    def plug(fr, Z):
        for A, q in reversed(fr): Z = A+((q, Z),)
        return Z
    if i == 0:
        if not fr: return S
        A, j = fr[-1]
        return plug(fr[:-1], A+((j, S),)*(k+1))
    c = len(fr)
    while c > 0 and fr[c-1][1] in P[i]: c -= 1
    A = fr[c:]; Z = S
    for _ in range(k): Z = S+((i-1, plug(A, Z)),)
    return plug(fr, Z)
def show(X): return ''.join(str(q)+('('+show(Y)+')' if Y else '') for q, Y in X)
@lru_cache(None)
def sib(X, Y):                      # X <= Y, siblings inserted
    if not X: return True
    if len(X) > len(Y) or size(X) > size(Y): return False
    j = 0
    for q, A in X:                  # greedy from the left
        while j < len(Y) and not (Y[j][0] == q and con(q, A, Y[j][1])): j += 1
        if j == len(Y): return False
        j += 1
    return True
@lru_cache(None)
def con(q, X, Y):                   # contents of a point of kind q
    return sib(X, Y) or any(p == q and con(q, X, B) for p, B in Y)
def forests(n, K):
    if n == 0: yield (); return
    for m in range(n):
        for S in forests(n-1-m, K):
            for Y in forests(m, K):
                for q in range(K+1): yield S+((q, Y),)
def search(X, P, M, C, cap):
    """all runs from X through forests of size <= M with copies in C: a certificate, or how many forests were seen"""
    par = {X: None}; todo = [X]
    while todo and len(par) < cap:
        Y = todo.pop()
        if not Y: continue
        for k in C:
            Z = step(Y, P, k)
            if size(Z) > M or Z in par: continue
            par[Z] = Y; todo.append(Z)
            if size(Z) >= size(X) and sib(X, Z):
                ch = [Z]
                while par[ch[-1]] is not None: ch.append(par[ch[-1]])
                return ch[::-1], len(par)
    return None, len(par)
if __name__ == '__main__':
    n, M, kk, cap = (int(a) for a in sys.argv[1:5]); C = range(kk+1)
    names = sys.argv[5:]
    T = {'own': {1: {1, 2}, 2: {2}}, 'less1': {1: {0, 1, 2}, 2: {2}}, 'less2': {1: {1, 2}, 2: {1, 2}}, 'all': {1: {1, 2}, 2: {0, 2}},
         '2over0': {1: set(), 2: {0}}, 'b': {1: {1}, 2: {0}}}
    for name in names:
        seen = 0; found = 0
        for m in range(1, n+1):
            for X in forests(m, 2):
                r, s = search(X, T[name], M, C, cap); seen += s
                if r:
                    found += 1
                    if found <= 3: print(name, ' -> '.join(show(Y) for Y in r[:12]), '...' if len(r) > 12 else '', len(r), flush=True)
        print(name, 'starts', sum(1 for m in range(1, n+1) for _ in forests(m, 2)), 'certificates', found, 'forests seen', seen, flush=True)
