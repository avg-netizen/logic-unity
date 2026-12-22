"""Scratch port of the Lean tape constructors (lists of (row, step)), with Qi's operations.
Patterns here are lists of (tuple row, step). Used only for exploration."""
import sys
sys.setrecursionlimit(100000)

def nodeRow(p, j):
    return ((0,1,2,j,j+1),2) if p == 0 else ((0,1,2,p,j,j+1),3)
base = [((0,1,2),1),((0,1,2,3),1)]
leaf = [nodeRow(0,3)]
stem = base + leaf
def slot(U): return len(stem) + len(U) + 1
factorRows = [nodeRow(3,4), ((3,4,5,6),1), ((3,4,5,6,7),2), ((5,6,7,8),1), nodeRow(6,8)]
def stub(j): return ((3,4,j,j+1),1)
def epsStep(j): return [stub(j), nodeRow(j,j+1)]
def readAt(j,p,k): return ((3,4,j,p,k,k+1),3)
def back(j,k): return ((3,4,j,k,k+1),2)
def pairAt(j,k): return [back(j,k), nodeRow(j,k+1)]
def arityPair(j,k,a): return [readAt(j,k,a), nodeRow(j,a+1)]
def sh(a,d,x): return x if x < a else x+d
def jump(pivot,d,x): return 3+min(pivot,d) if x == 3 else sh(4,d,x)
def mapRow(f, r): return (tuple(f(x) for x in r[0]), r[1])
def relabel(pivot,d,V): return [mapRow(lambda x: jump(pivot,d,x), r) for r in V]
def placed(T,V,j):
    Tj = T(j)
    return Tj + relabel(j-3, j-4+len(Tj), V)
def extendBy(V,A):
    def f(j,k):
        Ajk = A(j,k)
        return Ajk + placed(lambda a: arityPair(j,k,a), V, k+len(Ajk))
    return f
def atBlock(V): return extendBy(V, pairAt)
def attach(A,T):
    def f(j):
        Tj = T(j)
        return Tj + A(j, j+len(Tj))
    return f
def writeAt(A,V): return lambda j: (lambda k: placed(lambda kk: A(j,kk), V, k))
def inscribe(A,V,T):
    def f(j):
        Tj = T(j)
        return Tj + placed(lambda kk: A(j,kk), V, j+len(Tj))
    return f
def movePosition(T):
    def f(j):
        a = attach(atBlock([]),T)(j)
        return a + [readAt(j, j+len(attach(pairAt,T)(j)), j+len(a))]
    return f
def capStep(T): return lambda j: T(j) + [nodeRow(j, j+len(T(j)))]
def largeRows(T): return capStep(movePosition(T))
def lifted(T,n):
    for _ in range(n): T = largeRows(T)
    return T
def family(T,n): return stem + factorRows + largeRows(lifted(T,n))(slot(factorRows))
def bRows(T,m): return factorRows + movePosition(lifted(T,m))(slot(factorRows))
def wRows(T,m): return factorRows + attach(atBlock(factorRows), lifted(T,m))(slot(factorRows))

# ---- Qi operations on list-of-(row,step) ----
def fromEnd(t,k): 
    i = len(t)-k
    return t[i] if 0 <= i < len(t) else 0
def ap(s,t,l):
    if len(t) < l+2 or fromEnd(t,l+2) == 0: return None
    lim, a = fromEnd(t,l+1), fromEnd(t,l+2)
    out = []
    for x in s:
        if x > lim: return None
        if x < t[0]: out.append(x)
        elif x < a:
            if x not in t: return None
            i = t.index(x)+l
            out.append(t[i] if i < len(t) else 0)
        else: out.append(t[-2]+x-a)
    return tuple(out)
def copied(p):
    n = len(p)
    if n == 2: return None
    t,l = p[-1]
    if len(t) < l+2: return None
    a, b = fromEnd(t,l+2), fromEnd(t,l+1)
    if a < 1: return None
    new = list(p[:-1])
    for i in range(a, b):
        r = ap(p[i-1][0], t, l)
        if r is None: return None
        new.append((r, p[i-1][1]))
    return new
def kind(p):
    if len(p) == 2: return "zero"
    s,l = p[-1]
    if s[:3] == (0,1,2) and len(s) == 6 and l == 3: return "limit"
    if s[:3] == (0,1,2) and len(s) == 5: return "successor"
    return "M"
def case(p):
    if len(p) == 2: return "zero"
    if copied(p) is None: return "del"
    return kind(p)
def suitable(s): return len(s) > 3 and len(s) % 2 == 1
def comp(p,i,T):
    T = sorted(T); u = len(T)
    if u == 0: return p
    if not (1 <= i <= len(p)): return p
    s,l = p[i-1]
    new = list(p[:i-1])
    for r in range(u):
        new.append((s[:l]+tuple(T[:r+1])+s[l:-1]+tuple(range(i+1,i+r+2)), l+r+1))
    new.append((s[:l]+tuple(T)+s[l:-1]+tuple(range(i+1,i+u+2)), l+u))
    for k in range(i,len(p)):
        new.append((tuple(x+u if x > i else x for x in p[k][0]), p[k][1]))
    return new
def getD(s,i,d=0): return s[i] if 0 <= i < len(s) else d
def chainXs(p,lo,fuel,x):
    out = []
    while True:
        if fuel == 0: out.append(x); return out
        if lo < x:
            out.append(x)
            row = p[x-1][0] if 1 <= x <= len(p) else ()
            x = fromEnd(row,3); fuel -= 1
        else:
            out.append(x); return out
def fullcomp(p,i):
    if not (1 <= i <= len(p)): return p
    s,l = p[i-1]
    xs = chainXs(p, getD(s,l-1), getD(s,l), getD(s,l))
    return comp(p,i,xs[1:][:-1])
def M(p):
    q = copied(p)
    if q is None: return None
    ks = [k for k in reversed(range(len(q))) if suitable(q[k][0])]
    acc = q
    for k in ks:
        acc = fullcomp(acc,k+1)
    return acc
def E(p,m):
    t,_ = p[-1]
    a = fromEnd(t,3)
    q = list(p[:-1])
    for _ in range(m):
        q = copied(q+[((a,len(q)+1,len(q)+2),1)])
        if q is None: return None
    return q
def rawStep(p,j):
    c = case(p)
    if c == "zero": return None
    if c in ("del","successor"): return list(p[:-1]) if j == 0 else None
    if c == "M": return M(p) if j == 0 else None
    return E(p,j+1)
def is_prefix(a,b): return len(a) <= len(b) and b[:len(a)] == a
def show(p, start=0):
    for i,(r,l) in enumerate(p[start:], start+1):
        print(f"  {i:3d}: {r}/{l}")
