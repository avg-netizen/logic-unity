from rowrank import absorb
def add(V, e): return absorb(V + (e,))
def later(a, b): return (a[0], False) if b[0] <= a[0] else b
def put(V, e, m):
    if m[0] < add(V, e): return add(V, e)
    return m[0] if m[1] and all(e <= c for c in m[0]) else add(m[0], e)
