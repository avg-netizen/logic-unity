"""Two infinite words for NOTE.md, section 9: copies of the part from an ancestor r on, raised; last visits j -> j2."""
def arrow(x, r, j):
    """copy x[r:j] with raise d = x[j]-x[r] >= 0, r an ancestor of everything in x[r:j]; next place where x is lower, or None"""
    d = x[j]-x[r]
    if d < 0 or any(c <= x[r] for c in x[r+1:j]): return None
    for p in range(j, len(x)):
        c = x[p-(j-r)]+d
        if x[p] < c: return p
        if x[p] > c: return None
    return None
def rt(x, p, n): return [c-x[p] for c in x[p:p+n]]
# (1) one place dominates late tails, but the greatest tail begins elsewhere
x = [0, 1, 3, 5]+[1]*40
print('(1) chain from 5:', all(arrow(x, 0, j) == j+1 for j in range(5, 40)), ' tails 0,1,5:', rt(x, 0, 4), rt(x, 1, 4), rt(x, 5, 4))
# (2) no ancestor of late places has a tail above all late tails
x = []; B = []; W = []
for k in range(14):
    B.append(len(x)); x.append(k); W.append(len(x)); x += [k+1]+[k+3]*(k+1)+[k+5]
x += [14]
ok = True
for k in range(2, 11):
    j2 = arrow(x, B[k], B[k+1]); low = W[k+1]+1+(k+1)
    ok &= j2 == low                                   # lowered where W_(k+1) gets one letter more
    ok &= arrow(x, W[k+1], j2) == B[k+2]              # then a copy inside W_(k+1), up to the next B
print('(2) chain:', ok, ' every root of W beats every B:', all(rt(x, W[a], 4) > rt(x, B[b], 4) for a in range(11) for b in range(11)))
print('    B are ancestors of all that follows:', all(all(c > x[b] for c in x[b+1:]) for b in B[:12]), ' W not:', all(any(c <= x[w] for c in x[w+1:]) for w in W[:12]))
