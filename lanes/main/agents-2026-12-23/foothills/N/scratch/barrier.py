"""Brute-force check of the crossing step in NOTE.md, section 7.  v is the greatest of its rotations and primitive, g v^w has all
tails <= v^w.  A place j lies in the run of v's, p = x[r..j] any part ending there, x goes on with p^w up to a place j2 where
the letter is lowered.  Claim: if x agrees with v^w from j+1 up to the next start k of v, and j < k <= j2, then x[k..j2]
does not agree with v^w up to j2, nor is it greater at the first difference."""
import itertools
cnt = bad = seam = 0
for A, nv, ng in ((2, 7, 5), (3, 5, 3)):
    for n in range(1, nv+1):
        for v in itertools.product(range(A), repeat=n):
            if any(v[i:]+v[:i] >= v for i in range(1, n)): continue
            for m in range(ng+1):
                for g in itertools.product(range(A), repeat=m):
                    x = g+v*(m//n+4); vv = v*(len(x)//n+8)
                    if any(x[i:] > vv[:len(x)-i] for i in range(m)): continue
                    for j in range(m, m+2*n):
                        k = m+((j-m)//n+1)*n              # next start of v after j
                        for r in range(j+1):
                            p = x[r:j+1]; w = p*(3*n//len(p)+4)
                            e = k-j-1
                            for j2 in range(j+1, j+1+min(len(w), 2*len(p)+2*n)):
                                c = w[j2-j-1]
                                if j2 < k: continue
                                if w[:e] != vv[(j+1-m) % n:][:e]: break
                                for low in range(c):
                                    y = w[e:j2-j-1]+(low,); cnt += 1
                                    if y >= vv[:len(y)]: bad += 1
print('crossings tried', cnt, 'against the claim', bad)
