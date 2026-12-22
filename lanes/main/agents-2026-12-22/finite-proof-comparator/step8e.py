"""Two facts about `process` used in the proof of (S3); output in step8e.log."""
import port as P
def app(x, t):
    if t[0] == 'nil': return x
    if t[0] == 'say': return ('seq', x, t)
    if t[0] == 'seq': return app(app(x, t[1]), t[2])
    return ('seq', x, t) if P.live(t[2]) else app(x, t[1])
def occ(i, s):
    if s[0] == 'nil': return False
    if s[0] == 'say': return s[1] == i
    if s[0] == 'seq': return occ(i, s[1]) or occ(i, s[2])
    return occ(i, s[1])
S = {1: [P.NIL] + [('say', p) for p in range(3)]}
for n in range(2, 6):
    S[n] = [(k, x, y) for a in range(1, n - 1) for x in S[a] for y in S[n - 1 - a] for k in ('seq', 'loop')]
allS = [x for n in sorted(S) for x in S[n]]
small = [x for n in (1, 2, 3) for x in S.get(n, [])]
b1 = b2 = n1 = n2 = 0
for i in (1, 2):
    for Z in allS:
        if occ(i, Z): continue
        for x in small:
            n1 += 1; b1 += P.process(i, x, Z) != app(x, Z)
    for Z in small:
        if occ(i, Z): continue
        for Sx in small:
            for x in small:
                n2 += 1; b2 += P.process(i, x, app(Sx, Z)) != app(P.process(i, x, Sx), Z)
print(f'process i x Z = app x Z when i does not occur in Z: {n1} instances (scripts of size<=5 over 3 letters), failures {b1}')
print(f'process i x (app S Z) = app (process i x S) Z when i does not occur in Z: {n2} instances (sizes<=3), failures {b2}')
