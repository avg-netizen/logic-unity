# Python port of the Lean navigator `nav` of RoadCrossRootWalkCut (target = the child U; stop at
# a successor call with child U; cut to lcp+1; else least child that is not a prefix of U).
# Prints the walks as Lean literals, and the forced tapes of `seed_forced`.
import sys
from mw import *
def navU(P, U, fuel):
    ms = []
    f = fuel
    while True:
        if case(P) == 'successor' and P[:-1] == U: return ms
        if f == 0: return None
        k = lcp(P, U)
        if k + 1 < len(P): s = ('k', k + 1)
        else:
            s = None
            for m in range(f):
                R = rawStep(P, m)
                if R is not None and not is_prefix(R, U): s = ('c', m); break
            if s is None: return None
        P = mstep(P, s)
        if P is None: return None
        ms.append(s); f -= 1
def lean(ms): return '[' + ','.join(('.call %d' % s[1]) if s[0]=='c' else ('.cut %d' % s[1]) for s in ms) + ']'
def leanTape(P): return '[' + ','.join('([%s],%d)' % (','.join(map(str, r)), l) for r, l in P) + ']'
T = epsStep
root = family(T, 0)
seed = stem + factorRows
mv = stem + img(T, pb(T, 0), factorRows, factorRows)
twin = stem + closeAt(seqB(T, factorRows, 0, 0), inscribe(atBlock(factorRows), factorRows, T)(slot(seqB(T, factorRows, 0, 0))))
im_m = img(T, pb(T, 0), factorRows, factorRows)
tg = {'seed': seed, 'pb0': stem + pb(T,0), 'move': mv, 'twin': twin,
      'mv_m_s': stem + img(T, pb(T, 1), im_m, factorRows), 'mv_m_m': stem + img(T, pb(T, 1), im_m, im_m)}
for name, U in tg.items():
    for fuel in range(0, 200):
        ms = navU(root, U, fuel)
        if ms is not None: break
    assert nameCut(root, ms) == U
    print(name, 'least fuel', fuel, 'steps', len(ms), 'same as X-navigator:', ms == nav(root, U + [succRow(U)]))
    print('  ', lean(ms))
# forced tapes
B = seed
P1 = B + [stub(9)]
print('case P1', case(P1)); P2 = rawStep(P1, 0); print('P2', len(P2), case(P2), leanTape(P2[8:]))
P3 = rawStep(P2, 0); print('P3', len(P3), leanTape(P3[8:]))
P4 = P3[:9]; print('P4', case(P4), leanTape(P4[8:]))
P5 = rawStep(P4, 0); print('P5', len(P5), leanTape(P5[8:]))
P6 = P5[:9]; print('P6', case(P6), leanTape(P6[8:]))
Z = rawStep(P6, 0); print('Z', len(Z), leanTape(Z[8:]), 'case Z[:9]', case(Z[:9]))
print('stem', leanTape(stem), 'factorRows', leanTape(factorRows))
print('root', leanTape(root))
