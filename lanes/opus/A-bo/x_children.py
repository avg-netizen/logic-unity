"""Images X_k = head(1) ++ relAll_7(L1 rows 2..k) of the successor prefixes k = 3, 5 of L1
(the n = 1 side is a successor there).  Prints the first limit of X_k and its E(m)
children (after M moves), m = 1..4, with move counts.  Run from ROOT."""
import sys
sys.path.insert(0, 'lanes/opus/A-bo'); sys.argv = sys.argv[:1]
import recursive_limit as R, deletion_probe as P, blp
L = R.run(R.paired(1))[0]
for k in (3, 5):
    D = (L[0][:k], L[1][:k])
    X = R.cat(R.head(1), P.relAll(7, D))
    print('k', k, 'n=1 side case:', blp.case(D), '| image:', blp.show(X))
    b, kb = R.run(X); print('  after', kb, 'M:', blp.case(b), blp.show(b))
    for m in range(1, 5):
        e, km = R.run(blp.E(b, m), 1000)
        print('  E(%d) + %d M: %s, %d rows; rows with head (7,8): %d; limit rows (0,1,2,..)/3: %d' % (
            m, km, blp.case(e), blp.length(e), sum(1 for r in e[0] if r[:2] == (7, 8)),
            sum(1 for r, l in zip(*e) if r[:3] == (0, 1, 2) and len(r) == 6 and l == 3)))
