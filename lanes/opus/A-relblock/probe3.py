"""Opus A7 probe 3: the relative leaf. For each prefix Y1[:k], k = 11..19, run M moves to the
next non-M case and print it (the leaf behaviour that rank_append needs). Run from ROOT."""
import sys
sys.path.insert(0, 'lanes/opus/A-bo'); sys.argv = sys.argv[:1]
import recursive_limit as R, blp
exec(open('lanes/opus/A-relblock/probe.py').read().split("print('X5lim")[0].split('import recursive_limit as R, blp')[1])
Y1, k = R.run(blp.E(X5lim, 1), 2000)
for k in range(11, 20):
    D = (Y1[0][:k], Y1[1][:k])
    c0 = blp.case(D)
    e, km = R.run(D, 500)
    print('k=%d last %s/%d case %s -> after %d M: %s, %d rows, last %s' % (
        k, D[0][-1], D[1][-1], c0, km, None if e is None else blp.case(e),
        0 if e is None else blp.length(e), None if e is None else (e[0][-3:], e[1][-3:])))
