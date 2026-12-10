"""Opus A7 probe: descendants of X5lim (E(m) then M moves to the next non-M case); print rows.
Run from ROOT."""
import sys
sys.path.insert(0, 'lanes/opus/A-bo'); sys.argv = sys.argv[:1]
import recursive_limit as R, blp
X5lim = (tuple([(0,1,2),(0,1,2,3),(0,1,2,3,4),(0,1,2,3,4,5),(0,1,2,5,6),(2,5,6,7),(0,1,2,7,8),
          (0,1,2,7,8,9),(7,8,9,10),(7,8,9,10,11),(7,8,9,10,11,12),(0,1,2,9,12,13)]),
         (1,1,2,2,2,1,2,3,1,2,2,3))
print('X5lim case', blp.case(X5lim))
for m in (1,2):
    e, k = R.run(blp.E(X5lim, m), 2000)
    print('E(%d)+%dM case %s rows %d' % (m, k, blp.case(e), blp.length(e)))
    for i,(r,l) in enumerate(zip(*e)):
        print('  %3d %s/%d' % (i+1, r, l))
