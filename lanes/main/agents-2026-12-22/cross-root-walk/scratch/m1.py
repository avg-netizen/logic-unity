# Navigator runs at the epsilon base: names (walks with cuts) for the seed image, for the image
# of `move seed seed`, for the first self-position bases, and for the chain twin of `missed`.
# Each walk is re-checked by nameCut (evaluation of the walk), independent of how it was found.
import sys, time
from mw import *
T = epsStep
root = family(T, 0)
def run(name, P):
    X = P + [succRow(P)]
    t0 = time.time(); tr = []
    ms = nav(root, X, trace=tr)
    if ms is None: print(name, ': navigator FAILED'); return
    ok = nameCut(root, ms) == P
    print('%s (%d rows)\n   walk with cuts, %d steps (%d calls, %d cuts), longest tape %d rows, check nameCut = target: %s, %.2fs\n   %s'
          % (name, len(P), len(ms), sum(1 for s in ms if s[0]=='c'), sum(1 for s in ms if s[0]=='k'), max(tr), ok, time.time()-t0, fmt(ms)), flush=True)
    return ms
seed = stem + factorRows
run('seed image  stem ++ factorRows', seed)
run('first self-position base  stem ++ pb 0', stem + pb(T, 0))
run('stem ++ pb 1', stem + pb(T, 1))
mv = stem + img(T, pb(T, 0), factorRows, factorRows)
assert mv == stem + pb(T,0) + inscribe(atBlock(factorRows), factorRows, T)(slot(pb(T,0)))
run('image of move seed seed  stem ++ img (pb 0) factorRows factorRows', mv)
twin = stem + closeAt(seqB(T, factorRows, 0, 0), inscribe(atBlock(factorRows), factorRows, T)(slot(seqB(T, factorRows, 0, 0))))
run('chain twin of `missed`  stem ++ closeAt (pb 0) (inscribed step)', twin)
mRows = img(T, factorRows, factorRows, factorRows)
missed = stem + closeAt(mRows, inscribe(atBlock(factorRows), factorRows, T)(slot(mRows)))
print('missed itself (not in any chain cone by missed_absent):', nav(root, missed + [succRow(missed)]) )
