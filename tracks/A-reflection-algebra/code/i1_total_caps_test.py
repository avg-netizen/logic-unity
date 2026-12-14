"""Stress test of the totality hypothesis `TotalCaps` (2026-12-13).

`TotalCaps` in lean/LogicUnity/CrossRepo/StepwiseReachSound.lean says that the
reach calculator returns a cap for every valid core code. This runs the Python
supplier (i1_collapsing_supplier.py, the implementation the Lean one was
checked against on 148 codes) over the fair enumeration of core codes and
counts failures: an exception in `reach`, or a result that is not a valid
core code. Bounded evidence about the Python calculator only.

    python3 i1_total_caps_test.py COUNT [SECONDS]
"""
import sys, time, collections
import i1_collapsing_supplier as S

if __name__ == '__main__':
    limit = int(sys.argv[1]); secs = float(sys.argv[2]) if len(sys.argv) > 2 else 300
    t0 = time.time(); n = 0; errs = collections.Counter(); bad = []; maxlvl = 0; maxlen = 0
    def lvl(t): return max([0] + [max(x.level, lvl(x.argument)) for x in t])
    for c in S.core_codes():
        n += 1
        try:
            r = S.reach(c)
            if not S.valid(r) or (r and r[0].level != 0):
                errs['result not a core code'] += 1
                if len(bad) < 5: bad.append(c)
        except Exception as e:
            errs[type(e).__name__ + ': ' + str(e)[:50]] += 1
            if len(bad) < 5: bad.append(c)
        if n % 1000 == 0: maxlvl = max(maxlvl, lvl(c)); maxlen = max(maxlen, len(c))
        if n >= limit or time.time() - t0 > secs: break
    print('core codes tested', n, 'seconds %.0f' % (time.time() - t0), 'largest level sampled', maxlvl)
    print('failures', sum(errs.values()), dict(errs))
    for b in bad: print('  ', S.render(b))
