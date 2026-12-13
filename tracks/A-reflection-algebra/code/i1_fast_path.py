"""Fast single-successor path engine for patterns whose completions are trivial (2026-12-13).

Mutable-array version of the raw path with deletion, successor and M calls only.
An M call pops the last row and appends the copied rows; cost is the size of the
copied block, not of the pattern. A completion with a nonempty set T, or a limit
row, stops the run (the slow engine of blp.py is then needed). `--check N`
compares the first N steps with blp.py.

    python3 i1_fast_path.py "ROWS" STEPS [--check N]
    ROWS above the base, e.g. "0,1,2,3,4/2 2,4,5/1"
"""
import sys, time

def run(rows, steps, cap, report=None):
    rows = list(rows); steps = list(steps); n = 0; succ = 0; peak = len(rows)
    while n < cap:
        L = len(rows)
        if L == 2: return 'zero', n, succ, peak, rows, steps
        t = rows[-1]; l = steps[-1]
        new = None
        if len(t) >= l + 2 and t[-(l + 2)] >= 1:
            lo = t[-(l + 2)]; hi = t[-(l + 1)]; h = t[0]; top = t[-2]
            new = []
            for i in range(lo - 1, hi - 1):
                s = rows[i]; out = []
                for x in s:
                    if x > hi: out = None; break
                    if x < h: out.append(x)
                    elif x < lo:
                        if x in t: out.append(t[t.index(x) + l])
                        else: out = None; break
                    else: out.append(top + x - lo)
                if out is None: new = None; break
                new.append((tuple(out), steps[i]))
        if new is None:
            rows.pop(); steps.pop(); n += 1; continue
        if t[:3] == (0, 1, 2) and len(t) == 6 and l == 3: return 'limit', n, succ, peak, rows, steps
        if t[:3] == (0, 1, 2) and len(t) == 5:
            rows.pop(); steps.pop(); succ += 1; n += 1; continue
        rows.pop(); steps.pop()
        for s, sl in new: rows.append(s); steps.append(sl)
        for j in range(len(rows) - 1, L - 2, -1):
            s = rows[j]
            if len(s) > 3 and len(s) % 2 == 1:
                sl = steps[j]; lo2 = s[sl - 1]; x = rows[s[sl] - 1][-3] if s[sl] > lo2 else None
                if x is not None and x > lo2: return 'completion', n, succ, peak, rows, steps
        n += 1
        if len(rows) > peak: peak = len(rows)
        if report and n % report == 0: print('  step', n, 'length', len(rows), 'peak', peak, flush=True)
    return 'cap', n, succ, peak, rows, steps

def parse(text):
    rows = [(0, 1, 2), (0, 1, 2, 3)]; steps = [1, 1]
    for w in text.split():
        a, b = w.split('/'); rows.append(tuple(int(x) for x in a.split(','))); steps.append(int(b))
    return rows, steps

if __name__ == '__main__':
    rows, steps = parse(sys.argv[1]); cap = int(sys.argv[2])
    if '--check' in sys.argv:
        from blp import case, M, delete
        N = int(sys.argv[sys.argv.index('--check') + 1])
        p = (tuple(rows), tuple(steps))
        for k in range(1, N + 1):
            c = case(p)
            if c in ('zero', 'limit'): break
            p = M(p) if c == 'M' else delete(p)
            r = run(rows, steps, k)
            assert (tuple(r[4]), tuple(r[5])) == p, ('mismatch at step', k)
        print('agrees with blp.py for', k, 'steps')
    t0 = time.time()
    r = run(rows, steps, cap, report=cap // 10 if cap >= 10 else None)
    print(r[0], 'steps', r[1], 'successor calls', r[2], 'peak length', r[3], 'final length', len(r[4]), 'seconds %.1f' % (time.time() - t0))
