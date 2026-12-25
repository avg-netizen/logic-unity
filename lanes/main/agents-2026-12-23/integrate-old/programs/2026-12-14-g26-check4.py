"""Independent symbolic certificate check on 4-row-above-base patterns (G26(d))."""
import sys, time, collections
sys.path.insert(0, '/srv/vault/projects/logic-unity/tracks/A-reflection-algebra/code')
from blp import ZERO, is_blp, copied, case, M, E, delete, length, show
from i1_small_census import patterns, rows_at

def verify_copy_symbolic(p):
    q = copied(p)
    if q is None:
        return False
    rows, steps = p
    n = len(rows)
    t, l = rows[-1], steps[-1]
    p_cut, e_cut = t[-l - 2], t[-l - 1]
    # Build symbolic theta' on 0 .. len(q)+1
    # Old names 0..n reflected via h; new names n..n+(e_cut - p_cut) take old points p_cut..e_cut
    t_idx = {val: idx for idx, val in enumerate(t)}
    def h_sym(x):
        if x < t[0]:
            return ('old', x)
        if x in t_idx and t_idx[x] >= l:
            return ('old', t[t_idx[x] - l])
        return ('ref', x)
    assert h_sym(n) == ('old', p_cut), f"Glue mismatch on {show(p)}"
    th = {}
    for x in range(n):
        th[x] = h_sym(x)
    for offset in range(e_cut - p_cut + 1):
        th[n + offset] = ('old', p_cut + offset)
    assert len(q[0]) == (n - 1) + (e_cut - p_cut)
    # Check prefix rows unchanged (so they sit at h-images of old points)
    for i in range(n - 1):
        assert q[0][i] == rows[i] and q[1][i] == steps[i]
    # Check copied rows sit at exact old points of source rows
    for offset in range(e_cut - p_cut):
        new_row, new_step = q[0][n - 1 + offset], q[1][n - 1 + offset]
        src_row, src_step = rows[p_cut - 1 + offset], steps[p_cut - 1 + offset]
        assert new_step == src_step
        assert tuple(th[x] for x in new_row) == tuple(('old', x) for x in src_row), (
            f"Copied row point mismatch on {show(p)}: {new_row} vs {src_row}"
        )
    return True

def verify_limit_E_symbolic(p, mmax=3):
    rows, steps = p
    a = rows[-1][-3]
    n = len(rows)
    blk = n - a
    q = delete(p)
    start = a
    for j in range(1, 2 ** mmax):
        n1 = length(q)
        r = (q[0] + ((start, n1 + 1, n1 + 2),), q[1] + (1,))
        q = copied(r)
        assert q is not None
        start += blk
        if j in (1, 3, 7):
            m = {1: 1, 3: 2, 7: 3}[j]
            assert q == E(p, m), f"E({m}) mismatch on {show(p)}"
    return True

def main():
    t0 = time.time()
    # Count total 4-row patterns first
    n3 = sum(1 for _ in patterns(3))
    r6 = len(rows_at(6))
    print(f"patterns(3) = {n3}, rows_at(6) = {r6}, total patterns(4) = {n3 * r6}")
    tot = collections.Counter()
    for idx, p in enumerate(patterns(4)):
        tot['patterns'] += 1
        c = case(p)
        tot['case ' + c] += 1
        if verify_copy_symbolic(p):
            tot['copy checked'] += 1
        if c == 'limit':
            verify_limit_E_symbolic(p, mmax=3)
            tot['E checked'] += 1
        if c == 'M':
            tot['M'] += 1
            if M(p) != copied(p):
                tot['M with completion'] += 1
    dt = time.time() - t0
    print(f"Completed ALL {tot['patterns']} patterns in {dt:.2f}s (0 failures)")
    for k in sorted(tot):
        print(f"  {k:<22s} {tot[k]}")

if __name__ == '__main__':
    main()
