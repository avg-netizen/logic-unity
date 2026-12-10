"""Probe the only place the relative simulation can fail: after a deletion, the new last
row of D is a (0,1,2,...) row, but in the image it was transported with +c (no 'kept').
For prefixes D' of descent nodes D (n = 1 side) ending in a (0,1,2,...) row, compare
  n+1 side: run(head ++ relAll_c(D'))   (all rows shifted, as after a deletion)
  n   side: head ++ rel_c(run(D'))     (predicted by the correspondence)
run = M moves to the next non-M case. Run from ROOT: python3 -B lanes/opus/A-bo/deletion_probe.py"""
import json, sys
sys.path.insert(0, 'lanes/opus/A-bo')
sys.argv = sys.argv[:1]
import recursive_limit as R
import blp


def relAll(c, p):
    rows, steps = p[0][1:], p[1][1:]
    return tuple(tuple(x + c for x in r) for r in rows), steps


def main():
    H, c = R.head(1), 7
    L = R.run(R.paired(1))[0]
    nodes = [L] + [R.step(L, m) for m in (1, 2, 3)] + [R.step(R.step(L, 1), m) for m in (1, 2)]
    out = []
    for D in nodes:
        for k in range(3, blp.length(D)):
            Dp = (D[0][:k], D[1][:k])
            if Dp[0][-1][:3] != (0, 1, 2):
                continue
            cs = blp.case(Dp)
            try:
                a, ka = R.run(Dp, 60)
                b, kb = R.run(R.cat(H, relAll(c, Dp)), 60)
            except AssertionError:
                out.append({'k': k, 'last': Dp[0][-1], 'result': 'M-run > 60'}); continue
            pred = R.cat(H, R.rel(c, a))
            out.append({'k': k, 'last': Dp[0][-1], 'case_n': cs, 'case_after_n': blp.case(a),
                        'case_after_n1': blp.case(b), 'moves': (ka, kb), 'match': pred == b,
                        'n1_tail': ' '.join(blp.show(b).split()[13:])[:200],
                        'pred_tail': ' '.join(blp.show(pred).split()[13:])[:200]})
    seen, uniq = set(), []
    for o in out:
        key = (o['k'], o['last'])
        if key not in seen:
            seen.add(key); uniq.append(o)
    return uniq


if __name__ == '__main__':
    print(json.dumps(main(), indent=1, default=str))
