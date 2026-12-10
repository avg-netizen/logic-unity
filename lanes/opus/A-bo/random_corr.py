"""Random E(m)-paths (seeded) from L(n) and L(n+1) in parallel; check D' = head(n) ++ rel_c(D)
at every step; count successor steps taken.  Run from ROOT:
python3 -B lanes/opus/A-bo/random_corr.py n samples depth seed"""
import json, random, sys
sys.path.insert(0, 'lanes/opus/A-bo')
import recursive_limit as R
import blp


def main(n=1, S=40, Dp=30, seed=1):
    rnd = random.Random(seed)
    c, H = 2*n + 5, R.head(n)
    L, L2 = R.run(R.paired(n))[0], R.run(R.paired(n + 1))[0]
    steps = succ = 0; bad = []; maxlen = 0
    for s in range(S):
        p, q = L, L2
        for d in range(Dp):
            if blp.case(p) == 'successor':
                succ += 1
            m = rnd.choice((1, 1, 2, 3))
            a, b = R.step(p, m), R.step(q, m)
            if a is None or b is None:
                break
            steps += 1
            if R.cat(H, R.rel(c, a)) != b:
                bad.append({'sample': s, 'depth': d, 'n_side': blp.show(a), 'n1_side': blp.show(b)}); break
            p, q = a, b
            maxlen = max(maxlen, blp.length(p))
            if blp.length(p) > 300:
                break
    return {'n': n, 'samples': S, 'steps': steps, 'successor_steps': succ, 'max_len': maxlen,
            'divergences': len(bad), 'first': bad[:2]}


if __name__ == '__main__':
    print(json.dumps(main(*[int(x) for x in sys.argv[1:]]), indent=1))
