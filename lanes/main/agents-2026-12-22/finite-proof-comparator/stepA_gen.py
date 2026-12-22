import itertools
SEED = ('seed',)
mixed = {}
def words(d, L, legal_only):
    # all words of length L; legal: w[k] < d+k ; otherwise letters up to d+k (one beyond scope)
    rngs = [range(d + k) if legal_only else range(d + k + 1) for k in range(L)]
    return itertools.product(*rngs)
def compositions(total, parts):
    if parts == 0:
        if total == 0: yield ()
        return
    for a in range(1, total - parts + 2):
        for r in compositions(total - a, parts - 1): yield (a,) + r
def gen_mixed(B, legal_only):
    M = {1: [SEED]}
    for s in range(2, B + 1):
        out = [('raise', t) for t in M[s - 1]]
        # move: 1 + |p| + |q| + sum kids + L = s
        for d in range(0, s):
            for L in range(0, s):
                rest = s - 1 - L
                if rest < 2 + d: continue
                for comp in compositions(rest, 2 + d):
                    pools = [M[c] for c in comp]
                    ws = list(words(d, L, legal_only))
                    if not ws: continue
                    for parts in itertools.product(*pools):
                        p, q, kids = parts[0], parts[1], tuple(parts[2:])
                        for w in ws:
                            out.append(('move', p, q, d, kids, tuple(w)))
        M[s] = out
    return [t for s in sorted(M) for t in M[s]]

