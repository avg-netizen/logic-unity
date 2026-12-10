"""Find binary prefix rows separated by suffix comparisons, using exact integer ancestry."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "C-triangular"))
from binary_paths import bits, derive, NAMES
from mixed_suffix_search import finite_tree


def positions(p, s):
    a = 1 << (s.bit_length() - 1)
    return (p - 1) * a + s


def orders(prefixes, suffix_limit, enter, leave):
    n = len(prefixes)
    wanted = set(range(1, 1 << (n - 1)))
    candidates = {}
    suffix_pairs = combinations(range(1, suffix_limit + 1), 2)
    table = [[]] + [[enter[positions(p, s)] for p in prefixes] for s in range(1, suffix_limit + 1)]
    ends = [[]] + [[leave[positions(p, s)] for p in prefixes] for s in range(1, suffix_limit + 1)]
    for a, b in suffix_pairs:
        mask = 0
        for i, (x, y) in enumerate(zip(table[a], table[b])):
            if y <= x <= ends[b][i]:
                mask |= 1 << i
            elif not x <= y <= ends[a][i]:
                break
        else:
            if mask >= 1 << (n-1):
                mask = (1 << n) - 1 - mask
                pair = b, a
            else:
                pair = a, b
            if mask in wanted:
                candidates.setdefault(mask, []).append(pair)
    return candidates


def sample(nprefix, suffix_limit, tuple_size):
    _, enter, leave = finite_tree(positions(nprefix, suffix_limit))
    histogram = {}
    best = {}
    for ps in combinations(range(1, nprefix + 1), tuple_size):
        cs = orders(ps, suffix_limit, enter, leave)
        score = len(cs)
        histogram[score] = histogram.get(score, 0) + 1
        if score not in best:
            best[score] = ps, {m: v[0] for m, v in cs.items()}
        if score == (1 << (tuple_size-1))-1:
            print("all splits", ps, {m: v[0] for m, v in cs.items()}, flush=True)
            return
    print("split count histogram", histogram, "best", best[max(best)])


if __name__ == "__main__":
    sample(*map(int, sys.argv[1:]))


def isolations(ps, cs):
    """Keep a short path strict at each isolated row; allow weak order elsewhere."""
    results = []
    n = len(ps)
    for i in range(n):
        mask = 1 << i
        rev = mask >= (1 << (n - 1))
        if rev:
            mask = (1 << n) - 1 - mask
        choices = []
        for a, b in cs.get(mask, []):
            if rev:
                a, b = b, a
            paths = []
            for j, p in enumerate(ps):
                x, y = positions(p, a), positions(p, b)
                if i != j:
                    x, y = y, x
                paths.append(derive("<" + bits(x) + ">", "<" + bits(y) + ">"))
            if set(s for s, _ in paths[i]) == set(NAMES):
                choices.append((sum(map(len, paths)), a, b, paths))
        if not choices:
            return
        results.append(min(choices))
    return results


def ranked(end, nprefix, suffix_limit):
    _, enter, leave = finite_tree(positions(nprefix, suffix_limit))
    data = []
    for ps in combinations([p for p in range(1, nprefix + 1) if bits(p).endswith(end)], 3):
        cs = orders(ps, suffix_limit, enter, leave)
        if len(cs) == 3:
            res = isolations(ps, cs)
            if res:
                data.append((sum(row[0] for row in res), ps, res))
    if data:
        _, ps, res = min(data)
        print(end, "certificates", len(data), "shortest", ps, [(row[1:3], list(map(len,row[3]))) for row in res])
        return ps, res
    print(end, "no certificate")


def numeric_cuts(nprefix, suffix_limit, levels):
    """Find alternating comparisons in the numeric order of equal-length prefixes."""
    _, enter, leave = finite_tree(positions(nprefix, suffix_limit))
    best = None
    for a, b in combinations(range(1, suffix_limit+1), 2):
        for e in range(nprefix.bit_length()):
            runs = []
            for p in range(1 << e, min(nprefix + 1, 2 << e)):
                x, y = positions(p,a), positions(p,b)
                forward = enter[y] <= enter[x] <= leave[y]
                if not forward and not enter[x] <= enter[y] <= leave[x]:
                    continue
                if not runs or runs[-1][0] != forward:
                    runs.append((forward, []))
                runs[-1][1].append((p, x, y))
            if len(runs) < levels:
                continue
            for i in range(len(runs)-levels+1):
                rows = []
                for forward, choices in runs[i:i+levels]:
                    candidates = []
                    for p, x, y in choices:
                        if not forward:
                            x, y = y, x
                        path = derive("<"+bits(x)+">", "<"+bits(y)+">")
                        candidates.append((len(path),p,x,y,path))
                    rows.append(min(candidates))
                if {name for row in rows for name, _ in row[-1]} == set(NAMES):
                    candidate=(sum(r[0] for r in rows),a,b,rows)
                    if best is None or candidate < best:
                        best=candidate
    if best:
        print("prefix order", levels, best[:3], [r[:4] for r in best[3]])
    else:
        print("no prefix order", levels)
    return best


def bit_balance(nprefix, suffix_limit):
    """Separate the two diagonals of a Boolean rectangle in the equal-length prefixes."""
    _, enter, leave = finite_tree(positions(nprefix,suffix_limit))
    best = None
    for a,b in combinations(range(1,suffix_limit+1),2):
        for e in range(nprefix.bit_length()):
            groups=[[],[]]
            for p in range(1 << e,min(nprefix+1,2 << e)):
                x,y=positions(p,a),positions(p,b)
                if enter[y] <= enter[x] <= leave[y]:
                    groups[0].append(p)
                elif enter[x] <= enter[y] <= leave[x]:
                    groups[1].append(p)
            pairs={(p & q,p ^ q):(p,q) for p,q in combinations(groups[0],2)}
            for r,s in combinations(groups[1],2):
                pair=pairs.get((r & s,r ^ s))
                if pair is None:
                    continue
                rows=[]
                for p,rev in [(p,False) for p in pair]+[(r,True),(s,True)]:
                    x,y=positions(p,a),positions(p,b)
                    if rev:
                        x,y=y,x
                    path=derive("<"+bits(x)+">","<"+bits(y)+">")
                    rows.append((len(path),p,x,y,path))
                if {name for row in rows for name, _ in row[-1]} == set(NAMES):
                    candidate=(sum(r[0] for r in rows),a,b,rows)
                    if best is None or candidate < best:
                        best=candidate
    if best:
        print("balanced bits",best[:3],[r[:4] for r in best[3]])
    else:
        print("no balanced bits")
    return best
