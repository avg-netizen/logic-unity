"""Single-pass word model on complete valid inputs. Run with python3 -B packets.py."""
from collections import Counter
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tracks/A-reflection-algebra/code"))
import blp

# Each letter is (step, tuple of explicit names). Slot i has implicit suffix i,i+1.
def unpack(p):
    return [(l, s[:-2]) for s, l in zip(*p)]


def pack(w):
    return (tuple(x + (i, i+1) for i, (_, x) in enumerate(w, 1)),
            tuple(l for l, _ in w))


def ready(w):
    return all(len(x) < 3 or len(x) % 2 == 0 or w[x[l]-1][1][-1] <= x[l-1]
               for l, x in w)


def step(w, m, stats):
    """None at zero. For all other cases m indexes limit choices only."""
    n = len(w)
    if n == 2:
        return None, "zero"
    l, prefix = w[-1]
    t = prefix + (n, n+1)
    c, d = t[-l-2:-l]
    out = w[:-1]
    if not c:
        return out, "del"
    # Domain of ap below c. Owners and their successors are in [c,d].
    rename = {x: t[j+l] for j, x in enumerate(t) if x < c}
    h = t[0]
    if any(h <= x < c and x not in rename for _, xs in w[c-1:d-1] for x in xs):
        return out, "del"
    if prefix == (0, 1, 2):
        return out, "successor"
    if l == 3 and len(prefix) == 4 and prefix[:3] == (0, 1, 2):
        p = prefix[-1]
        tail = w[p-1:-1]
        for j in range(1, 2**(m+1)):
            for k, xs in tail:
                out.append((k, tuple(x if x < p else x+j*len(tail) for x in xs)))
        return out, "limit"

    for i in range(c, d):
        k, xs = w[i-1]
        dest = len(out)+1
        rename[i] = dest  # first face, even when further faces follow
        ys = tuple(x if x < h else rename[x] for x in xs)
        u = []
        if len(xs) >= 3 and len(xs) % 2 and h <= xs[k] < c:
            low, high = ys[k-1:k+1]
            assert high < n
            y = w[high-1][1][-1]
            while y > low:
                u.append(y)
                y = w[y-1][1][-1]
            u.reverse()
        if not u:
            out.append((k, ys))
            continue
        stats[len(u)] += 1
        # Emit faces directly at their final addresses. No relabeling of later rows.
        for j in range(1, len(u)+1):
            out.append((k+j, ys[:k]+tuple(u[:j])+ys[k:]+tuple(range(dest, dest+j-1))))
        out.append((k+len(u), ys[:k]+tuple(u)+ys[k:]+tuple(range(dest, dest+len(u)))))
    return out, "M"


def random_word(rng, n, general):
    w = unpack(blp.ZERO)
    for i in range(3, n+1):
        mode = rng.randrange(5)
        if general and mode < 3:
            # Legal even rows, triples, and suitable rows with a ready gap.
            while True:
                size = rng.randint(1, min(i, 11))
                xs = tuple(sorted(rng.sample(range(i), size)))
                k = (size+1)//2
                if size >= 4 and size % 2 == 0:
                    k += rng.randrange(2)
                if size % 2 == 0 or size == 1 or w[xs[k]-1][1][-1] <= xs[k-1]:
                    break
            w.append((k, xs))
        elif mode < 2 or i == 3:
            w.append((2, (0, 1, 2)))
        elif mode == 2:
            w.append((3, (0, 1, 2, rng.randrange(3, i))))
        else:
            a = rng.randrange(3, i)
            w.append((1, (rng.choice([2, rng.randrange(a)]), a)))
    return w


def witness(n):
    w = unpack(blp.P_OMEGA)
    if n == 5:
        w.append((2, (0, 1, 2)))
    return w+[(1, (0, 1)), (1, (2, n)), (2, (0, 1, n+1)), (1, (n+1, n+2))]


def main():
    counts, chains = Counter(), Counter()

    def check(w, m):
        p = pack(w)
        assert blp.is_blp(p) and ready(w)
        z, label = step(w, m, chains)
        assert label == blp.case(p)
        counts[label] += 1
        if label == "zero":
            assert z is None
            return
        ref = (blp.M(p) if label == "M" else blp.E(p, m+1) if label == "limit"
               else blp.delete(p))
        assert pack(z) == ref and ready(z) and blp.is_blp(ref), (w, m, z, ref)
        return z

    rng = Random(732)
    for general in (False, True):
        for _ in range(10000):
            w = random_word(rng, rng.randint(3, 15), general)
            for _ in range(5):
                w = check(w, rng.randrange(2))
                if not w or len(w) > 100:
                    break
    for title, p, steps in [("p_BO", blp.P_BO, 100), ("two roots", blp.EX_COPY_2[0], 26)]:
        w = unpack(p)
        peak = 0
        for j in range(steps):
            w = check(w, 0)
            peak = max(peak, max(len(xs)+2 for _, xs in w))
        print(title, steps, "calls, final length", len(w), "peak width", peak)
    for k in range(1, 33):
        w = unpack(blp.ZERO)+[(2, (0, 1, 2))]+[(1, (2, 3))]*k
        for j in range(k+1):
            c = 3+j*k
            b = c-k if j else 2
            a = tuple(range(3, c, k))
            expected = [(m+3, (0, 1, 2)+a[:m]+(b,)+tuple(range(c, c+m))) for m in range(j)]
            expected += [(j+2, (0, 1, 2)+a+tuple(range(c, c+j)))]+[(1, (b, c))]*(k-j)
            assert w[c-1:] == expected
            if j < k:
                assert blp.case(pack(w)) == "M"
                w = check(w, 0)
        assert len(w[-1][1])+2 == 2*k+5
    print("width formula checked for k=1..32, last width", len(w[-1][1])+2)
    for n in (4, 5):
        w = witness(n)
        z = check(w, 0)
        print("attachment", len(w), "->", len(z), "insertions", len(z)-len(w)-1)
    print(sum(counts.values()), "calls", sorted(counts.items()))
    print("nonempty packets by number of insertions", sorted(chains.items()))


if __name__ == "__main__":
    main()
