"""Exact finite counts and rational tail bounds for the two row-314 arguments.
Python 3.10+, standard library. No probability model or floating-point tests.
"""
from collections import Counter
from fractions import Fraction as F
from math import comb, ceil

# 3^5 < 2^8.  For y=g^5, e=k+E+l and a=k+A, cheapness
# implies 1 <= y^(E+l) * g^(-3*k-8*A).
g = F(41, 50)
y = g**5
ratio = 1 / (3 * g**3 * (1-y))
assert 3**5 < 2**8 and 0 < ratio < 1
STOP = 720


def show(label, q):
    """Print an upward rounding even at a decimal carry."""
    s = ceil(q * 10**10)
    print(f"{label} <= {s//10**10}.{s%10**10:010d}")


def words(k, limit):
    """All binary paths ending at odd step k, at most limit even steps.
    A word with odd positions i_1<...<i_k yields R=sum 3^(k-h)*2^i_h.
    """
    assert k >= 1
    def rec(h, E, R):
        if h == k:
            yield E, R
        else:
            for d in range(E, limit+1):
                yield from rec(h+1, d, 3*R + 2**(d+h))
    yield from rec(0, 0, 0)


def suffixes(h, q, D):
    """Distribution mod 3^h of q*R / 2^(k+E) for the last h odd
    positions with exactly d evens in the h-1 internal gaps, 0 <= d <= D.
    An earlier odd contributes a multiple of 3^h. Reverse gaps, starting
    with d_0=0. Each step sums over all previous total costs <= d.
    """
    M = 3**h
    inv = [pow(2, -i, M) for i in range(h+D+1)]
    rows = [Counter({q*inv[1] % M: 1})] + [Counter() for _ in range(D)]
    for j in range(1,h):
        sums = Counter()
        for d in range(D+1):
            sums.update(rows[d])
            t = q*3**j*inv[j+1+d]
            rows[d] = Counter({(b+t)%M:n for b,n in sums.items()})
    for d, row in enumerate(rows):
        assert sum(row.values()) == comb(h-2+d,d)
    # Independent forward enumeration for the first few rows.
    for d in range(5):
        z = Counter()
        for E, R in words(h-1, d):
            if E == d:
                z[q*(3**(h-1)+2*R)*inv[h+d] % M] += 1
        assert z == rows[d]
    return rows


def weights(h, Aset, loss, stop=STOP, extra=0):
    """Weights for each effective cost p. 'loss' is the exponent lost
    when conditioning on a subball. extra permits slopes up to 2**extra.
    Both tables have common denominator.
    first[p] reserves h-1 internal gaps, full[p] reserves none.
    """
    den = 3**(stop+max(Aset)-loss)
    m = extra+(3**(stop+max(Aset))).bit_length()-1-stop
    first, full = [0]*(m+1), [0]*(m+1)
    for k in range(h,stop+1):
        for A in Aset:
            a = k+A
            D = extra+(3**a).bit_length()-1-k
            assert 2**(k+D)<2**extra*3**a<2**(k+D+1)
            c = den // 3**(a-loss)
            assert c*3**(a-loss) == den
            # sum over E by stars and bars, via the binomial recurrence
            z = f = 1
            for r in range(D+1):
                first[D-r] += c*z
                full[D-r] += c*f
                z = z*(k-h+2+r)//(r+1)
                f = f*(k+1+r)//(r+1)
            assert z==comb(k-h+1+D+1,D+1) and f==comb(k+D+1,D+1)
    return den, first, full


def count(h, q, Aset, loss, hist, cut, cap, series, stop=STOP, extra=0):
    """hist[l] counts terminal integers grouped by the required suffix residue.
    For l>=cut use at most ceil(cap(l)/3^h) terminals in one residue.
    series bounds sum_l (#terminals at l) * y^l without residue filters.
    """
    M = 3**h
    den, first, full = weights(h,Aset,loss,stop,extra)
    rows = suffixes(h,q,len(first)-1)
    exact=0
    for l,z in sorted(hist.items()):
        assert 0<=l<cut
        exact += sum(first[l+d]*sum(t*row.get(b,0) for b,t in z.items())
                     for d,row in enumerate(rows[:len(first)-l]))
    crude=sum(full[l]*ceil(F(cap(l),M)) for l in range(cut,len(full)))
    tail = y**(-extra) * series * sum(g**(-8*A)*F(3)**(loss-A) for A in Aset)
    tail *= ratio**(stop+1)/(1-ratio)
    show("  finite suffix count",F(exact,den))
    show("  large terminals",F(crude,den))
    show("  infinite tail",tail)
    return F(exact+crude,den)+tail
