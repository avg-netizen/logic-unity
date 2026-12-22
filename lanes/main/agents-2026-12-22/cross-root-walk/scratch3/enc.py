# Size of the tape codes that the derivation search of transComposite / transPlus must reach.
# Encodable (Mathlib): nat n -> n; (a,b) -> pair a b; [] -> 0; a::l -> succ (pair a l).
# The leaf alphabet `rawStart i` reads its tape as `tapeAt i.unpair.2 = decode ...`, and a recipe
# `.mixed P` has code `pair 0 (encode P)`; so the search index is at least encode P.
# Only the number of decimal digits is computed (log10), by exact integers up to a bit bound, then
# by the recurrence digits(pair a b) ~ 2*max(digits a, digits b).
import sys, math
from mw import *
sys.set_int_max_str_digits(0)
LIMIT_BITS = 40_000_000
def pair(a, b): return b*b + a if a < b else a*a + a + b
def enc_row(r): 
    n = 0
    for x in reversed(r[0]): n = pair(x, n) + 1
    return pair(n, r[1])
def enc_tape(P):
    n = 0; exact = True; logd = 0.0
    for r in reversed(P):
        a = enc_row(r)
        if exact:
            n = pair(a, n) + 1
            if n.bit_length() > LIMIT_BITS: exact = False; logd = n.bit_length() * math.log10(2)
        else:
            logd = 2 * logd            # pair(a, n) = n*n + a for a < n
    return (n.bit_length() * math.log10(2)) if exact else logd, exact
T = epsStep
root = family(T, 0)
first_tape = stem + img(T, factorRows, factorRows, factorRows)
mRows = img(T, factorRows, factorRows, factorRows)
missed = stem + closeAt(mRows, inscribe(atBlock(factorRows), factorRows, T)(slot(mRows)))
tapes = [('base (2 rows, rank 0)', base), ('stem (3 rows; a pure tape and a chain endpoint)', stem),
         ('stem ++ [nodeRow 0 4] (4 rows, pure, a chain endpoint)', stem + [nodeRow(0,4)]),
         ('stem ++ [nodeRow 3 4] (4 rows, pure, rank omega-like)', stem + [nodeRow(3,4)]),
         ('stem ++ factorRows (8 rows, the seed, pure)', stem + factorRows),
         ('family epsStep 0 (16 rows, a chain root)', root),
         ('chain endpoint after one call (22 rows)', rawStep(root, 0)),
         ('first.tape epsStep (24 rows, Mixed)', first_tape),
         ('missed epsStep (41 rows)', missed)]
for name, P in tapes:
    d, exact = enc_tape(P)
    print('%-58s rows %2d : encode has %s decimal digits%s' % (name, len(P), ('%d' % round(d)) if d < 1e15 else ('about 10^%.1f' % math.log10(d)), '' if exact else ' (by the doubling recurrence beyond %d bits)' % LIMIT_BITS))
