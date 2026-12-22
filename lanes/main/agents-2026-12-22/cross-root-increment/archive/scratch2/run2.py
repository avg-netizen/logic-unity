# Follow the all-zero walk from the first chain root and record when it first NAMES a tape of
# interest (a tape Q of case "successor" whose rows minus the last are the target).
# Bound: STEPS calls, tapes of at most ROWS rows.  Control: step 1 is stem ++ pb epsStep 1.
import sys
from tapes import *
sys.setrecursionlimit(100000)
STEPS, ROWS = 20000, 3000
def pair(a, b): return b*b + a if a < b else a*a + a + b
def digits_of_zero_walk(L):
    n = 0
    for _ in range(L):
        n = pair(0, n) + 1
        if n.bit_length() > 4_000_000: return None
    return len(str(n))
T = epsStep
root = family(T, 0)
pb0 = bRows(T, 0)
pb1 = pb0 + movePosition(T)(slot(pb0))
targets = {'stem++pb epsStep 0': stem + pb0, 'stem++factorRows': stem + factorRows}
P = root
hit = {}
maxlen = 0
for step in range(1, STEPS + 1):
    P = rawStep(P, 0)
    if P is None: print('walk ended at step', step); break
    if step == 1: print('control: step 1 is stem ++ pb 1:', P == stem + pb1)
    maxlen = max(maxlen, len(P))
    if len(P) > ROWS: print('tape exceeds', ROWS, 'rows at step', step); break
    if case(P) == 'successor':
        for name, tg in targets.items():
            if name not in hit and P[:-1] == tg:
                hit[name] = step
    if len(hit) == len(targets): break
    if len(P) <= len(stem + factorRows): print('walk fell below the seed tape at step', step); break
print('steps run', step, 'longest tape', maxlen, 'rows')
for name in targets:
    if name in hit:
        L = hit[name]; d = digits_of_zero_walk(L)
        print(name, ': named by the all-zero walk of length', L,
              '; its path code has', ('%d decimal digits' % d) if d else 'more than 10^6 decimal digits')
    else:
        print(name, ': not named by the all-zero walk within the bounds')
