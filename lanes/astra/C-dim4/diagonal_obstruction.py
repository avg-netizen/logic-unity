"""Exact diagonal weak model in the surviving rank-three family."""
from math import prod
from mixed_flow import RULES

digits = {
    'f': (1, 1, 1, 0, 1),
    't': (1, 1, 2, 0, 1),
    '0': (1, 1, 0, 1, 1),
    '1': (1, 1, 0, 1, 1),
    '2': (1, 1, 0, 1, 1),
    '<': (1, 0, 0, 0, 1),
    '>': (1, 0, 0, 0, 1),
}

def diagonal(word):
    return tuple(prod(digits[s][i] for s in word) for i in range(5))

def rank(word):
    return sum(v != 0 for v in diagonal(word)[:4])

assert all(v[0] == v[4] == 1 and min(v) >= 0 for v in digits.values())
assert len(RULES) == 11
assert all(diagonal(a) == diagonal(b) for a, b in RULES)
assert [rank(w) for w in ('f', 't', '0', '1', '2')] == [3]*5
assert [rank(w) for w in ('ff', 'f2', 't0')] == [3, 2, 2]
difference = tuple(t-f for f, t in zip(digits['f'][:4], digits['t'][:4]))
assert tuple(v**4 for v in difference) == (0, 0, 1, 0)
print('Verified all 11 rule equalities. Ranks F,T,A,B,C = 3,3,3,3,3.')
print('Ranks FF,FC,TA = 3,2,2. Diagonal of (T-F)^4 = (0,0,1,0).')

# Preserve the digit blocks and make every intermediate state have an incoming
# and an outgoing off-diagonal entry. L reads column 0 and R writes row 0.
def diag(v):
    return tuple(tuple(x if i == j else 0 for j in range(5)) for i, x in enumerate(v))

def matmul(a, b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(5))
                       for j in range(5)) for i in range(5))

identity = diag([1]*5)
matrices = {s: diag(v) for s, v in digits.items()}
matrices['<'] = tuple(tuple(int((i < 4 and j == 0) or (i == 4 and j == 4))
                            for j in range(5)) for i in range(5))
matrices['>'] = tuple(tuple(int(i == 0 or (i == 4 and j == 4))
                            for j in range(5)) for i in range(5))

def evaluate(word):
    result = identity
    for s in word:
        result = matmul(result, matrices[s])
    return result

assert all(m[0][0] == 1 and m[-1] == identity[-1] for m in matrices.values())
assert all(evaluate(a) == evaluate(b) for a, b in RULES)
for i in range(1, 4):
    assert matrices['>'][0][i] == matrices['<'][i][0] == 1
assert evaluate('<tft>')[0][4] == 1
print('Second marker choice gives all 11 equalities and incoming/outgoing edges')
print('for every intermediate state. Digits and all digit products are unchanged.')
