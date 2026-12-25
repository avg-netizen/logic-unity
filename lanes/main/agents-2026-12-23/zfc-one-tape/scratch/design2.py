"""design2.py: second design.  The band bottom of s is x itself, the point before the region that M copies, so every nest adds one point to the chain between U and the band bottom, and the completion of s grows by one.
 rows 3,4,5,6 = x: chain;  y = 7 above x;  q = 8 = (0,1,2,3,8,9)/3;  s = 9 = (3,4,5,6,8,9,10)/3;  g = 10 = (6,7,10,11)/1;  limit row (0,1,2,10,11,12)/3."""
from design import *
def growth(X, ms=(1, 2, 3), lim=700, say=True):
    res = []
    for m in ms:
        Y = Q.E(X, m); K = 0; i = 0
        while Q.case(Y) == 'M' and len(Y[0]) < lim and i < 2 ** m + 2:
            Y = Q.M(Y); i += 1
            while carries(Y, seed(K + 1), None, 6000): K += 1
        res.append((K, len(Y[0]), max(map(len, Y[0]))))
    return res
def tape(rows):
    t = [((0, 1, 2), 1), ((0, 1, 2, 3), 1)] + rows; X = tuple(x for x, _ in t), tuple(l for _, l in t); return X, ok(t)
if __name__ == '__main__':
    for r3 in (((2, 3, 4), 1), ((0, 3, 4), 1), ((0, 1, 2, 3, 4), 2)):
        X, v = tape([r3, ((3, 4, 5), 1), ((4, 5, 6), 1), ((5, 6, 7), 1), ((6, 7, 8), 1), ((0, 1, 2, 3, 8, 9), 3), ((3, 4, 5, 6, 8, 9, 10), 3), ((6, 7, 10, 11), 1), ((0, 1, 2, 10, 11, 12), 3)])
        print(Q.show(X), 'valid', v, Q.case(X) if v else '')
        if v: print(growth(X), flush=True)
    Y = Q.E(X, 1)
    for i in range(3): print(i, Q.case(Y), Q.show(Y)[50:]); Y = Q.M(Y)
