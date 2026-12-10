"""Shared helpers (exact Fractions or floats) for the kind-(B) lane."""
from fractions import Fraction as Fr
import numpy as np
SY = ['0','1','2','f','t','L','R']
RULES = [('fR',['f','R'],['R']),('tR',['t','R'],['2','R']),
         ('f0',['f','0'],['0','f']),('f1',['f','1'],['0','t']),('f2',['f','2'],['1','f']),
         ('t0',['t','0'],['1','t']),('t1',['t','1'],['2','f']),('t2',['t','2'],['2','t']),
         ('l0',['L','0'],['L','t']),('l1',['L','1'],['L','f','f']),('l2',['L','2'],['L','f','t'])]
def ev(M, w):
    P = M[w[0]]
    for c in w[1:]: P = P @ M[c]
    return P
def gaps(M):
    return {nm: ev(M,l)-ev(M,r) for nm,l,r in RULES}
def isolate(M, i):
    N = {}
    for s in SY:
        A = M[s].copy(); A[i,:] = 0; A[:,i] = 0; N[s] = A
    return N
