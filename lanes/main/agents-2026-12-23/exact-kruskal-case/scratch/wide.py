# A sum of three terms covered by a sum of two: the first two terms go into one atom.
import sys
sys.argv = ['comm.py', '1']
from comm import *
so = lambda ts: sorted(map(G, ts), key=__import__('functools').cmp_to_key(lambda a, b: -cmpE(ev(a, 0), ev(b, 0))))
su = lambda ts: mk(S, S, [(a, O) for a in so(ts)])
a, b = ('g', ('g', 'c')), ('g', 'c')
U = su([a, b, 'c']); V = su([('g', ('h', a, b)), 'c'])
print('three into two: canonical', canon(U) == U, canon(V) == V, 'covered', emb(sh(U), sh(V)))
