"""want.py heads.tsv > names for uses.lean: constructors of unproved predicates, and all constants that take one as a hypothesis"""
import sys, pathlib
g = {'__file__': str(pathlib.Path(__file__).resolve().parent/'hyp.py')}
exec(open(g['__file__']).read().split("# second step")[0], g)
C, un = g['C'], g['pred']-g['met']
print('\n'.join(sorted({n+'.mk' for n in un}|{n for n,(k,m,h,c) in C.items() if any(x in un for x in h)})))
