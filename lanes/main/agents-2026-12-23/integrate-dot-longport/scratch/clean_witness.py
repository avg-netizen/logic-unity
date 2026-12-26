"""clean_witness.py: are the tapes rankWitness K (rows printed by Witness.lean into witness.txt) right-clean?"""
import sys, re, os
D = os.path.dirname(os.path.abspath(__file__)) + '/'
sys.argv = ['x', '1', '1']; sys.path.insert(0, D)
import clean
for K, t in enumerate(eval(re.sub(r'\s+', ' ', open(D + 'witness.txt').read())), 1):
    X = tuple(tuple(r) for r, _ in t), tuple(l for _, l in t); d = clean.dirty(X)
    print('rankWitness', K, 'rows', len(t), 'right-clean' if not d else 'NOT right-clean, e.g. %s' % (d[0],))
