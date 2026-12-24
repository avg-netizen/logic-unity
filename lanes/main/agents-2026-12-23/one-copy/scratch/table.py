# table.py: rank of a tape from ranks.txt and the rules 1, 2, 3, 5
from universe import *
RT={}
for l in open('ranks.txt'):
    a,b=l.rstrip('\n').split('\t')
    if b.startswith('?') and 'name of the rank' in b: b='name '+b.split('rank: ')[1]
    RT[a]=None if b.startswith('?') else b
def plus(b,c):
    if c==0: return b
    if b.isdigit(): return str(int(b)+c)
    return b+' + %d'%c
def rk(P):
    r=norm(P,1500,120)
    if r is None: return None
    if r[0]=='0': return str(r[1])
    b=RT.get(r[0])
    return None if b is None else plus(b,r[1])
def key(P,k):
    "the last k rows, addresses of these rows relative (negative), others as they are"
    s=len(P)-k+1
    return tuple((tuple(x if x<s else -(x-s)-1 for x in r),l) for r,l in P[-k:])
