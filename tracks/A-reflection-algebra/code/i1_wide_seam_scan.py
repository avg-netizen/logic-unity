"""Bounded literal wide-seam census, never an ordinal rank inference.

Enumerate suffixes of length 2 or 3 above one or two base roots.
Retain a locally stable input with a defined wide M window crossing
the repetition cut; inspect exact positive E children 1, 2, 3 under
bounded literal M/deletion normalization. Run from any directory.
"""

import itertools as it
import json
from collections import Counter
import blp as B

def row(p,i):
 return ((0,1,2,i,i+1),2) if p==0 else ((0,1,2,p,i,i+1),3)

def mk(xs):
 return B.ZERO[0]+tuple(x[0] for x in xs),B.ZERO[1]+tuple(x[1] for x in xs)
def show(p):
 return list(zip(*p))
def stable(p):
 for t,l in zip(*p):
  if len(t)>3 and len(t)%2:
   low,hi=t[l-1],t[l]
   if hi>low and (hi>len(p[0]) or p[0][hi-1][-3]>low):
    return False
 return True
def rows(j):
 for n in (3,4,5,6):
  for r in it.combinations(range(j),n-2):
   t=r+(j,j+1)
   for l in ((1,) if n<=4 else (2,) if n==5 else (2,3)):
    yield t,l
def spec_root(p,u):
 j=len(p[0])+1
 t,l=row(u,j)
 return p[0]+(t,),p[1]+(l,)
def norm(q,max_num=30):
 ops=[]; olds=[]
 for j in range(max_num):
  k=B.case(q)
  if k not in ('M','del'):
   return [k,len(q[0]),len(ops),olds,show(q)[-3:]],q
  if len(q[0])>30000:
   return None,None
  if k=='M':
   t,l=q[0][-1],q[1][-1]
   olds.append((len(q[0]),t[-l-2],t[-l-1],len(t),l))
   qnext=B.M(q)
  else:
   qnext=B.delete(q)
  if not B.is_blp(qnext): return None,None
  ops.append(k);q=qnext
 return None,None

st=Counter(); candidates=[]
for ulen in (3,4):
 h=ulen+1
 fixed=tuple(row(0,j) for j in range(3,h))
 for blen in (2,3):
  for bb in it.product(*(list(rows(j)) for j in range(h,h+blen))):
   st['raw']+=1
   t,l=bb[-1]
   if t[:3]==(0,1,2) and len(t) in (5,6): continue
   if not t[-l-2]<h<=t[-l-1] or t[-l-2]==0: continue
   p=mk(fixed+bb)
   if not stable(p): continue
   if B.case(p)!='M':continue
   st['valid old wide M']+=1
   fan=spec_root(p,h)
   series=[]
   for m in (1,2,3):
    q=B.E(fan,m)
    if not (q and B.is_blp(q)):break
    hrow,stop=norm(q)
    if hrow is None:break
    series.append(hrow)
   if len(series)!=3:continue
   st['three E children stopped']+=1
   if not all(x[0]=='limit' for x in series): continue
   st['three genuine limits']+=1
   score=(max(z[2] for z in series),series[-1][1], blen)
   candidates.append((score,ulen,bb,series))
  print('through',ulen,blen,st,len(candidates),flush=True)
print('best by move count and row count; lengths and move counts only:')
for score, ulen, word, series in sorted(candidates,reverse=True)[:5]:
 print(json.dumps(dict(score=score,prefix_rows=ulen,word=word,
   stops=[dict(case=x[0],rows=x[1],moves=x[2],last=x[4]) for x in series])))
