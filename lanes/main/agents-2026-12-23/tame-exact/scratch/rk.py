# budgeted ranks (below w^8, limits by the pattern of four children: heuristic; finite ranks without limit calls are exact)
from un import *
import un
class Bud(Exception):pass
memo2={}
hard=set()
def rkb(p,bud,maxlen):
    """bud: list with remaining steps"""
    ch=[];q=p
    try:
        while q not in memo2:
            if q in hard: raise Bud
            c=case(q)
            if c=='zero': memo2[q]=(0,)*D;break
            bud[0]-=1
            if bud[0]<0 or len(q)>maxlen: raise Bud
            ch.append((q,c))
            if c=='limit':
                v=[rkb(step(q,j),bud,maxlen) for j in range(4)]
                try: s=sup(v)
                except Hard: raise Bud
                if s is None: raise Bud
                memo2[q]=s;ch.pop();break
            q=step(q,0)
    except Bud:
        hard.add(p); raise
    r=memo2[q]
    for q,c in reversed(ch):
        if c=='successor': r=add1(r)
        memo2[q]=r
    return r
def rk(p,b=1500,maxlen=90):
    try: return rkb(p,[b],maxlen)
    except (Bud,RecursionError): return None
def clear():
    if len(memo2)>200000 or len(hard)>200000: memo2.clear();hard.clear();step.cache_clear()
