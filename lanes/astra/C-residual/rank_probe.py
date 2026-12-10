"""Test affine-line separability of rows whose last letter is a fixed digit.

Comparisons here are integer ancestry filters. Only checked word paths certify signs.
"""
from collections import defaultdict, deque
from itertools import combinations
import sys
from prefix_geometry import positions, finite_tree


def probe(prefixes, limit):
    _, lo, hi = finite_tree(positions(max(prefixes),limit))
    A = [[positions(p,s) for p in prefixes] for s in range(1,limit+1)]
    graph = defaultdict(list)
    triples = {}
    for a,b in combinations(range(1,limit+1),2):
        pos, neg = [], []
        for p,x,y in zip(prefixes,A[a-1],A[b-1]):
            if lo[y] <= lo[x] <= hi[y]:
                pos.append(p)
            elif lo[x] <= lo[y] <= hi[x]:
                neg.append(p)
        for p in pos:
            for q in neg:
                pair=('rows',min(p,q),max(p,q))
                suffix=('cols',a,b)
                sign=1 if p<q else -1
                graph[pair].append((suffix,sign))
                graph[suffix].append((pair,sign))
        for u,v in [(pos,neg),(neg,pos)]:
            for p in u:
                for q,r in combinations(v,2):
                    key=tuple(sorted((p,q,r)))
                    triples.setdefault(key,{})[p]=(a,b,p in pos)
                    if len(triples[key])==3:
                        print("three isolated points",key,triples[key])
                        return key,triples[key]
    colors={}
    prev={}
    for root in graph:
        if root in colors: continue
        walk=deque([root]);colors[root]=1;prev[root]=None
        while walk:
            v=walk.popleft()
            for w,s in graph[v]:
                if w not in colors:
                    colors[w]=colors[v]*s;prev[w]=v;walk.append(w)
                elif colors[w]!=colors[v]*s:
                    def trail(v):
                        res=[]
                        while v is not None:
                            res.append(v);v=prev[v]
                        return res
                    x,y=trail(v),trail(w)
                    while len(x)>1 and len(y)>1 and x[-2]==y[-2]:
                        x.pop();y.pop()
                    print("sign cycle",x+y[-2::-1])
                    return (v,w)
    print("sign constraints",sum(map(len,graph.values()))//2,"vertices",len(graph),"no certificate")
    return None


if __name__=='__main__':
    mult,add,n,limit=map(int,sys.argv[1:])
    probe([mult*p+add for p in range(1,n+1)],limit)
