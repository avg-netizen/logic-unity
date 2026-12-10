"""Isolate three suffixes by opposite orientations after flipping one prefix bit."""
from itertools import combinations
import sys

from prefix_geometry import bits, derive, finite_tree, positions, NAMES


def probe(n,limit):
    _,lo,hi=finite_tree(positions(2*n+1,limit))
    groups=[]
    splits={}
    for p in range(1,n+1):
        pos,neg=[],[]
        for s in range(1,limit+1):
            x,y=positions(2*p,s),positions(2*p+1,s)
            if lo[y]<=lo[x]<=hi[y]: pos.append(s)
            elif lo[x]<=lo[y]<=hi[x]: neg.append(s)
        groups.append((pos,neg))
        for u,v in [(pos,neg),(neg,pos)]:
            for s in u:
                for a,b in combinations(v,2):
                    key=tuple(sorted((s,a,b)))
                    evidence=splits.setdefault(key,{})
                    evidence[s]=(p,s in pos)
                    if len(evidence)==3:
                        print("isolated suffixes",key,evidence)
                        return key,evidence
    print("maximum side counts",max((min(map(len,g)),max(map(len,g)),p) for p,g in enumerate(groups,1)))


if __name__=="__main__":
    probe(*map(int,sys.argv[1:]))


def cycle(n,limit):
    from collections import defaultdict, deque
    _,lo,hi=finite_tree(positions(2*n+1,limit))
    graph=defaultdict(list)
    directions={}
    for p in range(1,n+1):
        pos,neg=[],[]
        for s in range(1,limit+1):
            x,y=positions(2*p,s),positions(2*p+1,s)
            if lo[y]<=lo[x]<=hi[y]: pos.append(s)
            elif lo[x]<=lo[y]<=hi[x]: neg.append(s)
        directions[p]=pos,neg
        for a in pos:
            for b in neg:
                pair=tuple(sorted([a,b]))
                v=('row',p)
                w=('pair',*pair)
                sign=1 if a<b else -1
                graph[v].append((w,sign));graph[w].append((v,sign))
    colors={};prev={}
    for root in graph:
        if root in colors: continue
        visit=deque([root]); colors[root]=1;prev[root]=None
        while visit:
            v=visit.popleft()
            for w,s in graph[v]:
                if w not in colors:
                    colors[w]=colors[v]*s;prev[w]=v;visit.append(w)
                elif colors[w]!=colors[v]*s:
                    def trail(z):
                        path=[]
                        while z is not None:
                            path.append(z);z=prev[z]
                        return path
                    x,y=trail(v),trail(w)
                    while len(x)>1 and len(y)>1 and x[-2]==y[-2]:
                        x.pop();y.pop()
                    print("flip cycle",x+y[-2::-1])
                    return
    print("no sign cycle",len(graph))
