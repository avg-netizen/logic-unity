"""Ordered Hydra in which each cut inside a tree must make m >= 2 copies (a leaf at the root still falls away), against the rule m >= 1.
For x with at most NX points and y with at most NY: is each y that the rule m >= 1 reaches also reached with m = 2 or more?
States with more than CAP points are not followed, so 'missing' may only mean that CAP is too small.  Usage: hydra_two.py NX NY CAP"""
import sys
from hydra_reach_lib import forests,size,steps
def reach(x,cap,ok,goal):
    seen={x}; todo=[x]; left=set(goal)
    while todo and (left or not goal):
        todo.sort(key=size,reverse=True); F=todo.pop()
        for root,m,G in steps(F,cap-size(F)):
            if ok(root,m) and size(G)<=cap and G not in seen: seen.add(G); left.discard(G); todo.append(G)
    return seen
nx,ny,cap=map(int,sys.argv[1:4]); tot=0; miss=[]
for n in range(1,nx+1):
    for x in forests(n):
        ys={y for y in reach(x,n*ny+2,lambda r,m:True,()) if size(y)<=ny and y!=x}; tot+=len(ys)
        r=reach(x,cap,lambda r,m:r or m>=2,ys)
        miss+=[(x,y) for y in ys if y not in r]
print('pairs',tot,'missing',len(miss),miss[:4])
