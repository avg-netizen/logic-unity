from mem import *
def add(s,w): return s+' '+w
def build(ms,verbose=0):
    # ms: numbers of pairs F t,K per level; returns string ending with the last F of the last level
    s='B B R N3 K4'; t=5; tops=[]
    for lv,m in enumerate(ms):
        tops.append(t)
        for i in range(m): s+=' F%d'%t; s+=' K%d'%len(s.split())
        s+=' F%d'%t
        if lv<len(ms)-1:
            n=len(s.split()); s+=' S%d,%d'%(t,n); n+=1; s+=' K%d'%n; t=n+1
    return s,tops
for ms in ([1,0],[1,1],[2,0],[2,1],[2,2],[2,1,0],[3,2],[3,3],[3,2,1],[3,2,1,0],[3,1,0],[3,1,1],[3,0],[3,0,0],[2,0,0],[4,3,2,1,0],[4,2,2],[4,2,1,1],[4,2,1,0],[4,1,1]):
    s,tops=build(ms); print(ms,tops,len(s.split()),member(mk(s))[0], (kids(mk(s)) or [])[-6:])
