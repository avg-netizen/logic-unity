"""Opus A7 probe 2: descend from Y1 (= E(X5lim,1)+10M) along E(m) children (+M moves to the
next non-M case); at each node count (a) root rows (0,1,2,x,x+1)/2, (b) rows rooted at a
pointer pair (r0,r0+1,x,x+1)/1, (c) exact unshifted Q' heads
[(0,1,2,a,a+1)/2,(0,1,2,a,a+1,a+2)/3,(a..a+3)/1,(a..a+4)/2]. Run from ROOT."""
import sys
sys.path.insert(0, 'lanes/opus/A-bo'); sys.argv = sys.argv[:1]
import recursive_limit as R, blp
exec(open('lanes/opus/A-relblock/probe.py').read().split("print('X5lim")[0].split('import recursive_limit as R, blp')[1])
Y1, k = R.run(blp.E(X5lim, 1), 2000)
def stats(p):
    rows = list(zip(*p)); n = len(rows)
    roots = [i+1 for i,(r,l) in enumerate(rows) if r[:3]==(0,1,2) and len(r)==5 and l==2]
    pairs = [i+1 for i,(r,l) in enumerate(rows) if len(r)==4 and l==1 and r[1]==r[0]+1 and r[2]>r[1]+1]
    q = []
    for i in range(n-3):
        a = i+1
        if rows[i]==((0,1,2,a,a+1),2) and rows[i+1]==((0,1,2,a,a+1,a+2),3) and rows[i+2]==((a,a+1,a+2,a+3),1) and rows[i+3]==((a,a+1,a+2,a+3,a+4),2):
            q.append(a)
    return n, roots, pairs, q
def walk(p, path, depth):
    n, roots, pairs, q = stats(p)
    print('path', path, 'case', blp.case(p), 'rows', n, '| root rows', roots, '| pair-rooted', len(pairs), '| exact Qprime heads at', q)
    if depth == 0: return
    for m in (1, 2, 3):
        e = blp.E(p, m)
        if e is None: continue
        e, k = R.run(e, 3000)
        if e is None or blp.case(e) != 'limit':
            print('  path', path+[m], 'stops:', None if e is None else blp.case(e)); continue
        walk(e, path+[m], depth-1)
walk(Y1, [], 2)
