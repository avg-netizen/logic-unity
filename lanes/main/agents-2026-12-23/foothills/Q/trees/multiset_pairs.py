# multisets of pairs (i,j): one (i,j) is replaced by one or more copies of (i,j-1), or by one (i-1,j') with any j'; (0,0) is cut. Rank: sum of w^(w*i+j).
# Tree: spine i = 0, 1, ... down to the left; in the right part of place i a spine j; in the right part of its place j the number of (i,j) as a chain.
# A state gives for each of the three readings (chain, inner spine, outer spine) what is known.
NIL='nil'
E3=('=','=','=')
def valid(a,l,r):
    l=('y',)*3 if l==NIL else l; r=('y','y','y') if r==NIL else ('n',)+r[:2]          # chain needs an empty right part; inner needs a chain; outer an inner spine
    q=tuple('y' if x==y=='y' else 'n' for x,y in zip(l,('y' if r[0]=='y' else 'n',)+r[1:])); return q if 'y' in q else None
def ok(q): return q==NIL or q[2]=='y'
J={('=','='):'=',('=','-'):'X0',('X0','='):'X',('X0','1'):'D',('X0','+'):'D',('X','='):'X',('D','='):'D',('=','1'):'P',('P','='):'P'}
O={('=','='):'=',('=','D'):'done',('=','X'):'need',('=','X0'):'need0',('need','P'):'done',('need0','P'):'done',('done','='):'done'}
def step(a,b,l,r):
    L=E3 if l==NIL else l; R=E3 if r==NIL else r; n=j=o=None
    if r==NIL: n=L[0] if (a,b)==(1,1) else ('-' if l==NIL else None) if (a,b)==(1,0) else '1' if l==NIL else '+' if L[0] in('1','+') else None
    if b==1: j=J.get((L[1],R[0]))
    if (a,b)==(1,1): o=O.get((L[2],R[1]))
    return (n,j,o) if n or j or o else None
def good(q): return q!=NIL and q[2] in('done','need0')
# candidate: the deepest difference decides, in all three readings
def order(a,b,l,r):
    L=E3 if l==NIL else l; R=E3 if r==NIL else r; f=lambda x,y:x if x!='=' else y
    n=L[0] if (a,b)==(1,1) else '>' if a else '<'
    return n if r==NIL else '=',f(L[1],R[0]),f(L[2],R[1])
def right(q): return q==NIL or q[2] in('=','<')
