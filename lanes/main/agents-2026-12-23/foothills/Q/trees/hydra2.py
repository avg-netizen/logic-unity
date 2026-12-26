# hydra of height <= 2, any width, any number of new copies: the root has c_k children with k leaves.
# Tree: spine k = 0, 1, 2, ... down to the left; at place k the number c_k as a chain (left) in the right part.
# Cutting a leaf of a child with k leaves: c_k - 1 and c_(k-1) + (1 or more). A child without leaves is simply cut.
NIL='nil'
def valid(a,l,r):
    if r==NIL: return 'chain' if l in(NIL,'chain') else 'spine' if l=='spine' else None      # a chain is also a spine of zeros
    return 'spine' if l in(NIL,'chain','spine') and r=='chain' else None
def ok(q): return True
# relation of two numbers / two spines: read together
def step(a,b,l,r):
    N={NIL:'=','=':'=','-':'-','+':'+'}
    # chains: letters (1,1) above, then one (1,0) for minus one, or some (0,1) for plus
    num=lambda q:q[0] if q!=NIL else '='
    spi=lambda q:q[1] if q!=NIL else 'same'
    n=None
    if r==NIL:
        x=num(l)
        if (a,b)==(1,1): n=x
        elif (a,b)==(1,0): n='-' if l==NIL else None
        else: n='+' if l==NIL or x=='+' else None
    s=None
    if (a,b)==(1,1):
        x=num(r); y=spi(l)
        s={('same','='):'same',('same','-'):'need',('need','+'):'done',('done','='):'done'}.get((y,x))
    return (n,s) if n or s else None
def good(q): return q!=NIL and q[1] in('need','done')
