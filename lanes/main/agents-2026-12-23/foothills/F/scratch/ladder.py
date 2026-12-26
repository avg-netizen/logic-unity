# Tests for NOTE sections 3 and 4. A level structure: points (a, c, y), a = level, c = component, y in the component.
# Kind Z: sigma = identity. Kind M_k: y -> y+k. Kind W: y=(l,r) -> (l+1,r), order lexicographic (width omega, truncated).
# f(a,y)=(a+1,y), g(a,y)=(a+1,sigma y); law 2: on odd levels f and g are exchanged.
import itertools
def sig(kind,y,b):
    if kind=='Z': return y
    if kind=='W': return (y[0]+b,y[1])
    return y+int(kind[1:])*b
def comp(kind,size):
    if kind=='W': return [(l,r) for l in range(size) for r in range(size)]
    return list(range(size))
def words(x,z,comps,law,lmax):
    """the set of words (as strings, first letter applied first) of length <= lmax that send x to z"""
    (a,c,y),(a2,c2,y2)=x,z
    if c!=c2 or not 0<a2-a<=lmax: return frozenset()
    out=[]
    for w in itertools.product('fg',repeat=a2-a):
        b=0
        for i,l in enumerate(w):
            up = l=='g' if (law==1 or (a+i)%2==0) else l=='f'
            b+=up
        if sig(comps[c],y,b)==y2: out.append(''.join(w))
    return frozenset(out)
def pats(comps,levels,size,n,law=1,lmax=2):
    P=[(a,c,y) for a in range(levels) for c,k in enumerate(comps) for y in comp(k,size)]
    E={(x,z):words(x,z,comps,law,lmax) for x in P for z in P if x<z}
    out=set()
    for s in itertools.combinations(P,n):
        out.add(tuple(E[p] for p in itertools.combinations(s,2)))
    return out
if __name__=='__main__':
    print('B_1 against B_2 and B_2 against B_3 (sigma = +k): number of pictures, equal?')
    for k,n,L,S in [(1,2,3,9),(1,3,3,9),(1,4,2,7),(2,3,3,10),(2,4,2,10),(2,5,2,8)]:
        A,B=pats(['M%d'%k],L,S,n),pats(['M%d'%(k+1)],L,S,n)
        print(' k',k,'points',n,len(A),len(B),'only first',len(A-B),'only second',len(B-A))
