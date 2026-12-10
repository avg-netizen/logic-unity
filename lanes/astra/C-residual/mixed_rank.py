"""Generate directed word paths ending in a prescribed mixed prefix with a binary tail."""
from prefix_geometry import bits, NAMES, positions
from rewriting import RULES, T, value


def mixed_path(src, dst):
    if src==dst: return []
    m,n=value(dst),value(src)
    orbit=[n]
    while orbit[-1]!=m:
        if orbit[-1]==1 or len(orbit)>5000:
            raise ValueError((src,dst,"not on orbit"))
        orbit.append(T(orbit[-1]))
    path=[]
    w=src
    def apply(index,j):
        nonlocal w
        lhs,rhs=RULES[index]
        assert w[j:j+len(lhs)]==lhs
        path.append((NAMES[index],j))
        w=w[:j]+rhs+w[j+len(lhs):]
    def normalize():
        for _ in range(10000):
            for i in range(2,11):
                j=w.find(RULES[i][0])
                if j!=-1:
                    apply(i,j);break
            else: return
        raise ValueError("normalization bound")
    odd=[i for i in range(len(orbit)-1) if orbit[i]%2]
    if not odd:
        while w!=dst and w.endswith("f>"):
            apply(0,len(w)-2)
        if w!=dst: raise ValueError((src,dst,"only halvings",w))
        return path
    last=odd[-1]
    for i in range(last+1):
        normalize()
        assert w=="<"+bits(orbit[i])+">"
        apply(orbit[i]%2,len(w)-2)
    # The last odd step injects one ternary 2. Move it left to the target
    # digit position, then finish the terminal halvings.
    at=next(i for i,c in enumerate(dst) if c in "012")
    while True:
        j=next(i for i,c in enumerate(w) if c in "012")
        if j<=at: break
        i=next(i for i in range(2,8) if w[j-1:j+1]==RULES[i][0])
        apply(i,j-1)
    while w!=dst and w.endswith("f>"): apply(0,len(w)-2)
    if w!=dst: raise ValueError((src,dst,"end",w))
    return path


def rows(triple,tests,mult,add):
    result=[]
    for isolated,(a,b,plus) in tests.items():
        for p in triple:
            q=(p-add)//mult
            P=bits(q)+str(add)
            x,y=("<"+P+bits(s)+">" for s in (a,b))
            if (p==isolated)!=plus: x,y=y,x
            path=mixed_path(x,y)
            missing=set(NAMES)-{r for r,_ in path}
            print(isolated,p,value(x),value(y),len(path),','.join(sorted(missing)) or 'all')
            result.append((isolated,p,x,y,path))
    return result


if __name__=="__main__":
    rows((5,8,20),{20:(7,60,True),5:(9,94,True),8:(15,183,True)},3,2)
