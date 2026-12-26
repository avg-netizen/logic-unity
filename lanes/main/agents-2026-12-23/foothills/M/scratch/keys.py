# The systems found by tables.py, given by keys: compares the tables with the readings used in NOTE.md, section 9.
import itertools
P22=[((0,1),(0,1)),((0,1),(0,2)),((0,1),(1,2)),((0,1),(2,3)),((0,2),(0,1)),((0,2),(1,2)),((0,2),(1,3)),((0,3),(1,2)),((1,2),(0,1)),((1,2),(0,2)),((1,2),(0,3)),((1,3),(0,2)),((2,3),(0,1))]
P21=[((0,1),(0,)),((0,1),(1,)),((0,1),(2,)),((0,2),(1,)),((1,2),(0,))]
K22={ # name: key of constructor 0, key of constructor 1
 "FF stacked":(lambda x,y:(0,x,y),lambda x,y:(1,x,y)),
 "FF x,constructor,y":(lambda x,y:(x,0,y),lambda x,y:(x,1,y)),
 "FF x,y,constructor":(lambda x,y:(x,y,0),lambda x,y:(x,y,1)),
 "F below L":(lambda x,y:(0,x,y),lambda x,y:(1,y,x)),
 "L below F":(lambda x,y:(0,y,x),lambda x,y:(1,x,y)),
 "F and L, x against y', L above at x = y'":(lambda x,y:(2*x,y),lambda x,y:(2*y+1,x)),
 "F and L, x against y', F above at x = y'":(lambda x,y:(2*x+1,y),lambda x,y:(2*y,x)),
 "LL stacked":(lambda x,y:(0,y,x),lambda x,y:(1,y,x)),
 "LL y,constructor,x":(lambda x,y:(y,0,x),lambda x,y:(y,1,x)),
 "LL y,x,constructor":(lambda x,y:(y,x,0),lambda x,y:(y,x,1))}
K21={"F below f":(lambda x,y:(0,x,y),lambda z:(1,z)),"F above f":(lambda x,y:(1,x,y),lambda z:(0,z)),
 "F, x against z, f above at x = z":(lambda x,y:(2*x,y),lambda z:(2*z+1,)),"F, x against z, F above at x = z":(lambda x,y:(2*x+1,y),lambda z:(2*z,)),
 "L below f":(lambda x,y:(0,y,x),lambda z:(1,z)),"L above f":(lambda x,y:(1,y,x),lambda z:(0,z)),
 "L, y against z, f above at y = z":(lambda x,y:(2*y,x),lambda z:(2*z+1,)),"L, y against z, L above at y = z":(lambda x,y:(2*y+1,x),lambda z:(2*z,))}
def row(K,P): return {n:"".join("<" if a(*p)<b(*q) else ">" for p,q in P) for n,(a,b) in K.items()}
print(*row(K22,P22).items(),sep="\n"); print(*row(K21,P21).items(),sep="\n")
import subprocess,sys
for K,P,ar in ((K22,P22,"2 2"),(K21,P21,"2 1")):
    out=subprocess.run([sys.executable,"tables.py"]+ar.split(),capture_output=True,text=True).stdout.splitlines()[1:]
    tabs=[(l.split("] ")[0],l.split("] ")[1]) for l in out if l.startswith("[")]
    def shape(n):
        if ar=="2 1": return "['xy', 'x'" if n[0]=="F" else "['yx', 'x'"
        k=n.split()[0]
        return {"FF":"['xy', 'xy'","LL":"['yx', 'yx'","L":"['yx', 'xy'","F":"['xy', 'yx'"}[k]
    hit=set()
    for n,r in row(K,P).items():
        assert (shape(n),r) in tabs,(n,r); hit.add((shape(n),r))
        if ar=="2 2":
            sw={"<":">",">":"<"}; r2="".join(sw[r[P.index((q,p))]] for p,q in P)
            s2=shape(n).replace("['","").replace("'","").split(", "); s2="['%s', '%s'"%(s2[1],s2[0])
            assert (s2,r2) in tabs,(n,r2); hit.add((s2,r2))
    print(ar,"tables",len(tabs),"covered by keys",len(hit))
