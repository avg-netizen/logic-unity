"""Test which observed suffix cuts can be separated in one normalized affine line."""
from pathlib import Path
from itertools import combinations
import argparse,json
from pysat.solvers import Cadical195
from mixed_flow import bits,shape_digits,path_between,NAMES

def probe(n,rem,cap,exact,maps,square):
    radix=4 if square else 6
    rows=[radix*(i+1)+rem for i in range(n)]
    end=shape_digits([2,2],rem) if square else ('f' if rem<3 else 't')+str(rem%3)
    ps=[bits(i+1)+end for i in range(n)]
    root=Path(__file__).resolve().parent
    toks=[list(map(int,x.split())) for x in (root/(('square' if square else 'pair')+f'-cuts-{rem}{cap}.tsv')).read_text().splitlines()]
    forms=[]
    for p,q,a,b,u,c,d,v in toks:
        x=shape_digits([3]*b+[2]*a,u);y=shape_digits([3]*d+[2]*c,v)
        psign=[];nsign=[]
        for i,pre in enumerate(ps):
            bit=1<<i
            if not (p|q)&bit:continue
            path=path_between('<'+pre+(x if p&bit else y)+'>','<'+pre+(y if p&bit else x)+'>') if exact else []
            if path is None:continue
            strict=not exact or {r for r,_ in path}==set(NAMES)
            (psign if p&bit else nsign).append((i,strict))
        cuts=[(i,j) for i,si in psign for j,sj in nsign if si or sj]
        if len(cuts)>1:forms.append((x,y,cuts))
    sq=Cadical195();V={}
    def var(x):
        if x not in V:V[x]=len(V)+1
        return V[x]
    # The total order may break ties: a proved strict comparison always separates
    # endpoints in the induced order. Projective propagation optionally retains ties.
    def bef(i,j):return var(('order',min(i,j),max(i,j)))*(1 if i<j else -1)
    for i,j,k in combinations(range(n),3):
        sq.add_clause([-bef(i,j),-bef(j,k),bef(i,k)])
        sq.add_clause([bef(i,j),bef(j,k),-bef(i,k)])
    for h,(_,_,pairs) in enumerate(forms):
        ori=var(('sense',h));gate=var(('gate',h))
        for i,j in pairs:
            sq.add_clause([-gate,-ori,bef(i,j)]);sq.add_clause([-gate,ori,-bef(i,j)])
    if maps:
        # Rows forced distinct by at least one cut. Only their images can give
        # strict order constraints; coincident images must be allowed.
        known={tuple(sorted(e)) for _,_,pairs in forms for e in pairs}
        for a in range(4):
            for b in range(3):
                slope=2**a*3**b
                for val in range(slope):
                    idx=[(i,rows[i]*slope+val-1) for i in range(n) if rows[i]*slope+val<=n]
                    if len(idx)<2:continue
                    ori=var(('map',slope,val))
                    for (i,y),(j,z) in combinations(idx,2):
                        if (y,z) not in known:continue
                        for sign in [-1,1]:
                            sq.add_clause([-ori,-sign*bef(i,j),sign*bef(y,z)])
                            sq.add_clause([ori,sign*bef(i,j),sign*bef(y,z)])
    gates=[var(('gate',i)) for i in range(len(forms))]
    ans=sq.solve(assumptions=gates)
    if not ans and not maps:
        core=sq.get_core()
        for v in list(core):
            trimmed=[x for x in core if x!=v]
            if not sq.solve(assumptions=trimmed):core=trimmed
        keep=[i for i,x in enumerate(gates) if x in core]
        chosen=[forms[i] for i in keep]
        # Eliminate individual ordering observations with a fresh solver.
        def sat(cs):
            f=Cadical195()
            for i,j,k in combinations(range(n),3):
                f.add_clause([-bef(i,j),-bef(j,k),bef(i,k)]);f.add_clause([bef(i,j),bef(j,k),-bef(i,k)])
            for h,(_,_,pairs) in enumerate(cs):
                o=var(('sense',h))
                for i,j in pairs:f.add_clause([-o,bef(i,j)]);f.add_clause([o,-bef(i,j)])
            return f.solve()
        for ix in range(len(chosen)):
            for ij in list(chosen[ix][2]):
                reduced=[(a,b,[t for t in ss if t!=ij] if k==ix else ss) for k,(a,b,ss) in enumerate(chosen)]
                if not sat(reduced):chosen=reduced
        used=sorted({i for _,_,pairs in chosen for xy in pairs for i in xy})
        print('core rows',used,'comparison families',len(chosen),'sizes',[len(s) for _,_,s in chosen],flush=True)
        dst=root/(('square' if square else 'pair')+f'-line-core-{rem}{cap}.json')
        dst.write_text(json.dumps({'prefixes':ps,'cuts':chosen})+'\n')
    print(rem,len(toks),'usable',len(forms),'strict pairs',len({tuple(sorted(e)) for _,_,pairs in forms for e in pairs}),'order',ans,flush=True)
    return ans

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('n',type=int);ap.add_argument('rem',nargs='+',type=int);ap.add_argument('--tag',default='');ap.add_argument('--exact',action='store_true');ap.add_argument('--maps',action='store_true');ap.add_argument('--square',action='store_true');a=ap.parse_args()
    for r in a.rem:probe(a.n,r,a.tag,a.exact,a.maps,a.square)
