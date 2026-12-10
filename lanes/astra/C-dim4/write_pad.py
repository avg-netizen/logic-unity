"""Generate kernel checks for exact mixed-radix padded-flow certificates."""
from pathlib import Path
from math import comb
import sys,json
from mixed_flow import bits,shape_digits,path_between,NAMES
from rewriting import RULES
folder=Path(__file__).resolve().parent
def lit(xs):return '['+','.join(map(str,xs))+']'
def bs(xs):return lit('true' if x=='t' else 'false' for x in xs)
def generate(k,h,j,d,restricted=False):
    cert=json.loads((folder/(f'pad_{k}_{h}_{j}_{d}_1'+('_1' if restricted else '')+'_exact.json')).read_text())
    P=2**k;H=3**h
    def label(n):
        q=1
        while 2*q*P*H<=n:q*=2
        u,s=divmod(n,q);p,c=divmod(u,H)
        return bits(p),shape_digits([3]*h,c),bits(s+q)
    def point(x):
        p,c,s=x;return '⟨'+','.join([bs(p),lit(c),bs(s)])+'⟩'
    def kw(t):
        if t[0]==0:return '.offset '+bs(t[1])+' '+lit(t[2])
        return '.term '+lit(t[1])+' '+bs(t[2])+' '+str(t[3])
    es=[];keys=set();bal={}
    for a,b,w in cert:
        x,y=label(a),label(b)
        for (p,c,s),sign in [(x,1),(y,-1)]:
            t=(0,p,c);keys.add(t);bal[t]=bal.get(t,0)+sign*w
            n=int(p.translate(str.maketrans('ft','01')),2)
            for i in range(d+1):
                t=(1,c,s,i);keys.add(t);bal[t]=bal.get(t,0)+sign*w*comb(n,i)
        src='<'+''.join(x)+'>';dst='<'+''.join(y)+'>'
        path=path_between(src,dst)
        assert path and w>0
        cur=src
        for r,pos in path:
            lhs,rhs=RULES[NAMES.index(r)];assert cur[pos:pos+len(lhs)]==lhs
            cur=cur[:pos]+rhs+cur[pos+len(lhs):]
        assert cur==dst
        es.append((x,y,w,path))
    assert not any(bal.values())
    es.sort(key=lambda e:len({r for r,_ in e[3]}),reverse=True)
    assert len({r for r,_ in es[0][3]})==11
    name='no_strict_center_pad' if restricted else f'no_strict_pad{h}'
    allow=' (fun c => c == [1])' if restricted else ''
    if restricted: assert all(x[1]=='1' and y[1]=='1' for x,y,_,_ in es)
    print('import LogicUnity.Lanes.AstraC3.PaddedMoment\n\nnamespace LogicUnity.Lanes.AstraC3\nopen LogicUnity.TrackC\n')
    print('set_option maxRecDepth 100000\nset_option maxHeartbeats 5000000\n')
    for i,(x,y,w,path) in enumerate(es):
        rs=[f'(.{r},{a})' for r,a in path]
        print(f'private def e{i} : PadEdge := ⟨{point(x)},{point(y)},{w},[')
        print(',\n'.join('  '+','.join(rs[t:t+12]) for t in range(0,len(rs),12))+']⟩')
    print('private def others := '+lit(f'e{i}' for i in range(1,len(es))))
    print('private def keys : List PadKey := [\n  '+',\n  '.join(map(kw,sorted(keys)))+']')
    print('private def pos : Rule → ℕ')
    for r in NAMES:print(f'  | .{r} => '+str(next(a for s,a in es[0][3] if s==r)))
    print('private theorem uses (r : Rule) : (r,pos r) ∈ e0.path := by cases r <;> decide')
    print(f'private theorem valid : (e0::others).all goodPadEdge = true := by decide')
    print(f'private theorem shape : (e0::others).all (goodShape {k} {h}) = true := by decide')
    print(f'private theorem allKeys : (e0::others).all (usesKeys {d} keys) = true := by decide')
    # Split the arithmetic in chunks to limit reduction memory.
    kz=sorted(keys)
    for i in range(0,len(kz),10):
        print(f'private theorem bal{i} : (keys.drop {i} |>.take 10).all (fun j => tally {d} (e0::others) PadEdge.src j == tally {d} (e0::others) PadEdge.dst j) = true := by decide')
    print(f'private theorem balances : keys.all (fun j => tally {d} (e0::others) PadEdge.src j == tally {d} (e0::others) PadEdge.dst j) = true := by')
    print('  change ('+' ++ '.join(f'(keys.drop {i} |>.take 10)' for i in range(0,len(kz),10))+').all _ = true')
    print('  simp only [List.all_append,'+','.join(f'bal{i}' for i in range(0,len(kz),10))+',Bool.and_self]')
    checker='no_strict_of_pad_where I hw h00'+allow if restricted else 'no_strict_of_pad I hw h00'
    ok=' (by decide)' if restricted else ''
    print(f'\ntheorem {name} (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)\n    (m : PadModel I {k} {h} {d}{allow}) : ∀ r, ¬ I.StrictlyOrients r :=\n  {checker} m keys e0 others valid shape{ok} allKeys balances pos uses (by decide)')
    print(f'\nend LogicUnity.Lanes.AstraC3\n\n#print axioms LogicUnity.Lanes.AstraC3.{name}')
    print(h,len(es),sum(len(e[3]) for e in es),len(kz),file=sys.stderr)
if __name__=='__main__':generate(*map(int,sys.argv[1:]))
