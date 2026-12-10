"""Turn candidate rank-three cuts into exact mixed-word paths and Lean replays."""
from pathlib import Path
from mixed_flow import bits, shape_digits, path_between, NAMES
from rewriting import RULES
import sys
HERE=Path(__file__).resolve().parent

def get(code,root):
    rows=(HERE/f'scan3_{code}.txt').read_text().splitlines()
    numbers=list(map(int,rows[0].split()[1:]))
    base=2 if root in 'ft' else 3
    rem='ft'.index(root) if root in 'ft' else int(root)
    prefixes=['<'+bits((p-rem)//base) for p in numbers]
    pairs=[]
    for line in rows[1:]:
        m,a,b,u,c,d,v,_=map(int,line.split())
        ends=[shape_digits([3]*b+[2]*a,u)+'>',shape_digits([3]*d+[2]*c,v)+'>']
        if m==3:ends.reverse()
        pairs.append(ends)
    if root=="2":
        prefixes=["<","<f","<tf"]
        pairs=[[bits(a)+">",bits(b)+">"] for a,b in [(9,94),(15,183),(7,60)]]
    paths=[]
    for i,p in enumerate(prefixes):
        prow=[]
        for j,(u,v) in enumerate(pairs):
            start,end=[p+root+w for w in ((u,v) if i==j else (v,u))]
            route=path_between(start,end)
            if route is None: raise ValueError((code,i,j,start,end))
            w=start
            for r,pos in route:
                a,b=RULES[NAMES.index(r)]
                assert w[pos:pos+len(a)]==a
                w=w[:pos]+b+w[pos+len(a):]
            assert w==end
            prow.append(route)
            print(root,i,j,len(route),sorted(set(NAMES)-{r for r,_ in route}),file=sys.stderr)
        paths.append(prow)
    return prefixes,pairs,paths

def leanword(s):
    names={'<':'lmark','>':'rmark','0':'d0','1':'d1','2':'d2'}
    return '['+','.join('.'+names.get(c,c) for c in s)+']'

def emit(code,root):
    prefix,pairs,paths=get(code,root)
    candidate='ft012'[code]
    sym=('.d'+root) if root.isdigit() else ('.'+root)
    print('import LogicUnity.Lanes.AstraC3.RankBound\n\nnamespace LogicUnity.Lanes.AstraC3\nopen LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix\n')
    print('set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n')
    print('private def p : Fin 3 → List Sym := !['+','.join(map(leanword,prefix))+']')
    for k,label in enumerate(['x','y']):
        print(f'private def {label} : Fin 3 → List Sym := !['+','.join(leanword(uv[k]) for uv in pairs)+']')
    print(f'private def word (i : Fin 3) (s : List Sym) := (p i ++ [{sym}]) ++ s\n')
    for i in range(3):
        for j in range(3):
            path=paths[i][j];tag=str(i)+str(j)
            print(f'private def path{tag} : List (Rule × ℕ) := [')
            print(',\n'.join('  '+', '.join(f'(.{r},{n})' for r,n in path[k:k+12]) for k in range(0,len(path),12))+']')
            ll,rr=('x','y') if i==j else ('y','x')
            print(f'private theorem run{tag} : runDerivation path{tag} (word {i} ({ll} {j})) = some (word {i} ({rr} {j})) := by decide')
            if i==j:
                assert {r for r,_ in path}==set(NAMES)
                print(f'private def pos{tag} : Rule → ℕ')
                for r in NAMES:print(f'  | .{r} => '+str(next(n for s,n in path if s==r)))
                print(f'private theorem mem{tag} (r : Rule) : (r,pos{tag} r) ∈ path{tag} := by cases r <;> decide')
    name='rank_three_'+sym[1:]
    print(f'''\ntheorem {name} (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) {{r}} (hs : I.StrictlyOrients r) :
    3 ≤ (leading I {sym}).rank := by
  apply rank_from_three_cuts I h00 {sym} p x y
  intro i j
  change if i=j then 0 < I.eval (word i (x j)) 0 4 - I.eval (word i (y j)) 0 4
    else I.eval (word i (x j)) 0 4 - I.eval (word i (y j)) 0 4 ≤ 0
  fin_cases i <;> fin_cases j''')
    for i in range(3):
        for j in range(3):
            tag=str(i)+str(j)
            if i==j: print(f'  · exact sub_pos.mpr (lt_of_not_ge fun hn => no_strict_of_cert I hw h00 path{tag} _ _ run{tag} pos{tag} mem{tag} hn r hs)')
            else: print(f'  · exact sub_nonpos.mpr (I.rewrites_matGE hw (runDerivation_sound _ _ _ run{tag}) 0 4)')
    print(f'\nend LogicUnity.Lanes.AstraC3\n\n#print axioms LogicUnity.Lanes.AstraC3.{name}')

if __name__=='__main__':
    i=int(sys.argv[1]);emit(i,'ft012'[i])
