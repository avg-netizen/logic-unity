"""Writes TestStar.lean: F* from the rows by star.py of ../../rows-recognized/scratch (written before the Lean modules) against readS, on random sources."""
import sys,os
H=os.path.dirname(os.path.abspath(__file__));B=os.path.join(H,'../../rows-recognized/scratch');sys.path.insert(0,B);os.chdir(B)
import star
M={'N':'n','AN':'a','ANk':'k','AB':'g','B':'b','C':'c','NB':'nb','NC':'nc','L':'n'}
def term(q):
    if q=='s': return '.seed'
    if q[0]=='r': return f'(.raise {term(q[1])})'
    _,a,b,K,w=q
    return f"(.move {term(a)} {term(b)} {len(K)} (fun i => ([{', '.join(term(k) for k in K)}] : List Mixed).getD i.1 .seed) [{', '.join(map(str,w))}])"
def want(q):
    o,_,_=star.star(star.rows(0,q));dep=[];ev=[];r=[]
    for _,p,l,_ in o:
        c=l.endswith('c') and l in('Lc','ANkc');l=l[:-1] if c else l
        dep.append(0 if p<0 else dep[p]+1);e=l in('L','ANk');x=e and not c and p>=0 and ev[p];ev.append(e)
        r.append(f"({dep[-1]}, .{M[l]}, {'true' if x else 'false'})")
    return '['+', '.join(r)+']'
L=star.sources(5,60,8,170)+star.deep(6,60,7,200)
with open(os.path.join(H,'TestStar.lean'),'w') as f:
    f.write("import RoadMixedRecogMain\nset_option autoImplicit false\nset_option maxRecDepth 20000\nnamespace LogicUnity.CrossRepo.MixedRecog\nopen LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed\n")
    for i,q in enumerate(L): f.write(f"def q{i} : Mixed := {term(q)}\ndef r{i} : Ms := {want(q)}\n")
    f.write("def all : List (Mixed × Ms) := ["+', '.join(f'(q{i}, r{i})' for i in range(len(L)))+"]\n")
    f.write("#eval (all.length, (all.filter fun x => decide (readS (tp x.1) = x.2)).length, (all.filter fun x => decide (fs 0 (fr x.1) = x.2)).length, (all.filter fun x => x.2.any fun r => r.2.2).length)\n")
    f.write("/-- pairs, pairs with ⊑* by the program -/\n#eval let Y := all.map fun x => x.2; (Y.length * Y.length, (Y.map fun a => (Y.filter fun b => covB a b).length).sum)\nend LogicUnity.CrossRepo.MixedRecog\n")
print(len(L))
