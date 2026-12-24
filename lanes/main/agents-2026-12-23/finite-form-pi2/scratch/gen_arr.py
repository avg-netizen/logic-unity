import re
S='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
src=open(S+'RoadWeakBaseFnfArr.lean').read()
core=open('core.txt').read()
def ren(t):
    t=re.sub(r'\bAfF\b','PfF',t); t=re.sub(r'\bAfO\b','PfO',t); t=re.sub(r'\bAf\b','Pf',t)
    t=re.sub(r'\baff\b','pff',t); t=re.sub(r'\bafr\b','pfr',t)
    return t
def between(a,b):
    i=src.index(a); j=src.index(b,i); return src[i:j]
fun=between("/-! ### One function in another -/","/-! ### Terms, cases -/")
fun=re.sub(r'\nend\n+$','\n',fun)
cases=between("/-- Definition by cases. -/","end AfF\nnamespace Af")
eqs=between("/-! ### More functions -/","/-! ### Tables -/")
tabs=between("section\nvariable {n k : ℕ} {F G H K : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}\ndef AfF.tv ","/-! ### Recursion -/")
tabs=tabs.replace("      | apply Af.all\n      | apply Af.ex)","      | apply AfF.mkS)").replace("      | with_reducible apply Af.all\n      | with_reducible apply Af.ex\n","")
rest=between("/-- F p x is computed from values F q y with y < x and q ≤ b p x. -/","end\nend LogicUnity")
rest=rest.replace("(b : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N) (hb : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => b 𝔐 (v 0) (v 1))","(b : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N) (hb : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => b 𝔐 (v 0) (v 1))")
rest=rest.replace("(hμ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => μ 𝔐 (v 0) (v 1)) (hb : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => b 𝔐 (v 0) (v 1))","(hμ : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => μ 𝔐 (v 0) (v 1)) (hb : AfF (n := 2) (k := 0) fun 𝔐 _ v _ => b 𝔐 (v 0) (v 1))")
rest=rest.replace("(fun _ _ => .var 1) (fun 𝔐 _ => (hb 𝔐).add (.var 1))","(.var 1) (hb.add (.var 1))").replace("(fun _ _ p _ => p) (fun _ _ => .var 0)","(fun _ _ p _ => p) (.var 0)").replace("(fun _ _ => .var 0) (fun _ _ => .var 0)","(.var 0) (.var 0)")
out=core
for k,v in dict(FUN=fun,CASES=cases,MORE=eqs,TABS=tabs,REST=rest).items(): out=out.replace('@@'+k+'@@\n',ren(v))
assert '@@' not in out
open('RoadWeakBasePitArr.lean','w').write(out)
