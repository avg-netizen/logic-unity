import re
exec(open('gen3.py').read().split("go('FnfArl'")[0])
g=open(S+'RoadWeakBaseGtzAri.lean').read()
def cut(t,a,b):
    i=t.index(a); j=t.index(b,i); return t[i:j]
def ren2(t):
    t=re.sub(r'\bDfF\b','PfF',t); t=re.sub(r'\bDf\b','Pf',t); t=re.sub(r'\bDfS\b','PfS',t); t=re.sub(r'\bdfr\b','pfr',t); t=re.sub(r'\bdff\b','pff',t)
    return t
relA=cut(g,"open Classical in\n/-- The same for a relation. -/","/-- The rules, applied to a formula")
defs=cut(g,"section\nvariable {n k : ℕ} {F G H K M","variable {h : DfF F} {l : DfF G} {m : DfF H} {o")+"end\n\n"
defs+=cut(g,"open Classical in\ndef aapp","section\nvariable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}\ndef afapp")
defs+=cut(g,"section\nvariable {n k : ℕ} {F G H K M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}\ndef afapp","variable {h : DfF F} {l : DfF G} {m : DfF H} (a : A2 h)")+"end\n"
defs+=cut(g,"def aFm :","section\nvariable {n k : ℕ} {F G : ∀")
defs+=cut(g,"section\nvariable {n k : ℕ} {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}\ndef afFm","variable {h : DfF F} {l : DfF G} (a : A2 h)")+"end\n"
defs+=cut(g,"def aFresh","def aPat")
defs=defs.replace("/-- \"d is a derivation of PAT\", without a set variable. -/","/-- \"d is a derivation of PAT.\" -/")
recA=cut(g,"/-- **A function given by its clauses, without a set variable.**","open Classical in\n/-- The same for a relation. -/")
i=recA.index("  ⟨(Df.ex (n := 4)"); j=recA.index("    have f := fn 𝔐\n")
proof=recA[j:]
proof=proof.replace("rintro ⟨s, a, b⟩","rintro ⟨s, a', b⟩\n      have a : ∀ k x, k + x ≤ v 2 + v 3 → ent s (pair k x) = T 𝔐 (fun k x => ent s (pair k x)) (v 1) k x := fun k x l => a' k ((lt_succ_le _ _).mpr (le_self_add.trans l)) x ((lt_succ_le _ _).mpr (le_add_self.trans l)) l")
proof=proof.replace("fun k x l => ?_, by rw [E _ _ le_rfl]; exact e⟩","fun k _ x _ l => ?_, by rw [E _ _ le_rfl]; exact e⟩")
assert "a', b" in proof and "fun k _ x _ l" in proof
assert proof.rstrip().endswith("⟩")
newA=recA[:i].replace("without a set variable.** T","with a bounded condition on the table.** T")+'''  .ofSg ((Sg.ex (n := 4) (k := 0) (R := fun 𝔐 _ v s _ => (∀ k, k < v 2 + v 3 + 1 → ∀ x, x < v 2 + v 3 + 1 → k + x ≤ v 2 + v 3 → ent s (pair k x) = T 𝔐 (fun k x => ent s (pair k x)) (v 1) k x) ∧ v 0 = ent s (pair (v 2) (v 3)))
    (Pf.and (.ball (B := fun 𝔐 _ v _ => v 3 + v 4 + 1) (R := fun 𝔐 _ v k _ => ∀ x, x < v 3 + v 4 + 1 → k + x ≤ v 3 + v 4 → ent (v 0) (pair k x) = T 𝔐 (fun k x => ent (v 0) (pair k x)) (v 2) k x) (.add (.add (.var 3) (.var 4)) .one)
      (.ball (B := fun 𝔐 _ v _ => v 4 + v 5 + 1) (R := fun 𝔐 _ v x _ => v 0 + x ≤ v 4 + v 5 → ent (v 1) (pair (v 0) x) = T 𝔐 (fun k x => ent (v 1) (pair k x)) (v 3) (v 0) x) (.add (.add (.var 4) (.var 5)) .one)
        (.imp (.leF (.add (.var 1) (.var 0)) (.add (.var 5) (.var 6))) (.eqF (.ent (.var 2) (.pair (.var 1) (.var 0))) ⟨h.d.ren (m := 8) (l := 0) ![0, 5, 2, 1, 3] id⟩))))
      (.eqF (.var 1) (.ent (.var 0) (.pair (.var 3) (.var 4))))).pos).cast fun 𝔐 _ v _ => by
    change (∃ s : 𝔐.N, (∀ k, k < v 2 + v 3 + 1 → ∀ x, x < v 2 + v 3 + 1 → k + x ≤ v 2 + v 3 → ent s (pair k x) = T 𝔐 (fun k x => ent s (pair k x)) (v 1) k x) ∧ v 0 = ent s (pair (v 2) (v 3))) ↔ v 0 = F 𝔐 (v 1) (v 2) (v 3)
'''+proof.rstrip()[:-1]+")\n\n"
pa=open(S+'RoadWeakBaseFnfPa.lean').read()
k=pa.index("open Classical in\n/-- **A relation with one argument"); reco=pa[k:pa.index("namespace Num\n",k)].replace('def Af.reco','def _root_.LogicUnity.CrossRepo.WeakBase.Fnf.Af.reco')
num=cut(pa,"namespace Num\nsection\n","end Num")
num=num.replace("namespace Num\n","")
subs=[(".of (dfL j) (ar_L j)","hL j"),(".of (afins (.var 0) (.var 1) (.var 2)) (ar_ins (.var _) (.var _) (.var _))","afins (.var 0) (.var 1) (.var 2)"),
(".of (afTm (.var 0) (.var 1)) (ar_Tm (.var _) (.var _))","afTm (.var 0) (.var 1)"),(".of (afOc (.var 0) (.var 1)) (ar_Oc (.var _) (.var _))","afOc (.var 0) (.var 1)")]
for a,b in subs:
    assert num.count(a)==1,a; num=num.replace(a,b)
small='''section
variable {n k : ℕ} {F G H : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def hL : ∀ j : ℕ, PfF (n := n) (k := k) fun 𝔐 _ _ _ => (L j : 𝔐.N)
  | 0 => .zero
  | j+1 => (hL j).add .one
def hnd (j : ℕ) (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => nd j (F 𝔐 v V) (G 𝔐 v V) := .cons (hL j) (.cons h l)
def hp1 (h : PfF F) : PfF fun 𝔐 _ v V => p1 (F 𝔐 v V) := h.tl.hd
def hp2 (h : PfF F) : PfF fun 𝔐 _ v V => p2 (F 𝔐 v V) := h.tl.tl
def hndN (h : PfF F) (l : PfF G) (m : PfF H) : PfF fun 𝔐 _ v V => ndN (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .cons h (.cons l m)
abbrev PfS (S : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → Prop) := Pf (n := 3) (k := 0) fun 𝔐 _ v _ => S 𝔐 (v 0) (v 1) (v 2)
end

'''
pat=ren2(newA+relA+small+defs)
for a,b in [('dfL','hL'),('dfnd','hnd'),('dfp1','hp1'),('dfp2','hp2'),('dfndN','hndN')]: pat=re.sub(r'\b%s\b'%a,b,pat)
pat=re.sub(r'(?<![\w.])rem (?=[(\w])','Gtz.rem ',pat); pat=re.sub(r'(?<![\w.])fn_ins\b','Gtz.fn_ins',pat)
pat=pat.replace('delta PfS Fresh; pfr [afOc, afMem]','FRESH')
assert 'FRESH' in pat
pat=pat.replace('by FRESH','''
  .and (.not (afOc (.var 0) (.var 1))) (.ball (n := 3) (k := 0) (B := fun _ _ v _ => v 2) (R := fun _ _ v X _ => Mem X (v 2) → ¬ Oc (v 0) X) (.var 2) (.imp (afMem (.var 0) (.var 3)) (.not (afOc (.var 1) (.var 0)))))''')
pa2=sites(ren(reco+num))
head='''import LogicUnity.CrossRepo.RoadWeakBasePitArr
import LogicUnity.CrossRepo.RoadWeakBaseFnfPa

/-!
# WEAK BASE: "d is a derivation of PAT" and "d is a derivation of the usual Peano arithmetic" are decidable

* **`aDer`**, `afnee`: "d is a derivation of PAT" (`Der`) and its number `nee d` in the class `Pf` of `RoadWeakBasePitArr`; **`dHDer`**, `dfml`: the same for the usual system on codes (`HDer`, `fml`). The clauses are those of `RoadWeakBaseGtzAri` and `RoadWeakBaseFnfPa`, carried over by a change of names; the names are the same, in the namespace `Fnf.Pit`.
* `recA`: a function given by its clauses; the quantifiers of the condition on the table are bounded.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf.Pit
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding aapp ains ang arem aMem aOc aTm aFm anee aFresh aDer aPat recA relA afBin afQu afLf afinsG afaxl afapp afins afng afrem afMem afOc afTm afFm afnee
open LogicUnity.CrossRepo.WeakBase.Gtz.Hil hiding dnxt dHf dfml dHDer

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

'''
open('RoadWeakBasePitPat.lean','w').write(head+pat+"/-! ### The usual system -/\n\n"+pa2+"end\nend LogicUnity.CrossRepo.WeakBase.Fnf.Pit\n")
