from gen import *
H='''import LogicUnity.CrossRepo.RoadWeakBaseGtzAri
import LogicUnity.CrossRepo.RoadWeakBaseSocSrc
import LogicUnity.CrossRepo.RoadWeakBaseForParse

/-!
# WEAK BASE: one formula without a set variable for all models of RCA₀

`Af P`, `AfF F`, `AfO F`: as `Df`, `DfF`, `DfO` of `RoadWeakBaseLinDfn` (a formula that says P, or gives the graph of F, in every model of RCA₀), together with the proof that the formula has no set variable (`Ar` of `RoadWeakBaseGtzAri`). The rules have the same names and the same form as there, and so have the tactics `aff`, `afr`; so a definition is carried over by a change of names.

* **`AfF.rec1`**: a function given by its clause F x = T F x, where T uses F only at arguments y with μ(y) < μ(x) and y < B(x). The formula says: there is a number s that codes a finite table with an entry at x such that, for each entry z of s and each table s' that extends s, s(z) = T s' z. B is not in the formula; that some function B of the model exists is enough.
* `AfF.rec2`, `AfF.rec3`, `AfF.recp`, `AfF.recq`: more arguments, with bounds for each of them. `Af.rec2`: relations.

Not claimed: a bound on the number of quantifiers of these formulas.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz (Ar ar_sub)

set_option autoImplicit false
set_option linter.unusedVariables false

theorem ar_gr {k : ℕ} : ∀ {m : ℕ} (t : XTm m) {n : ℕ} (ρ : Fin m → Tm n) (y : Tm n), Ar (gr (k := k) t ρ y) = true
  | _, .var i, _, ρ, y => by simp [gr, Ar]
  | _, .zero, _, ρ, y => by simp [gr, Ar]
  | _, .one, _, ρ, y => by simp [gr, Ar]
  | _, .add s t, _, ρ, y => by simp [gr, Ar, Fml.ex, ar_gr s, ar_gr t]
  | _, .mul s t, _, ρ, y => by simp [gr, Ar, Fml.ex, ar_gr s, ar_gr t]
  | _, .fst s, _, ρ, y => by simp [gr, Ar, Fml.ex, Fml.or, ar_gr s]
  | _, .snd s, _, ρ, y => by simp [gr, Ar, Fml.ex, Fml.or, ar_gr s]
  | _, .rem s t, _, ρ, y => by simp [gr, Ar, Fml.ex, ar_gr s, ar_gr t]
/-- The translation into the pure language brings in no set variable. -/
theorem ar_tr : ∀ {n k : ℕ} (φ : Fml XTm n k), Ar (tr φ) = Ar φ
  | _, _, .eq s t => by simp [tr, Ar, Fml.ex, ar_gr]
  | _, _, .lt s t => by simp [tr, Ar, Fml.ex, ar_gr]
  | _, _, .mem t X => by simp [tr, Ar, Fml.ex]
  | _, _, .not φ => ar_tr φ
  | _, _, .and φ ψ => congrArg₂ _ (ar_tr φ) (ar_tr ψ)
  | _, _, .all φ => ar_tr φ
  | _, _, .allS φ => rfl

noncomputable section

/-- **One formula without a set variable for P in all models of RCA₀.** -/
structure Af {n k : ℕ} (P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop) where
  φ : Fml Tm n k
  sat : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets), Sat φ v V ↔ P 𝔐 v V
  ar : Ar φ = true
'''
f='RoadWeakBaseLinDfn.lean'
s=H+cv(rd(f,'/-- **One formula for the graph','section'))
s+='''section
variable {n k m l : ℕ}

namespace Af
variable {P Q : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop}
/-- The formula in the class `Df`. -/
def df (h : Af P) : Uni.Df P := ⟨h.φ, h.sat⟩
theorem ar2 {a b : Bool} (h : a = true) (k : b = true) : (a && b) = true := by rw [h, k]; rfl
/-- The same formula for an equivalent relation. -/
def cast (h : Af P) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, P 𝔐 v V ↔ Q 𝔐 v V) : Af Q := ⟨h.φ, fun 𝔐 _ v V => (h.sat 𝔐 v V).trans (e 𝔐 v V), h.ar⟩
/-- A formula of the readable layer. -/
def ofX (φ : Fml XTm n k) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, Sat φ v V ↔ P 𝔐 v V) (a : Ar φ = true := by rfl) : Af P := ⟨tr φ, fun 𝔐 _ v V => (sat_tr φ v V).trans (e 𝔐 v V), (ar_tr φ).trans a⟩
def not (h : Af P) : Af fun 𝔐 _ v V => ¬ P 𝔐 v V := ⟨∼h.φ, h.df.not.sat, h.ar⟩
def and (h : Af P) (k : Af Q) : Af fun 𝔐 _ v V => P 𝔐 v V ∧ Q 𝔐 v V := ⟨h.φ ⋏ k.φ, (h.df.and k.df).sat, ar2 h.ar k.ar⟩
def or (h : Af P) (k : Af Q) : Af fun 𝔐 _ v V => P 𝔐 v V ∨ Q 𝔐 v V := ⟨h.φ ⋎ k.φ, (h.df.or k.df).sat, ar2 h.ar k.ar⟩
def imp (h : Af P) (k : Af Q) : Af fun 𝔐 _ v V => P 𝔐 v V → Q 𝔐 v V := ⟨h.φ ⟹ k.φ, (h.df.imp k.df).sat, ar2 h.ar k.ar⟩
def iff (h : Af P) (k : Af Q) : Af fun 𝔐 _ v V => P 𝔐 v V ↔ Q 𝔐 v V := ⟨h.φ ⟺ k.φ, (h.df.iff k.df).sat, ar2 (ar2 h.ar k.ar) (ar2 k.ar h.ar)⟩
def tru : Af (n := n) (k := k) fun _ _ _ _ => True := .ofX (0 ≐ 0) fun _ _ _ _ => iff_of_true rfl trivial
section
variable {R : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → 𝔐.N → (Fin k → 𝔐.sets) → Prop} (h : Af (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V)
include h
def all : Af fun 𝔐 _ v V => ∀ x, R 𝔐 v x V := ⟨h.φ.all, (Uni.Df.all h.df).sat, h.ar⟩
def ex : Af fun 𝔐 _ v V => ∃ x, R 𝔐 v x V := ⟨h.φ.ex, (Uni.Df.ex h.df).sat, h.ar⟩
end
/-- Other variables. -/
def ren (h : Af P) (σ : Fin n → Fin m) (τ : Fin k → Fin l) : Af (n := m) (k := l) fun 𝔐 _ v V => P 𝔐 (fun i => v (σ i)) fun i => V (τ i) :=
  ⟨h.φ.sub (fun i => .var (σ i)) τ, (h.df.ren σ τ).sat, (ar_sub _ _ _).trans h.ar⟩
end Af

'''
s+=cv(rd(f,'namespace DfF','def mem ' if False else '/-! ### The value of a set as a function -/'))
# drop mem and isFun
i=s.index('def mem (h : AfF F)'); j=s.index('end Af\n',i); s=s[:i]+s[j:]
s+='end\n\n'  # closes the section opened before "namespace Af" pieces if needed
s+=cv(rd(f,'/-! ### Sequences of values -/','/-- X(p, x) and X(p, q, x). -/'))
tac=cv(rd(f,'/-- **The formula for a relation or a function that is built from known ones.**','/-! ### Recursion -/'))
tac=tac.replace("      | apply AfF.vl3\n      | apply AfF.vl2\n      | apply AfF.vl\n","      | apply AfF.tv3\n      | apply AfF.tv2\n      | apply AfF.tv\n")
for x in ['mem','isFun']: tac=tac.replace('      | apply Af.%s\n'%x,'')
tr=cv(rd('RoadWeakBaseFosList.lean','/-- `dff` with cheap','noncomputable section'))
tr=tr.replace("      | with_reducible apply AfF.vl3\n      | with_reducible apply AfF.vl2\n      | with_reducible apply AfF.vl\n","      | with_reducible apply AfF.tv3\n      | with_reducible apply AfF.tv2\n      | with_reducible apply AfF.tv\n")
for x in ['mem','isFun']: tr=tr.replace('      | with_reducible apply Af.%s\n'%x,'')
REC=open('rec.txt').read()
s+='''
/-! ### Tables -/

section
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
/-- The value of the table s at z: an entry v + 1 says "the value is v", the entry 0 says "no value". -/
def tv (s z : 𝔐.N) : 𝔐.N := WeakBase.pd (WeakBase.ent s z)
def tv2 (s p x : 𝔐.N) : 𝔐.N := tv s (RCA0.pair p x)
def tv3 (s p q x : 𝔐.N) : 𝔐.N := tv s (RCA0.pair p (RCA0.pair q x))
end
section
variable {n k : ℕ} {F G H K : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def AfF.tv (h : AfF F) (l : AfF G) : AfF fun 𝔐 _ v V => Fnf.tv (F 𝔐 v V) (G 𝔐 v V) := (h.ent l).pd
def AfF.tv2 (h : AfF F) (l : AfF G) (m : AfF H) : AfF fun 𝔐 _ v V => Fnf.tv2 (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := h.tv (l.pair m)
def AfF.tv3 (h : AfF F) (l : AfF G) (m : AfF H) (o : AfF K) : AfF fun 𝔐 _ v V => Fnf.tv3 (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) (K 𝔐 v V) := h.tv (l.pair (m.pair o))
end

'''+tac+tr+REC+'''
end
end LogicUnity.CrossRepo.WeakBase.Fnf
'''
open('RoadWeakBaseFnfArr.lean','w').write(s)
