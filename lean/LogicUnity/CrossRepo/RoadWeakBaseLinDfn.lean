import LogicUnity.CrossRepo.RoadWeakBaseDrvCmp
import LogicUnity.CrossRepo.RoadWeakBaseSynExt
import LogicUnity.CrossRepo.RoadWeakBaseFinCmp

/-!
# WEAK BASE: one formula for a relation or a function given in all models of RCA₀

The functions of `RoadWeakBaseFin*`, `RoadWeakBaseTap*` are given in each model by a recursion theorem. For a sentence one formula is needed that defines them in all models at once.

* `Df P`: a formula of the pure language that says P in every model of RCA₀ (countable or not, in the lowest universe). P may depend on numbers and on sets. `DfF F`: the same for "y is the value of F". `DfO F`: for functions with the values <, ≡, >.
  These are data: the formula is `.φ`, the proof `.sat`.
* Closure: connectives, quantifiers over numbers and sets, cases, and one definable function in another (`ap1`, …, `app1`, …). The tactic `dff` applies these rules, as `rdd` does for `Fn`. The formulas may have any complexity.
* `DfF.the`: the only y with a property. `DfF.mkS`: the sequence of the values below a bound.
* `vl X c`, `vl2 X p x`, `vl3 X p q x`: the value of the set X as a function, 0 if X is not a function there; definable from X.
* **Recursion**: `Df.rec1`, `Df.rec2` (relations), `DfF.rec1`, `DfF.rec2`, `DfF.rec3` (functions, with any size μ), `DfF.recp` (a parameter p, and calls (p', y) with y < x and any p'). If F satisfies F x = T F x in every model, and T F x uses F only
  at arguments with a smaller size, then y = F x is said by "there is a set X that is a function and satisfies X(z) = T X z for all z, and X(x) = y". Such an X exists, since the graph of F is a set of the model; it is the only one, by
  strong induction on the size. So no bound for a certificate is needed. The user gives: the formula for T, the fact that F is a function of the model, the clause, and that T uses only smaller arguments.

What such a formula means is said by `.sat`, not by the form of the formula.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-- **One formula for P in all models of RCA₀.** -/
structure Df {n k : ℕ} (P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop) where
  φ : Fml Tm n k
  sat : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets), Sat φ v V ↔ P 𝔐 v V
/-- **One formula for the graph of F in all models of RCA₀.** The value is the variable number 0. -/
structure DfF {n k : ℕ} (F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N) where
  d : Df (n := n+1) (k := k) fun 𝔐 _ w V => w 0 = F 𝔐 (fun i => w i.succ) V
/-- The same for functions with the values <, ≡, >. -/
structure DfO {n k : ℕ} (F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Ordering) where
  d : ∀ r, Df (n := n) (k := k) fun 𝔐 _ v V => F 𝔐 v V = r

section
variable {n k m l : ℕ}

namespace Df
variable {P Q : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop}
/-- The same formula for an equivalent relation. -/
def cast (h : Df P) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, P 𝔐 v V ↔ Q 𝔐 v V) : Df Q := ⟨h.φ, fun 𝔐 _ v V => (h.sat 𝔐 v V).trans (e 𝔐 v V)⟩
/-- A formula of the readable layer. -/
def ofX (φ : Fml XTm n k) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, Sat φ v V ↔ P 𝔐 v V) : Df P := ⟨tr φ, fun 𝔐 _ v V => (sat_tr φ v V).trans (e 𝔐 v V)⟩
def not (h : Df P) : Df fun 𝔐 _ v V => ¬ P 𝔐 v V := ⟨∼h.φ, fun 𝔐 _ v V => not_congr (h.sat 𝔐 v V)⟩
def and (h : Df P) (k : Df Q) : Df fun 𝔐 _ v V => P 𝔐 v V ∧ Q 𝔐 v V := ⟨h.φ ⋏ k.φ, fun 𝔐 _ v V => and_congr (h.sat 𝔐 v V) (k.sat 𝔐 v V)⟩
def or (h : Df P) (k : Df Q) : Df fun 𝔐 _ v V => P 𝔐 v V ∨ Q 𝔐 v V := ⟨h.φ ⋎ k.φ, fun 𝔐 _ v V => sat_or.trans (or_congr (h.sat 𝔐 v V) (k.sat 𝔐 v V))⟩
def imp (h : Df P) (k : Df Q) : Df fun 𝔐 _ v V => P 𝔐 v V → Q 𝔐 v V := ⟨h.φ ⟹ k.φ, fun 𝔐 _ v V => sat_imp.trans (imp_congr (h.sat 𝔐 v V) (k.sat 𝔐 v V))⟩
def iff (h : Df P) (k : Df Q) : Df fun 𝔐 _ v V => P 𝔐 v V ↔ Q 𝔐 v V := ⟨h.φ ⟺ k.φ, fun 𝔐 _ v V => sat_iff.trans (iff_congr (h.sat 𝔐 v V) (k.sat 𝔐 v V))⟩
def tru : Df (n := n) (k := k) fun _ _ _ _ => True := .ofX (0 ≐ 0) fun _ _ _ _ => iff_of_true rfl trivial

section
variable {R : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → 𝔐.N → (Fin k → 𝔐.sets) → Prop} (h : Df (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V)
include h
def all : Df fun 𝔐 _ v V => ∀ x, R 𝔐 v x V := ⟨h.φ.all, fun 𝔐 _ v V => forall_congr' fun x => h.sat 𝔐 (cns x v) V⟩
def ex : Df fun 𝔐 _ v V => ∃ x, R 𝔐 v x V := ⟨h.φ.ex, fun 𝔐 _ v V => sat_ex.trans (exists_congr fun x => h.sat 𝔐 (cns x v) V)⟩
end
section
variable {R : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → 𝔐.sets → (Fin k → 𝔐.sets) → Prop} (h : Df (n := n) (k := k+1) fun 𝔐 _ v W => R 𝔐 v (W 0) (fun i => W i.succ))
include h
def allS : Df fun 𝔐 _ v V => ∀ X, R 𝔐 v X V := ⟨h.φ.allS, fun 𝔐 _ v V => forall_congr' fun X => h.sat 𝔐 v (cns X V)⟩
def exS : Df fun 𝔐 _ v V => ∃ X, R 𝔐 v X V := ⟨h.φ.exS, fun 𝔐 _ v V => sat_exS.trans (exists_congr fun X => h.sat 𝔐 v (cns X V))⟩
end

/-- Other variables. -/
def ren (h : Df P) (σ : Fin n → Fin m) (τ : Fin k → Fin l) : Df (n := m) (k := l) fun 𝔐 _ v V => P 𝔐 (fun i => v (σ i)) fun i => V (τ i) :=
  ⟨h.φ.sub (fun i => .var (σ i)) τ, fun 𝔐 _ v V => (sat_sub h.φ _ τ v V).trans (h.sat 𝔐 _ _)⟩
end Df

namespace DfF
variable {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def cast (h : DfF F) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, F 𝔐 v V = G 𝔐 v V) : DfF G := ⟨h.d.cast fun 𝔐 _ w V => by rw [e]⟩
/-- Room for a new variable number 0. -/
def up (h : DfF F) : DfF (n := n+1) (k := k) fun 𝔐 _ w V => F 𝔐 (fun i => w i.succ) V := ⟨h.d.ren (m := n+2) (Fin.cons 0 fun i => i.succ.succ) id⟩
/-- A value of a function in place of a variable: "there is a y that is the value, and …". -/
def elim (h : DfF F) {R : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → 𝔐.N → (Fin k → 𝔐.sets) → Prop} (r : Df (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V) :
    Df fun 𝔐 _ v V => R 𝔐 v (F 𝔐 v V) V :=
  (Df.ex (R := fun 𝔐 _ v y V => y = F 𝔐 v V ∧ R 𝔐 v y V) (h.d.and r)).cast fun 𝔐 _ v V => ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨_, rfl, h⟩⟩
def var (i : Fin n) : DfF (k := k) fun _ _ v _ => v i := ⟨.ofX (XTm.var 0 ≐ XTm.var i.succ) fun _ _ _ _ => Iff.rfl⟩
def zero : DfF (n := n) (k := k) fun _ _ _ _ => 0 := ⟨.ofX (XTm.var 0 ≐ 0) fun _ _ _ _ => Iff.rfl⟩
def one : DfF (n := n) (k := k) fun _ _ _ _ => 1 := ⟨.ofX (XTm.var 0 ≐ 1) fun _ _ _ _ => Iff.rfl⟩
end DfF

/-! ### One function in another -/

section
variable {a b c d e f g : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def Df.ap1 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} (h : Df (n := 1) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0)) (ha : DfF a) : Df fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ _ x _ => P 𝔐 x) (h.ren (m := n+1) (l := k) ![0] Fin.elim0)
def Df.ap2 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → Prop} (h : Df (n := 2) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1)) (ha : DfF a) (hb : DfF b) : Df fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ v x V => P 𝔐 x (b 𝔐 v V)) (hb.up.elim (R := fun 𝔐 _ w y _ => P 𝔐 (w 0) y) (h.ren (m := n+2) (l := k) ![1, 0] Fin.elim0))
def Df.ap3 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Df (n := 3) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2)) (ha : DfF a) (hb : DfF b) (hc : DfF c) :
    Df fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ w x V => P 𝔐  x (b 𝔐 w V) (c 𝔐 w V))
    (hb.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 0) x (c 𝔐 (fun j => w j.succ) V))
    (hc.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 1) (w 0) x )
    (h.ren (m := n+3) (l := k) ![2, 1, 0] Fin.elim0)))
def Df.ap4 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Df (n := 4) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2) (v 3)) (ha : DfF a) (hb : DfF b) (hc : DfF c) (hd : DfF d) :
    Df fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ w x V => P 𝔐  x (b 𝔐 w V) (c 𝔐 w V) (d 𝔐 w V))
    (hb.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 0) x (c 𝔐 (fun j => w j.succ) V) (d 𝔐 (fun j => w j.succ) V))
    (hc.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 1) (w 0) x (d 𝔐 (fun j => w j.succ.succ) V))
    (hd.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 2) (w 1) (w 0) x )
    (h.ren (m := n+4) (l := k) ![3, 2, 1, 0] Fin.elim0))))
def Df.ap5 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Df (n := 5) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2) (v 3) (v 4)) (ha : DfF a) (hb : DfF b) (hc : DfF c) (hd : DfF d) (he : DfF e) :
    Df fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) (e 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ w x V => P 𝔐  x (b 𝔐 w V) (c 𝔐 w V) (d 𝔐 w V) (e 𝔐 w V))
    (hb.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 0) x (c 𝔐 (fun j => w j.succ) V) (d 𝔐 (fun j => w j.succ) V) (e 𝔐 (fun j => w j.succ) V))
    (hc.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 1) (w 0) x (d 𝔐 (fun j => w j.succ.succ) V) (e 𝔐 (fun j => w j.succ.succ) V))
    (hd.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 2) (w 1) (w 0) x (e 𝔐 (fun j => w j.succ.succ.succ) V))
    (he.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 3) (w 2) (w 1) (w 0) x )
    (h.ren (m := n+5) (l := k) ![4, 3, 2, 1, 0] Fin.elim0)))))
def Df.ap6 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Df (n := 6) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) (ha : DfF a) (hb : DfF b) (hc : DfF c) (hd : DfF d) (he : DfF e) (hf : DfF f) :
    Df fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) (e 𝔐 v V) (f 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ w x V => P 𝔐  x (b 𝔐 w V) (c 𝔐 w V) (d 𝔐 w V) (e 𝔐 w V) (f 𝔐 w V))
    (hb.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 0) x (c 𝔐 (fun j => w j.succ) V) (d 𝔐 (fun j => w j.succ) V) (e 𝔐 (fun j => w j.succ) V) (f 𝔐 (fun j => w j.succ) V))
    (hc.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 1) (w 0) x (d 𝔐 (fun j => w j.succ.succ) V) (e 𝔐 (fun j => w j.succ.succ) V) (f 𝔐 (fun j => w j.succ.succ) V))
    (hd.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 2) (w 1) (w 0) x (e 𝔐 (fun j => w j.succ.succ.succ) V) (f 𝔐 (fun j => w j.succ.succ.succ) V))
    (he.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 3) (w 2) (w 1) (w 0) x (f 𝔐 (fun j => w j.succ.succ.succ.succ) V))
    (hf.up.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 4) (w 3) (w 2) (w 1) (w 0) x )
    (h.ren (m := n+6) (l := k) ![5, 4, 3, 2, 1, 0] Fin.elim0))))))
def Df.ap7 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Df (n := 7) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (ha : DfF a) (hb : DfF b) (hc : DfF c) (hd : DfF d) (he : DfF e) (hf : DfF f) (hg : DfF g) :
    Df fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) (e 𝔐 v V) (f 𝔐 v V) (g 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ w x V => P 𝔐  x (b 𝔐 w V) (c 𝔐 w V) (d 𝔐 w V) (e 𝔐 w V) (f 𝔐 w V) (g 𝔐 w V))
    (hb.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 0) x (c 𝔐 (fun j => w j.succ) V) (d 𝔐 (fun j => w j.succ) V) (e 𝔐 (fun j => w j.succ) V) (f 𝔐 (fun j => w j.succ) V) (g 𝔐 (fun j => w j.succ) V))
    (hc.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 1) (w 0) x (d 𝔐 (fun j => w j.succ.succ) V) (e 𝔐 (fun j => w j.succ.succ) V) (f 𝔐 (fun j => w j.succ.succ) V) (g 𝔐 (fun j => w j.succ.succ) V))
    (hd.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 2) (w 1) (w 0) x (e 𝔐 (fun j => w j.succ.succ.succ) V) (f 𝔐 (fun j => w j.succ.succ.succ) V) (g 𝔐 (fun j => w j.succ.succ.succ) V))
    (he.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 3) (w 2) (w 1) (w 0) x (f 𝔐 (fun j => w j.succ.succ.succ.succ) V) (g 𝔐 (fun j => w j.succ.succ.succ.succ) V))
    (hf.up.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 4) (w 3) (w 2) (w 1) (w 0) x (g 𝔐 (fun j => w j.succ.succ.succ.succ.succ) V))
    (hg.up.up.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 5) (w 4) (w 3) (w 2) (w 1) (w 0) x )
    (h.ren (m := n+7) (l := k) ![6, 5, 4, 3, 2, 1, 0] Fin.elim0)))))))

def DfF.app1 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N} (h : DfF (n := 1) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0)) (ha : DfF a) :
    DfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) :=
  ⟨Df.ap2 (P := fun 𝔐 _ y x0 => y = F 𝔐 x0) h.d (.var 0) ha.up⟩
def DfF.app2 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} (h : DfF (n := 2) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1)) (ha : DfF a) (hb : DfF b) :
    DfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) (b 𝔐 v V) :=
  ⟨Df.ap3 (P := fun 𝔐 _ y x0 x1 => y = F 𝔐 x0 x1) h.d (.var 0) ha.up hb.up⟩
def DfF.app3 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (h : DfF (n := 3) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2)) (ha : DfF a) (hb : DfF b) (hc : DfF c) :
    DfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) :=
  ⟨Df.ap4 (P := fun 𝔐 _ y x0 x1 x2 => y = F 𝔐 x0 x1 x2) h.d (.var 0) ha.up hb.up hc.up⟩
def DfF.app4 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (h : DfF (n := 4) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2) (v 3)) (ha : DfF a) (hb : DfF b) (hc : DfF c) (hd : DfF d) :
    DfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) :=
  ⟨Df.ap5 (P := fun 𝔐 _ y x0 x1 x2 x3 => y = F 𝔐 x0 x1 x2 x3) h.d (.var 0) ha.up hb.up hc.up hd.up⟩
def DfF.app5 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (h : DfF (n := 5) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2) (v 3) (v 4)) (ha : DfF a) (hb : DfF b) (hc : DfF c) (hd : DfF d) (he : DfF e) :
    DfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) (e 𝔐 v V) :=
  ⟨Df.ap6 (P := fun 𝔐 _ y x0 x1 x2 x3 x4 => y = F 𝔐 x0 x1 x2 x3 x4) h.d (.var 0) ha.up hb.up hc.up hd.up he.up⟩
def DfF.app6 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (h : DfF (n := 6) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) (ha : DfF a) (hb : DfF b) (hc : DfF c) (hd : DfF d) (he : DfF e) (hf : DfF f) :
    DfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) (e 𝔐 v V) (f 𝔐 v V) :=
  ⟨Df.ap7 (P := fun 𝔐 _ y x0 x1 x2 x3 x4 x5 => y = F 𝔐 x0 x1 x2 x3 x4 x5) h.d (.var 0) ha.up hb.up hc.up hd.up he.up hf.up⟩
end
end

/-! ### Terms, cases -/

section
variable {n k : ℕ} {F G H K : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
namespace DfF
/-- A term of the readable layer. -/
def ofT (t : XTm n) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v (V : Fin k → 𝔐.sets), ev t v = F 𝔐 v V) : DfF F :=
  ⟨.ofX (XTm.var 0 ≐ Syn.up t) fun 𝔐 _ w V => by rw [← e, ← Fin.cons_self_tail w]; exact iff_of_eq (congrArg _ (Syn.ev_up t _))⟩
def add (h : DfF F) (l : DfF G) : DfF fun 𝔐 _ v V => F 𝔐 v V + G 𝔐 v V := .app2 (F := fun _ _ x y => x + y) (.ofT (.var 0 + .var 1) fun _ _ _ _ => rfl) h l
def mul (h : DfF F) (l : DfF G) : DfF fun 𝔐 _ v V => F 𝔐 v V * G 𝔐 v V := .app2 (F := fun _ _ x y => x * y) (.ofT (.var 0 * .var 1) fun _ _ _ _ => rfl) h l
def pair (h : DfF F) (l : DfF G) : DfF fun 𝔐 _ v V => RCA0.pair (F 𝔐 v V) (G 𝔐 v V) := .app2 (F := fun _ _ x y => RCA0.pair x y) (.ofT (xpair (.var 0) (.var 1)) fun _ _ _ _ => rfl) h l
def ent (h : DfF F) (l : DfF G) : DfF fun 𝔐 _ v V => WeakBase.ent (F 𝔐 v V) (G 𝔐 v V) := .app2 (F := fun _ _ x y => WeakBase.ent x y) (.ofT (xent (.var 0) (.var 1)) fun _ _ _ _ => rfl) h l
def fst (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.fst (F 𝔐 v V) := .app1 (F := fun _ _ x => WeakBase.fst x) (.ofT (.fst (.var 0)) fun _ _ _ _ => rfl) h
def snd (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.snd (F 𝔐 v V) := .app1 (F := fun _ _ x => WeakBase.snd x) (.ofT (.snd (.var 0)) fun _ _ _ _ => rfl) h
def len (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.len (F 𝔐 v V) := h.fst
/-- Definition by cases. -/
def ite {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop} {i : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, Decidable (P 𝔐 v V)} (p : Df P) (h : DfF F) (l : DfF G) :
    DfF fun 𝔐 _ v V => @_root_.ite _ (P 𝔐 v V) (i 𝔐 v V) (F 𝔐 v V) (G 𝔐 v V) :=
  ⟨(((p.ren (m := n+1) (l := k) Fin.succ id).and h.d).or ((p.ren (m := n+1) (l := k) Fin.succ id).not.and l.d)).cast fun 𝔐 _ w V => by
    by_cases c : P 𝔐 (fun i => w i.succ) V
    · rw [if_pos c]; exact ⟨fun h => h.elim And.right fun h => absurd c h.1, fun h => .inl ⟨c, h⟩⟩
    · rw [if_neg c]; exact ⟨fun h => h.elim (fun h => absurd h.1 c) And.right, fun h => .inr ⟨c, h⟩⟩⟩
end DfF
namespace Df
def eqF (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => F 𝔐 v V = G 𝔐 v V := .ap2 (P := fun _ _ x y => x = y) (.ofX (XTm.var 0 ≐ XTm.var 1) fun _ _ _ _ => Iff.rfl) h l
def ltF (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => F 𝔐 v V < G 𝔐 v V := .ap2 (P := fun _ _ x y => x < y) (.ofX (XTm.var 0 ≺ XTm.var 1) fun _ _ _ _ => Iff.rfl) h l
def leF (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => F 𝔐 v V ≤ G 𝔐 v V := (ltF l h).not.cast fun _ _ _ _ => not_lt
def mem (h : DfF F) (i : Fin k) : Df fun 𝔐 _ v V => F 𝔐 v V ∈ (V i).1 :=
  h.elim (R := fun 𝔐 _ _ x V => x ∈ (V i).1) (.ofX (XTm.var 0 ε i) fun _ _ _ _ => Iff.rfl)
/-- X is a function of the model. -/
def isFun (i : Fin k) : Df (n := n) fun 𝔐 _ _ V => IsFun (V i).1 :=
  (Df.and (.all (R := fun 𝔐 _ _ x V => ∃ y, RCA0.pair x y ∈ (V i).1) (.ex (R := fun 𝔐 _ v y V => RCA0.pair (v 0) y ∈ (V i).1) (.mem (.pair (.var 1) (.var 0)) i)))
    (.all (R := fun 𝔐 _ _ x V => ∀ y z, RCA0.pair x y ∈ (V i).1 → RCA0.pair x z ∈ (V i).1 → y = z) (.all (R := fun 𝔐 _ v y V => ∀ z, RCA0.pair (v 0) y ∈ (V i).1 → RCA0.pair (v 0) z ∈ (V i).1 → y = z)
      (.all (R := fun 𝔐 _ v z V => RCA0.pair (v 1) (v 0) ∈ (V i).1 → RCA0.pair (v 1) z ∈ (V i).1 → v 0 = z)
        (.imp (.mem (.pair (.var 2) (.var 1)) i) (.imp (.mem (.pair (.var 2) (.var 0)) i) (.eqF (.var 1) (.var 0)))))))).cast
    fun _ _ _ V => ⟨fun h => ⟨(V i).2, h.1, h.2⟩, fun h => ⟨h.total, h.unique⟩⟩
end Df

/-- **The only y with the property R**, 0 if there is none. -/
def DfF.the {R : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → 𝔐.N → (Fin k → 𝔐.sets) → Prop} (u : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V y z, R 𝔐 v y V → R 𝔐 v z V → y = z)
    (h : Df (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V) : DfF fun 𝔐 _ v V => theOne fun y => R 𝔐 v y V :=
  ⟨(h.or ((Df.ex (n := n+1) (R := fun 𝔐 _ w z V => R 𝔐 (fun i => w i.succ) z V) (h.ren (m := n+2) (l := k) (Fin.cons 0 fun i => i.succ.succ) id)).not.and (.eqF (.var 0) .zero))).cast fun 𝔐 _ w V => by
    by_cases c : ∃ z, R 𝔐 (fun i => w i.succ) z V
    · have s : R 𝔐 (fun i => w i.succ) (theOne fun y => R 𝔐 (fun i => w i.succ) y V) V := by rw [theOne, dif_pos c]; exact c.choose_spec
      exact ⟨fun h => h.elim (fun h => u _ _ _ _ _ h s) fun h => absurd c h.1, fun e => .inl (e ▸ s)⟩
    · rw [theOne, dif_neg c]
      exact ⟨fun h => h.elim (fun h => absurd ⟨_, h⟩ c) And.right, fun e => .inr ⟨c, e⟩⟩⟩

/-! ### The value of a set as a function -/

/-- X(c) for a set X that is a function; 0 if there is not exactly one value. -/
def vl {𝔐 : Model.{0}} (X : Set 𝔐.N) (c : 𝔐.N) : 𝔐.N := theOne fun y => RCA0.pair c y ∈ X ∧ ∀ z, RCA0.pair c z ∈ X → z = y
theorem vl_val {𝔐 : Model.{0}} [RCA0 𝔐] {X : Set 𝔐.N} (f : IsFun X) (c : 𝔐.N) : vl X c = f.val c := by
  have h : ∃ y, RCA0.pair c y ∈ X ∧ ∀ z, RCA0.pair c z ∈ X → z = y := ⟨_, f.pair_val c, fun z hz => f.unique _ _ _ hz (f.pair_val c)⟩
  rw [vl, theOne, dif_pos h]; exact (h.choose_spec.2 _ (f.pair_val c)).symm
def DfF.vl (h : DfF F) (i : Fin k) : DfF fun 𝔐 _ v V => vl (V i).1 (F 𝔐 v V) :=
  .the (R := fun 𝔐 _ v y V => RCA0.pair (F 𝔐 v V) y ∈ (V i).1 ∧ ∀ z, RCA0.pair (F 𝔐 v V) z ∈ (V i).1 → z = y) (fun _ _ _ _ _ _ h k => k.2 _ h.1)
    (.and (.mem (.pair h.up (.var 0)) i) (.all (R := fun 𝔐 _ w z V => RCA0.pair (F 𝔐 (fun i => w i.succ) V) z ∈ (V i).1 → z = w 0) (.imp (.mem (.pair h.up.up (.var 0)) i) (.eqF (.var 0) (.var 1)))))
end

/-! ### Sequences of values -/

section
variable {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def Df.isSeq (h : DfF F) : Df fun 𝔐 _ v V => IsSeq (F 𝔐 v V) :=
  .ap1 (P := fun _ _ s => IsSeq s) (.all (R := fun 𝔐 _ v t _ => t < v 0 → ¬ (len t = len (v 0) ∧ ∀ i, i < len (v 0) → ent t i = ent (v 0) i)) (.imp (.ltF (.var 0) (.var 1)) (.not (.and (.eqF (.len (.var 0)) (.len (.var 1)))
    (.all (R := fun 𝔐 _ v i _ => i < len (v 1) → ent (v 0) i = ent (v 1) i) (.imp (.ltF (.var 0) (.len (.var 2))) (.eqF (.ent (.var 1) (.var 0)) (.ent (.var 2) (.var 0))))))))) h
/-- **The sequence g 0, …, g (B-1).** -/
def DfF.mkS (h : DfF F) {g : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N → 𝔐.N} (hg : DfF (n := n+1) (k := k) fun 𝔐 _ w V => g 𝔐 (fun i => w i.succ) V (w 0)) :
    DfF fun 𝔐 _ v V => WeakBase.mkS (F 𝔐 v V) (g 𝔐 v V) :=
  .the (R := fun 𝔐 _ v s V => IsSeq s ∧ WeakBase.len s = F 𝔐 v V ∧ ∀ i, i < F 𝔐 v V → WeakBase.ent s i = g 𝔐 v V i)
    (fun _ _ _ _ _ _ h k => seq_ext h.1 k.1 (h.2.1.trans k.2.1.symm) fun i hi => (h.2.2 i (h.2.1 ▸ hi)).trans (k.2.2 i (h.2.1 ▸ hi)).symm)
    (.and (.isSeq (.var 0)) (.and (.eqF (.len (.var 0)) h.up) (.all (R := fun 𝔐 _ w i V => i < F 𝔐 (fun j => w j.succ) V → WeakBase.ent (w 0) i = g 𝔐 (fun j => w j.succ) V i)
      (.imp (.ltF (.var 0) h.up.up) (.eqF (.ent (.var 1) (.var 0)) ⟨hg.d.ren (m := n+3) (l := k) (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ)) id⟩)))))
end

/-! ### More functions -/

section
variable {n k : ℕ} {F G H K : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def Df.neF (h : DfF F) (l : DfF G) : Df fun 𝔐 _ v V => F 𝔐 v V ≠ G 𝔐 v V := (Df.eqF h l).not
namespace DfF
def pd (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.pd (F 𝔐 v V) :=
  .app1 (F := fun _ _ x => WeakBase.pd x) ⟨(Df.or (.eqF (.var 1) (.add (.var 0) .one)) (.and (.eqF (.var 1) .zero) (.eqF (.var 0) .zero))).cast fun 𝔐 _ w _ => by
    change _ ↔ w 0 = WeakBase.pd (w 1)
    rcases RCA0.zero_or_succ (w 1) with e | ⟨y, e⟩
    · rw [e, pd_zero]; exact ⟨fun h => h.elim (fun h => absurd h.symm (RCA0.succ_ne_zero _)) And.right, fun h => .inr ⟨rfl, h⟩⟩
    · rw [e, pd_succ]; exact ⟨fun h => h.elim (fun h => (RCA0.succ_inj _ _ h).symm) fun h => absurd h.1 (RCA0.succ_ne_zero _), fun h => .inl (by rw [h])⟩⟩ h
def cons (h : DfF F) (l : DfF G) : DfF fun 𝔐 _ v V => WeakBase.cons (F 𝔐 v V) (G 𝔐 v V) := (h.pair l).add .one
def hd (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.hd (F 𝔐 v V) := h.pd.fst
def tl (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.tl (F 𝔐 v V) := h.pd.snd
def atom (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.atom (F 𝔐 v V) := .cons .zero h
def node (h : DfF F) (l : DfF G) (a : DfF H) (b : DfF K) : DfF fun 𝔐 _ v V => WeakBase.node (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) (K 𝔐 v V) := .cons (h.add .one) (.cons l (.cons a b))
def lb (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.lb (F 𝔐 v V) := h.hd.pd
def t1 (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.t1 (F 𝔐 v V) := h.tl.hd
def t2 (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.t2 (F 𝔐 v V) := h.tl.tl.hd
def t3 (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.t3 (F 𝔐 v V) := h.tl.tl.tl
def op (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.op (F 𝔐 v V) := h.hd.hd
def xp (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.xp (F 𝔐 v V) := h.hd.tl
def ato (h : DfF F) : DfF fun 𝔐 _ v V => WeakBase.ato (F 𝔐 v V) := h.op.pd
def mv (h : DfF F) (l : DfF G) (a : DfF H) (b : DfF K) : DfF fun 𝔐 _ v V => WeakBase.mv (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) (K 𝔐 v V) := .cons h (.cons l (.cons a b))
def tm (h : DfF F) (l : DfF G) (a : DfF H) : DfF fun 𝔐 _ v V => WeakBase.tm (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .cons (.cons h l) a
end DfF
end

/-! ### Functions with the values <, ≡, > -/

section
variable {n k : ℕ} {A B C D : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Ordering} {F G H : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def Df.prop (p : Prop) [Decidable p] : Df (n := n) (k := k) fun _ _ _ _ => p := if h : p then .cast .tru fun _ _ _ _ => iff_of_true trivial h else .cast (.not .tru) fun _ _ _ _ => iff_of_false (fun k => k trivial) h
namespace DfO
def const (r : Ordering) : DfO (n := n) (k := k) fun _ _ _ _ => r := ⟨fun s => .prop (r = s)⟩
def sel (h : DfO A) (a : DfO B) (b : DfO C) (c : DfO D) : DfO fun 𝔐 _ v V => WeakBase.sel (A 𝔐 v V) (B 𝔐 v V) (C 𝔐 v V) (D 𝔐 v V) :=
  ⟨fun r => (((h.d .lt).and (a.d r)).or (((h.d .eq).and (b.d r)).or ((h.d .gt).and (c.d r)))).cast fun 𝔐 _ v V => by cases A 𝔐 v V <;> simp⟩
def swap (h : DfO A) : DfO fun 𝔐 _ v V => (A 𝔐 v V).swap := ⟨fun r => ((h.sel (.const .gt) (.const .eq) (.const .lt)).d r).cast fun 𝔐 _ v V => by cases A 𝔐 v V <;> simp⟩
def ite {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop} {i : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, Decidable (P 𝔐 v V)} (p : Df P) (h : DfO A) (l : DfO B) :
    DfO fun 𝔐 _ v V => @_root_.ite _ (P 𝔐 v V) (i 𝔐 v V) (A 𝔐 v V) (B 𝔐 v V) :=
  ⟨fun r => ((p.and (h.d r)).or (p.not.and (l.d r))).cast fun 𝔐 _ v V => by by_cases c : P 𝔐 v V <;> simp [c]⟩
def ofnum (h : DfF F) : DfO fun 𝔐 _ v V => WeakBase.ofnum (F 𝔐 v V) := .ite (.eqF h .zero) (.const _) (.ite (.eqF h .one) (.const _) (.const _))
/-- From the value as a number. -/
def ofF (h : DfF fun 𝔐 _ v V => (WeakBase.onum (A 𝔐 v V) : 𝔐.N)) : DfO A := ⟨fun r => ((ofnum h).d r).cast fun _ _ _ _ => by rw [ofnum_onum]⟩
def app2 {A : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → Ordering} (h : DfO (n := 2) (k := 0) fun 𝔐 _ v _ => A 𝔐 (v 0) (v 1)) (ha : DfF F) (hb : DfF G) : DfO fun 𝔐 _ v V => A 𝔐 (F 𝔐 v V) (G 𝔐 v V) :=
  ⟨fun r => .ap2 (P := fun 𝔐 _ x y => A 𝔐 x y = r) (h.d r) ha hb⟩
end DfO
def Df.eqO (h : DfO A) (l : DfO B) : Df fun 𝔐 _ v V => A 𝔐 v V = B 𝔐 v V :=
  (((h.d .lt).and (l.d .lt)).or (((h.d .eq).and (l.d .eq)).or ((h.d .gt).and (l.d .gt)))).cast fun 𝔐 _ v V => by cases A 𝔐 v V <;> cases B 𝔐 v V <;> simp
/-- Cases on the value of a comparison, for numbers. -/
def DfF.sel (h : DfO A) (a : DfF F) (b : DfF G) (c : DfF H) : DfF fun 𝔐 _ v V => WeakBase.sel (A 𝔐 v V) (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) :=
  (DfF.ite (P := fun 𝔐 _ v V => A 𝔐 v V = .lt) (i := fun _ _ _ _ => inferInstance) (h.d .lt) a (.ite (P := fun 𝔐 _ v V => A 𝔐 v V = .eq) (i := fun _ _ _ _ => inferInstance) (h.d .eq) b c)).cast
    fun 𝔐 _ v V => by cases A 𝔐 v V <;> simp
def DfF.onum (h : DfO A) : DfF fun 𝔐 _ v V => (WeakBase.onum (A 𝔐 v V) : 𝔐.N) := .sel h .zero .one (.add .one .one)
end

/-- X(p, x) and X(p, q, x). -/
def vl2 {𝔐 : Model.{0}} [RCA0 𝔐] (X : Set 𝔐.N) (p x : 𝔐.N) : 𝔐.N := vl X (RCA0.pair p x)
def vl3 {𝔐 : Model.{0}} [RCA0 𝔐] (X : Set 𝔐.N) (p q x : 𝔐.N) : 𝔐.N := vl X (RCA0.pair p (RCA0.pair q x))
section
variable {n k : ℕ} {F G H : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def DfF.vl2 (h : DfF F) (l : DfF G) (i : Fin k) : DfF fun 𝔐 _ v V => Uni.vl2 (V i).1 (F 𝔐 v V) (G 𝔐 v V) := .vl (.pair h l) i
def DfF.vl3 (h : DfF F) (l : DfF G) (m : DfF H) (i : Fin k) : DfF fun 𝔐 _ v V => Uni.vl3 (V i).1 (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .vl (.pair h (.pair l m)) i
end

/-- **The formula for a relation or a function that is built from known ones.** The rules for new functions are given as arguments, as `[h.app2]` for `h : DfF fun 𝔐 _ v _ => F (v 0) (v 1)`. -/
syntax "dff" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| dff) => `(tactic| dff [])
  | `(tactic| dff [$ts,*]) => do
    let alts ← ts.getElems.mapM fun t => `(tactic| apply $t)
    `(tactic| repeat' first
      | assumption
      | exact DfF.var _
      | exact DfF.zero
      | exact DfF.one
      | exact DfO.const _
      $[| $alts:tactic]*
      | apply DfF.vl3
      | apply DfF.vl2
      | apply DfF.vl
      | apply DfF.node
      | apply DfF.atom
      | apply DfF.lb
      | apply DfF.t1
      | apply DfF.t2
      | apply DfF.t3
      | apply DfF.mv
      | apply DfF.tm
      | apply DfF.op
      | apply DfF.xp
      | apply DfF.ato
      | apply DfF.cons
      | apply DfF.hd
      | apply DfF.tl
      | apply DfF.pd
      | apply DfF.pair
      | apply DfF.add
      | apply DfF.mul
      | apply DfF.ite
      | apply DfF.sel
      | apply DfF.onum
      | apply DfO.ite
      | apply DfO.sel
      | apply DfO.swap
      | apply DfO.ofnum
      | apply Df.eqF
      | apply Df.neF
      | apply Df.ltF
      | apply Df.leF
      | apply Df.eqO
      | apply Df.and
      | apply Df.or
      | apply Df.iff
      | apply Df.not
      | apply Df.imp
      | apply Df.mem
      | apply Df.isFun
      | apply Df.isSeq
      | apply DfF.ent
      | apply DfF.len
      | apply DfF.fst
      | apply DfF.snd
      | apply DfF.mkS
      | apply Df.all
      | apply Df.ex)

/-! ### Recursion -/

/-- **A relation given by its clauses.** T uses the relation only at arguments of smaller size μ. -/
def Df.rec1 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → Prop) → 𝔐.N → Prop)
    (h : Df (n := 1) (k := 1) fun 𝔐 _ v V => T 𝔐 (fun x => x ∈ (V 0).1) (v 0))
    (μ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N) (hμ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 1 → 𝔐.N => μ 𝔐 (v 0))
    (sig : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P 𝔐 (v 0)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] x, P 𝔐 x ↔ T 𝔐 (P 𝔐) x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] R R' x, (∀ y, μ 𝔐 y < μ 𝔐 x → (R y ↔ R' y)) → (T 𝔐 R x ↔ T 𝔐 R' x)) :
    Df (n := 1) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) :=
  (Df.exS (n := 1) (k := 0) (R := fun 𝔐 _ v X _ => (∀ x, x ∈ X.1 ↔ T 𝔐 (fun y => y ∈ X.1) x) ∧ v 0 ∈ X.1)
    (.and (.all (R := fun 𝔐 _ _ x V => x ∈ (V 0).1 ↔ T 𝔐 (fun y => y ∈ (V 0).1) x) (.iff (.mem (.var 0) 0) (h.ren (m := 2) (l := 1) ![0] id))) (.mem (.var 0) 0))).cast fun 𝔐 _ v _ => by
    have s := sig 𝔐
    have m := hμ 𝔐
    constructor
    · rintro ⟨X, hX, hv⟩
      have hS := X.2
      have key : ∀ k x, μ 𝔐 x = k → (x ∈ X.1 ↔ P 𝔐 x) := by
        refine strong2 (R := fun k x => μ 𝔐 x = k → (x ∈ X.1 ↔ P 𝔐 x)) (by rdd [m.app1, s.ap1]) ?_
        rintro k ih x rfl
        rw [hX, cl]; exact loc 𝔐 _ _ x fun y hy => ih _ hy y rfl
      exact (key _ _ rfl).mp hv
    · exact fun h => ⟨⟨{x | P 𝔐 x}, set0 s⟩, cl 𝔐, h⟩

/-- The same with two arguments. -/
def Df.rec2 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → Prop} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → Prop) → 𝔐.N → 𝔐.N → Prop)
    (h : Df (n := 2) (k := 1) fun 𝔐 _ v V => T 𝔐 (fun x y => RCA0.pair x y ∈ (V 0).1) (v 0) (v 1))
    (μ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N) (hμ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => μ 𝔐 (v 0) (v 1))
    (sig : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 2 → 𝔐.N => P 𝔐 (v 0) (v 1)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] x y, P 𝔐 x y ↔ T 𝔐 (P 𝔐) x y)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] R R' x y, (∀ x' y', μ 𝔐 x' y' < μ 𝔐 x y → (R x' y' ↔ R' x' y')) → (T 𝔐 R x y ↔ T 𝔐 R' x y)) :
    Df (n := 2) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) :=
  (Df.ap1 (P := fun 𝔐 _ c => P 𝔐 (fst c) (snd c)) (.rec1 (fun 𝔐 _ R c => T 𝔐 (fun x y => R (RCA0.pair x y)) (fst c) (snd c))
      ((Df.ex (n := 1) (k := 1) (R := fun 𝔐 _ v x V => ∃ y, (x = fst (v 0) ∧ y = snd (v 0)) ∧ T 𝔐 (fun x y => RCA0.pair x y ∈ (V 0).1) x y)
        (.ex (n := 2) (k := 1) (R := fun 𝔐 _ w y V => (w 0 = fst (w 1) ∧ y = snd (w 1)) ∧ T 𝔐 (fun x y => RCA0.pair x y ∈ (V 0).1) (w 0) y)
          (.and (.and (.eqF (.var 1) (.fst (.var 2))) (.eqF (.var 0) (.snd (.var 2)))) (h.ren (m := 3) (l := 1) ![1, 0] id)))).cast fun _ _ _ _ => ⟨fun ⟨_, _, ⟨e, f⟩, t⟩ => by subst e f; exact t, fun t => ⟨_, _, ⟨rfl, rfl⟩, t⟩⟩)
      (fun 𝔐 _ c => μ 𝔐 (fst c) (snd c)) (fun 𝔐 _ => by have := hμ 𝔐; rdd [this.app2]) (fun 𝔐 _ => by have := sig 𝔐; rdd [this.ap2])
      (fun 𝔐 _ c => (cl 𝔐 _ _).trans (iff_of_eq (by simp only [fst_pair, snd_pair])))
      (fun 𝔐 _ R R' c l => loc 𝔐 _ _ _ _ fun x' y' k => l _ (by rwa [fst_pair, snd_pair]))) (.pair (.var 0) (.var 1))).cast fun _ _ _ _ => by rw [fst_pair, snd_pair]

/-- **A function given by its clauses.** T uses the function only at arguments of smaller size μ. -/
def DfF.rec1 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N)
    (h : DfF (n := 1) (k := 1) fun 𝔐 _ v V => T 𝔐 (Uni.vl (V 0).1) (v 0))
    (μ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N) (hμ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 1 → 𝔐.N => μ 𝔐 (v 0))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 1 → 𝔐.N => F 𝔐 (v 0)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] x, F 𝔐 x = T 𝔐 (F 𝔐) x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' x, (∀ y, μ 𝔐 y < μ 𝔐 x → G y = G' y) → T 𝔐 G x = T 𝔐 G' x) :
    DfF (n := 1) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) :=
  ⟨(Df.exS (n := 2) (k := 0) (R := fun 𝔐 _ v X _ => IsFun X.1 ∧ (∀ x, Uni.vl X.1 x = T 𝔐 (Uni.vl X.1) x) ∧ v 0 = Uni.vl X.1 (v 1))
    (.and (.isFun 0) (.and (.all (R := fun 𝔐 _ _ x V => Uni.vl (V 0).1 x = T 𝔐 (Uni.vl (V 0).1) x) (.eqF (.vl (.var 0) 0) ⟨h.d.ren (m := 4) (l := 1) ![0, 1] id⟩)) (.eqF (.var 0) (.vl (.var 1) 0))))).cast fun 𝔐 _ v _ => by
    have s := fn 𝔐
    have m := hμ 𝔐
    constructor
    · rintro ⟨X, f, hX, hv⟩
      have s' : Fn fun v : Fin 1 → 𝔐.N => Uni.vl X.1 (v 0) := ⟨(IsFun.graph f (.var 1) (.var 0)).of_iff fun _ => by rw [vl_val f]; exact eq_comm⟩
      have key : ∀ k x, μ 𝔐 x = k → Uni.vl X.1 x = F 𝔐 x := by
        refine strong2 (R := fun k x => μ 𝔐 x = k → Uni.vl X.1 x = F 𝔐 x) (by rdd [m.app1, s.app1, s'.app1]) ?_
        rintro k ih x rfl
        rw [hX, cl]; exact loc 𝔐 _ _ x fun y hy => ih _ hy y rfl
      exact hv.trans (key _ _ rfl)
    · intro h
      have f : IsFun (relSet fun x y : 𝔐.N => y = F 𝔐 x) := ⟨relSet_mem (by rdd [s.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
      have g : Uni.vl (relSet fun x y : 𝔐.N => y = F 𝔐 x) = F 𝔐 := funext fun x => (vl_val f x).trans (mem_relSet (R := fun x y => y = F 𝔐 x).mp (f.pair_val x))
      exact ⟨⟨_, f.mem⟩, f, fun x => by rw [g]; exact cl 𝔐 x, by rw [g]; exact h⟩⟩

/-- The same with two arguments. -/
def DfF.rec2 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N → 𝔐.N)
    (h : DfF (n := 2) (k := 1) fun 𝔐 _ v V => T 𝔐 (Uni.vl2 (V 0).1) (v 0) (v 1))
    (μ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N) (hμ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => μ 𝔐 (v 0) (v 1))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => F 𝔐 (v 0) (v 1)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p x, F 𝔐 p x = T 𝔐 (F 𝔐) p x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' p x, (∀ q y, μ 𝔐 q y < μ 𝔐 p x → G q y = G' q y) → T 𝔐 G p x = T 𝔐 G' p x) :
    DfF (n := 2) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) :=
  (DfF.app1 (F := fun 𝔐 _ c => F 𝔐 (WeakBase.fst c) (WeakBase.snd c)) (.rec1 (fun 𝔐 _ G c => T 𝔐 (fun x y => G (RCA0.pair x y)) (WeakBase.fst c) (WeakBase.snd c))
      ⟨(Df.ex (n := 2) (k := 1) (R := fun 𝔐 _ v x V => ∃ y, (x = WeakBase.fst (v 1) ∧ y = WeakBase.snd (v 1)) ∧ v 0 = T 𝔐 (Uni.vl2 (V 0).1) x y)
        (.ex (n := 3) (k := 1) (R := fun 𝔐 _ w y V => (w 0 = WeakBase.fst (w 2) ∧ y = WeakBase.snd (w 2)) ∧ w 1 = T 𝔐 (Uni.vl2 (V 0).1) (w 0) y)
          (.and (.and (.eqF (.var 1) (.fst (.var 3))) (.eqF (.var 0) (.snd (.var 3)))) (h.d.ren (m := 4) (l := 1) ![2, 1, 0] id)))).cast fun _ _ _ _ => ⟨fun ⟨_, _, ⟨e, f⟩, t⟩ => by subst e f; exact t, fun t => ⟨_, _, ⟨rfl, rfl⟩, t⟩⟩⟩
      (fun 𝔐 _ c => μ 𝔐 (WeakBase.fst c) (WeakBase.snd c)) (fun 𝔐 _ => by have := hμ 𝔐; rdd [this.app2]) (fun 𝔐 _ => by have := fn 𝔐; rdd [this.app2])
      (fun 𝔐 _ c => (cl 𝔐 _ _).trans (by simp only [fst_pair, snd_pair]))
      (fun 𝔐 _ G G' c l => loc 𝔐 _ _ _ _ fun x' y' k => l _ (by rwa [fst_pair, snd_pair]))) (.pair (.var 0) (.var 1))).cast fun _ _ _ _ => by rw [fst_pair, snd_pair]

/-- The same with three arguments. -/
def DfF.rec3 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N)
    (h : DfF (n := 3) (k := 1) fun 𝔐 _ v V => T 𝔐 (Uni.vl3 (V 0).1) (v 0) (v 1) (v 2))
    (μ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N) (hμ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 3 → 𝔐.N => μ 𝔐 (v 0) (v 1) (v 2))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 3 → 𝔐.N => F 𝔐 (v 0) (v 1) (v 2)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p q x, F 𝔐 p q x = T 𝔐 (F 𝔐) p q x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' p q x, (∀ p' q' y, μ 𝔐 p' q' y < μ 𝔐 p q x → G p' q' y = G' p' q' y) → T 𝔐 G p q x = T 𝔐 G' p q x) :
    DfF (n := 3) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2) :=
  (DfF.app2 (F := fun 𝔐 _ p c => F 𝔐 p (WeakBase.fst c) (WeakBase.snd c)) (.rec2 (F := fun 𝔐 _ p c => F 𝔐 p (WeakBase.fst c) (WeakBase.snd c)) (fun 𝔐 _ G p c => T 𝔐 (fun p x y => G p (RCA0.pair x y)) p (WeakBase.fst c) (WeakBase.snd c))
      ⟨(Df.ex (n := 3) (k := 1) (R := fun 𝔐 _ v x V => ∃ y, (x = WeakBase.fst (v 2) ∧ y = WeakBase.snd (v 2)) ∧ v 0 = T 𝔐 (Uni.vl3 (V 0).1) (v 1) x y)
        (.ex (n := 4) (k := 1) (R := fun 𝔐 _ w y V => (w 0 = WeakBase.fst (w 3) ∧ y = WeakBase.snd (w 3)) ∧ w 1 = T 𝔐 (Uni.vl3 (V 0).1) (w 2) (w 0) y)
          (.and (.and (.eqF (.var 1) (.fst (.var 4))) (.eqF (.var 0) (.snd (.var 4)))) (h.d.ren (m := 5) (l := 1) ![2, 3, 1, 0] id)))).cast fun _ _ _ _ => ⟨fun ⟨_, _, ⟨e, f⟩, t⟩ => by subst e f; exact t, fun t => ⟨_, _, ⟨rfl, rfl⟩, t⟩⟩⟩
      (fun 𝔐 _ p c => μ 𝔐 p (WeakBase.fst c) (WeakBase.snd c)) (fun 𝔐 _ => Fn.app3 (F := μ 𝔐) (hμ 𝔐) (.var 0) (by rdd) (by rdd)) (fun 𝔐 _ => Fn.app3 (F := F 𝔐) (fn 𝔐) (.var 0) (by rdd) (by rdd))
      (fun 𝔐 _ p c => by have e := cl 𝔐 p (WeakBase.fst c) (WeakBase.snd c); simpa only [fst_pair, snd_pair] using e)
      (fun 𝔐 _ G G' p c l => loc 𝔐 _ _ _ _ _ fun p' x' y' k => l _ _ (by rwa [fst_pair, snd_pair]))) (.var 0) (.pair (.var 1) (.var 2))).cast fun _ _ _ _ => by rw [fst_pair, snd_pair]

/-- **The usual case**: F p x is computed from values F p' y with y < x and any p'. -/
def DfF.recp {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N → 𝔐.N)
    (h : DfF (n := 2) (k := 1) fun 𝔐 _ v V => T 𝔐 (Uni.vl2 (V 0).1) (v 0) (v 1))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => F 𝔐 (v 0) (v 1)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p x, F 𝔐 p x = T 𝔐 (F 𝔐) p x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' p x, (∀ q y, y < x → G q y = G' q y) → T 𝔐 G p x = T 𝔐 G' p x) :
    DfF (n := 2) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) :=
  .rec2 T h (fun _ _ _ x => x) (fun _ _ => .var 1) fn cl loc
end
end LogicUnity.CrossRepo.WeakBase.Uni
