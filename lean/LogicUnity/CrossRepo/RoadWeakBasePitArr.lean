import LogicUnity.CrossRepo.RoadWeakBaseFnfArr

/-!
# WEAK BASE: decidable relations, one bounded formula for all models of RCA₀

* **`Sg P`**: a formula θ with bounded quantifiers only (`Bdd`) such that, in every model of RCA₀, P(v) iff ∃x θ(x, v). `Pf P`: such formulas for P and for ¬P. `PfF F`: the same for the graph of a function; a formula for the graph is enough (`PfF.ofSg`).
* The rules have the names and the form of those of `Af`, `AfF`, `AfO` in `RoadWeakBaseFnfArr`, and so have the tactics `pff`, `pfr`; so definitions are carried over by a change of names. The differences: there is no rule for unbounded quantifiers, but `Pf.ball`, `Pf.bex` for ∀x < F(v), ∃x < F(v) (by bounding); and in the rules for recursion
  the size μ and the bound B are given by `PfF`.
* **`PfF.rec1`**: a function given by its clause F x = T F x, where T uses F only at y with μ(y) < μ(x), y < B(x). The formula says: there is a table s with an entry at x such that each entry satisfies its clause in s itself, and with an entry at z there are entries at all y < B(z) with μ(y) < μ(z).

If k = 0, the formulas have no set variable, since `Bdd` admits "t ∈ X" only for a free set variable X.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fnf
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-- **P is ∃x θ with θ bounded, one θ for all models of RCA₀.** -/
structure Sg {n k : ℕ} (P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop) where
  θ : Fml Tm (n+1) k
  b : Bdd θ
  sat : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets), P 𝔐 v V ↔ ∃ x, Sat θ (cns x v) V
/-- **P and ¬P are of this form.** -/
structure Pf {n k : ℕ} (P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop) where
  pos : Sg P
  neg : Sg fun 𝔐 _ v V => ¬ P 𝔐 v V
/-- The same for the graph of F. The value is the variable number 0. -/
structure PfF {n k : ℕ} (F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N) where
  d : Pf (n := n+1) (k := k) fun 𝔐 _ w V => w 0 = F 𝔐 (fun i => w i.succ) V
/-- The same for functions with the values <, ≡, >. -/
structure PfO {n k : ℕ} (F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Ordering) where
  d : ∀ r, Pf (n := n) (k := k) fun 𝔐 _ v V => F 𝔐 v V = r

section
variable {n k m l : ℕ}

namespace Sg
variable {P Q : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop}
/-- "∃x < t, φ", as ¬∀x < t ¬φ. -/
def bx (t : Tm n) (φ : Fml Tm (n+1) k) : Fml Tm n k := ∼(Fml.ball t ∼φ)
theorem bdd_bx (t : Tm n) {φ : Fml Tm (n+1) k} (h : Bdd φ) : Bdd (bx t φ) := .not (.ball t (.not h))
theorem sat_bx {𝔐 : Model.{0}} {t : Tm n} {φ : Fml Tm (n+1) k} {v : Fin n → 𝔐.N} {V : Fin k → 𝔐.sets} : Sat (bx t φ) v V ↔ ∃ x, x < ev t v ∧ Sat φ (cns x v) V := by
  simp only [bx, sat_not, sat_ball]; push Not; rfl
/-- A renaming of the variables. -/
def rn (φ : Fml Tm m k) (σ : Fin m → Fin n) (τ : Fin k → Fin l) : Fml Tm n l := φ.sub (fun i => .var (σ i)) τ
theorem sat_rn {𝔐 : Model.{0}} {φ : Fml Tm m k} {σ : Fin m → Fin n} {τ : Fin k → Fin l} {v : Fin n → 𝔐.N} {V : Fin l → 𝔐.sets} : Sat (rn φ σ τ) v V ↔ Sat φ (fun i => v (σ i)) fun i => V (τ i) := sat_sub _ _ _ _ _
theorem bdd_rn {φ : Fml Tm m k} (h : Bdd φ) (σ : Fin m → Fin n) (τ : Fin k → Fin l) : Bdd (rn φ σ τ) := h.sub _ _

def cast (h : Sg P) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, P 𝔐 v V ↔ Q 𝔐 v V) : Sg Q := ⟨h.θ, h.b, fun 𝔐 _ v V => (e 𝔐 v V).symm.trans (h.sat 𝔐 v V)⟩
/-- A bounded formula. -/
def ofB (φ : Fml Tm n k) (b : Bdd φ) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, Sat φ v V ↔ P 𝔐 v V) : Sg P :=
  ⟨rn φ Fin.succ id, bdd_rn b _ _, fun 𝔐 _ v V => by simp only [sat_rn]; exact (e 𝔐 v V).symm.trans ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩⟩
def ren (h : Sg P) (σ : Fin n → Fin m) (τ : Fin k → Fin l) : Sg (n := m) (k := l) fun 𝔐 _ v V => P 𝔐 (fun i => v (σ i)) fun i => V (τ i) :=
  ⟨rn h.θ (Fin.cons 0 fun i => (σ i).succ) τ, bdd_rn h.b _ _, fun 𝔐 _ v V => (h.sat 𝔐 _ _).trans (exists_congr fun x => by
    rw [sat_rn]; exact iff_of_eq (congrArg (Sat h.θ · _) (funext fun i => Fin.cases rfl (fun _ => rfl) i)))⟩
def and (h : Sg P) (g : Sg Q) : Sg fun 𝔐 _ v V => P 𝔐 v V ∧ Q 𝔐 v V :=
  ⟨bx (.var 0) (rn h.θ (Fin.cons 0 fun i => i.succ.succ) id) ⋏ bx (.var 0) (rn g.θ (Fin.cons 0 fun i => i.succ.succ) id), .and (bdd_bx _ (bdd_rn h.b _ _)) (bdd_bx _ (bdd_rn g.b _ _)), fun 𝔐 _ v V => by
    have e (θ : Fml Tm (n+1) k) (x w : 𝔐.N) : Sat (rn θ (Fin.cons 0 fun i => i.succ.succ) id) (cns x (cns w v)) V ↔ Sat θ (cns x v) V := by
      rw [sat_rn]; exact iff_of_eq (congrArg (Sat θ · _) (funext fun i => Fin.cases rfl (fun _ => rfl) i))
    simp only [sat_and, sat_bx, e, h.sat, g.sat]
    constructor
    · rintro ⟨⟨a, ha⟩, b, hb⟩
      exact ⟨a + b + 1, ⟨a, (lt_succ_le _ _).mpr le_self_add, ha⟩, b, (lt_succ_le _ _).mpr le_add_self, hb⟩
    · rintro ⟨w, ⟨a, -, ha⟩, b, -, hb⟩; exact ⟨⟨a, ha⟩, b, hb⟩⟩
def or (h : Sg P) (g : Sg Q) : Sg fun 𝔐 _ v V => P 𝔐 v V ∨ Q 𝔐 v V :=
  ⟨h.θ ⋎ g.θ, .not (.and (.not h.b) (.not g.b)), fun 𝔐 _ v V => by simp only [sat_or, h.sat, g.sat, exists_or]⟩
section
variable {R : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → 𝔐.N → (Fin k → 𝔐.sets) → Prop} (h : Sg (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V)
include h
/-- Two quantifiers ∃ are joined. -/
def ex : Sg fun 𝔐 _ v V => ∃ x, R 𝔐 v x V :=
  ⟨bx (.var 0) (bx (.var 1) (rn h.θ (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ)) id)), bdd_bx _ (bdd_bx _ (bdd_rn h.b _ _)), fun 𝔐 _ v V => by
    have e (z x w : 𝔐.N) : Sat (rn h.θ (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ)) id) (cns z (cns x (cns w v))) V ↔ Sat h.θ (cns z (cns x v)) V := by
      rw [sat_rn]; exact iff_of_eq (congrArg (Sat h.θ · _) (funext fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) i))
    have s (x : 𝔐.N) : R 𝔐 v x V ↔ ∃ z, Sat h.θ (cns z (cns x v)) V := h.sat 𝔐 (cns x v) V
    simp only [sat_bx, e, s]
    constructor
    · rintro ⟨x, z, H⟩
      exact ⟨x + z + 1, x, (lt_succ_le _ _).mpr le_self_add, z, (lt_succ_le _ _).mpr le_add_self, H⟩
    · rintro ⟨w, x, -, z, -, H⟩; exact ⟨x, z, H⟩⟩
/-- ∀x < v i, by bounding. -/
def ball (i : Fin n) : Sg fun 𝔐 _ v V => ∀ x, x < v i → R 𝔐 v x V :=
  ⟨Fml.ball (.var i.succ) (bx (.var 1) (rn h.θ (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ)) id)), .ball _ (bdd_bx _ (bdd_rn h.b _ _)), fun 𝔐 _ v V => by
    have e (z x w : 𝔐.N) : Sat (rn h.θ (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ)) id) (cns z (cns x (cns w v))) V ↔ Sat h.θ (cns z (cns x v)) V := by
      rw [sat_rn]; exact iff_of_eq (congrArg (Sat h.θ · _) (funext fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) i))
    have s (x : 𝔐.N) : R 𝔐 v x V ↔ ∃ z, Sat h.θ (cns z (cns x v)) V := h.sat 𝔐 (cns x v) V
    simp only [sat_ball, sat_bx, e, s]
    constructor
    · intro H
      refine bounding (R := fun x z => Sat h.θ (cns z (cns x v)) V) (Sig0.sig1 ?_) (v i) H
      refine ((h.b.sig0 V).subst (σ := Fin.cons (fun w : Fin 2 → 𝔐.N => w 0) (Fin.cons (fun w => w 1) fun i _ => v i)) fun i => ?_).of_iff fun w => ?_
      · exact Fin.cases (.var 0) (fun i => Fin.cases (.var 1) (fun _ => .const _) i) i
      · exact iff_of_eq (congrArg (Sat h.θ · _) (funext fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) i))
    · rintro ⟨w, H⟩ x hx
      obtain ⟨z, -, hz⟩ := H x hx
      exact ⟨z, hz⟩⟩
end
end Sg

namespace Pf
variable {P Q : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop}
def cast (h : Pf P) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, P 𝔐 v V ↔ Q 𝔐 v V) : Pf Q := ⟨h.pos.cast e, h.neg.cast fun 𝔐 _ v V => not_congr (e 𝔐 v V)⟩
def ofB (φ : Fml Tm n k) (b : Bdd φ) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, Sat φ v V ↔ P 𝔐 v V) : Pf P := ⟨.ofB φ b e, .ofB (∼φ) (.not b) fun 𝔐 _ v V => not_congr (e 𝔐 v V)⟩
def not (h : Pf P) : Pf fun 𝔐 _ v V => ¬ P 𝔐 v V := ⟨h.neg, h.pos.cast fun _ _ _ _ => not_not.symm⟩
def and (h : Pf P) (g : Pf Q) : Pf fun 𝔐 _ v V => P 𝔐 v V ∧ Q 𝔐 v V := ⟨h.pos.and g.pos, (h.neg.or g.neg).cast fun _ _ _ _ => not_and_or.symm⟩
def or (h : Pf P) (g : Pf Q) : Pf fun 𝔐 _ v V => P 𝔐 v V ∨ Q 𝔐 v V := ⟨h.pos.or g.pos, (h.neg.and g.neg).cast fun _ _ _ _ => not_or.symm⟩
def imp (h : Pf P) (g : Pf Q) : Pf fun 𝔐 _ v V => P 𝔐 v V → Q 𝔐 v V := (h.not.or g).cast fun _ _ _ _ => imp_iff_not_or.symm
def iff (h : Pf P) (g : Pf Q) : Pf fun 𝔐 _ v V => P 𝔐 v V ↔ Q 𝔐 v V := ((h.imp g).and (g.imp h)).cast fun _ _ _ _ => iff_iff_implies_and_implies.symm
def tru : Pf (n := n) (k := k) fun _ _ _ _ => True := .ofB (Tm.zero ≐ Tm.zero) (.eq _ _) fun _ _ _ _ => iff_of_true rfl trivial
/-- Other variables. -/
def ren (h : Pf P) (σ : Fin n → Fin m) (τ : Fin k → Fin l) : Pf (n := m) (k := l) fun 𝔐 _ v V => P 𝔐 (fun i => v (σ i)) fun i => V (τ i) := ⟨h.pos.ren σ τ, h.neg.ren σ τ⟩
end Pf

namespace PfF
variable {F G : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def cast (h : PfF F) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, F 𝔐 v V = G 𝔐 v V) : PfF G := ⟨h.d.cast fun 𝔐 _ w V => by rw [e]⟩
/-- **A total function whose graph is ∃x θ is decidable.** -/
def ofSg (h : Sg (n := n+1) (k := k) fun 𝔐 _ w V => w 0 = F 𝔐 (fun i => w i.succ) V) : PfF F :=
  ⟨h, (Sg.ex (n := n+1) (R := fun 𝔐 _ w z V => z = F 𝔐 (fun i => w i.succ) V ∧ ¬ z = w 0)
    ((h.ren (m := n+2) (Fin.cons 0 fun i => i.succ.succ) id).and (.ofB (∼(.var 0 ≐ .var 1)) (.not (.eq _ _)) fun _ _ _ _ => Iff.rfl))).cast fun 𝔐 _ w V =>
      ⟨fun ⟨z, e, c⟩ k => c (e.trans k.symm), fun c => ⟨_, rfl, fun k => c k.symm⟩⟩⟩
/-- Room for a new variable number 0. -/
def up (h : PfF F) : PfF (n := n+1) (k := k) fun 𝔐 _ w V => F 𝔐 (fun i => w i.succ) V := ⟨h.d.ren (m := n+2) (Fin.cons 0 fun i => i.succ.succ) id⟩
/-- A value of a function in place of a variable. -/
def elim (h : PfF F) {R : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → 𝔐.N → (Fin k → 𝔐.sets) → Prop} (r : Pf (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V) :
    Pf fun 𝔐 _ v V => R 𝔐 v (F 𝔐 v V) V :=
  ⟨(Sg.ex (R := fun 𝔐 _ v y V => y = F 𝔐 v V ∧ R 𝔐 v y V) (h.d.pos.and r.pos)).cast fun 𝔐 _ v V => ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨_, rfl, h⟩⟩,
    (Sg.ex (R := fun 𝔐 _ v y V => y = F 𝔐 v V ∧ ¬ R 𝔐 v y V) (h.d.pos.and r.neg)).cast fun 𝔐 _ v V => ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨_, rfl, h⟩⟩⟩
/-- A term. -/
def ofT (t : Tm n) (e : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v (V : Fin k → 𝔐.sets), ev t v = F 𝔐 v V) : PfF F :=
  ⟨.ofB (Tm.var 0 ≐ Syn.up t) (.eq _ _) fun 𝔐 _ w V => by rw [← e, ← Fin.cons_self_tail w]; exact iff_of_eq (congrArg _ (Syn.ev_up t _))⟩
def var (i : Fin n) : PfF (k := k) fun _ _ v _ => v i := .ofT (.var i) fun _ _ _ _ => rfl
def zero : PfF (n := n) (k := k) fun _ _ _ _ => 0 := .ofT .zero fun _ _ _ _ => rfl
def one : PfF (n := n) (k := k) fun _ _ _ _ => 1 := .ofT .one fun _ _ _ _ => rfl
/-- In each model F is a function of the model. -/
theorem fn (h : PfF F) (𝔐 : Model.{0}) [RCA0 𝔐] (V : Fin k → 𝔐.sets) : Fn fun v : Fin n → 𝔐.N => F 𝔐 v V :=
  Fn.of_sig1 ⟨fun w => Sat h.d.pos.θ w V, h.d.pos.b.sig0 V, fun w => h.d.pos.sat 𝔐 w V⟩
end PfF

/-! ### Bounded quantifiers -/

section
variable {B : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N} {R : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → 𝔐.N → (Fin k → 𝔐.sets) → Prop}
def Pf.ballV (h : Pf (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V) (i : Fin n) : Pf fun 𝔐 _ v V => ∀ x, x < v i → R 𝔐 v x V :=
  ⟨Sg.ball h.pos i, (Sg.ex (R := fun 𝔐 _ v x V => x < v i ∧ ¬ R 𝔐 v x V) (.and (.ofB (.var 0 ≺ .var i.succ) (.lt _ _) fun _ _ _ _ => Iff.rfl) h.neg)).cast fun _ _ _ _ => by push Not; rfl⟩
/-- **∀x < B(v).** -/
def Pf.ball (hB : PfF B) (h : Pf (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V) : Pf fun 𝔐 _ v V => ∀ x, x < B 𝔐 v V → R 𝔐 v x V :=
  hB.elim (R := fun 𝔐 _ v b V => ∀ x, x < b → R 𝔐 v x V) (Pf.ballV (R := fun 𝔐 _ w x V => R 𝔐 (fun i => w i.succ) x V) (h.ren (m := n+2) (l := k) (Fin.cons 0 fun i => i.succ.succ) id) 0)
/-- **∃x < B(v).** -/
def Pf.bex (hB : PfF B) (h : Pf (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V) : Pf fun 𝔐 _ v V => ∃ x, x < B 𝔐 v V ∧ R 𝔐 v x V :=
  (Pf.ball (R := fun 𝔐 _ v x V => ¬ R 𝔐 v x V) hB h.not).not.cast fun _ _ _ _ => by push Not; rfl
end

/-! ### One function in another -/

section
variable {a b c d e f g : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def Pf.ap1 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} (h : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0)) (ha : PfF a) : Pf fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ _ x _ => P 𝔐 x) (h.ren (m := n+1) (l := k) ![0] Fin.elim0)
def Pf.ap2 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → Prop} (h : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1)) (ha : PfF a) (hb : PfF b) : Pf fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ v x V => P 𝔐 x (b 𝔐 v V)) (hb.up.elim (R := fun 𝔐 _ w y _ => P 𝔐 (w 0) y) (h.ren (m := n+2) (l := k) ![1, 0] Fin.elim0))
def Pf.ap3 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Pf (n := 3) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2)) (ha : PfF a) (hb : PfF b) (hc : PfF c) :
    Pf fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ w x V => P 𝔐  x (b 𝔐 w V) (c 𝔐 w V))
    (hb.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 0) x (c 𝔐 (fun j => w j.succ) V))
    (hc.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 1) (w 0) x )
    (h.ren (m := n+3) (l := k) ![2, 1, 0] Fin.elim0)))
def Pf.ap4 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Pf (n := 4) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2) (v 3)) (ha : PfF a) (hb : PfF b) (hc : PfF c) (hd : PfF d) :
    Pf fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ w x V => P 𝔐  x (b 𝔐 w V) (c 𝔐 w V) (d 𝔐 w V))
    (hb.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 0) x (c 𝔐 (fun j => w j.succ) V) (d 𝔐 (fun j => w j.succ) V))
    (hc.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 1) (w 0) x (d 𝔐 (fun j => w j.succ.succ) V))
    (hd.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 2) (w 1) (w 0) x )
    (h.ren (m := n+4) (l := k) ![3, 2, 1, 0] Fin.elim0))))
def Pf.ap5 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Pf (n := 5) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2) (v 3) (v 4)) (ha : PfF a) (hb : PfF b) (hc : PfF c) (hd : PfF d) (he : PfF e) :
    Pf fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) (e 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ w x V => P 𝔐  x (b 𝔐 w V) (c 𝔐 w V) (d 𝔐 w V) (e 𝔐 w V))
    (hb.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 0) x (c 𝔐 (fun j => w j.succ) V) (d 𝔐 (fun j => w j.succ) V) (e 𝔐 (fun j => w j.succ) V))
    (hc.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 1) (w 0) x (d 𝔐 (fun j => w j.succ.succ) V) (e 𝔐 (fun j => w j.succ.succ) V))
    (hd.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 2) (w 1) (w 0) x (e 𝔐 (fun j => w j.succ.succ.succ) V))
    (he.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 3) (w 2) (w 1) (w 0) x )
    (h.ren (m := n+5) (l := k) ![4, 3, 2, 1, 0] Fin.elim0)))))
def Pf.ap6 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Pf (n := 6) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) (ha : PfF a) (hb : PfF b) (hc : PfF c) (hd : PfF d) (he : PfF e) (hf : PfF f) :
    Pf fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) (e 𝔐 v V) (f 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ w x V => P 𝔐  x (b 𝔐 w V) (c 𝔐 w V) (d 𝔐 w V) (e 𝔐 w V) (f 𝔐 w V))
    (hb.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 0) x (c 𝔐 (fun j => w j.succ) V) (d 𝔐 (fun j => w j.succ) V) (e 𝔐 (fun j => w j.succ) V) (f 𝔐 (fun j => w j.succ) V))
    (hc.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 1) (w 0) x (d 𝔐 (fun j => w j.succ.succ) V) (e 𝔐 (fun j => w j.succ.succ) V) (f 𝔐 (fun j => w j.succ.succ) V))
    (hd.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 2) (w 1) (w 0) x (e 𝔐 (fun j => w j.succ.succ.succ) V) (f 𝔐 (fun j => w j.succ.succ.succ) V))
    (he.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 3) (w 2) (w 1) (w 0) x (f 𝔐 (fun j => w j.succ.succ.succ.succ) V))
    (hf.up.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 4) (w 3) (w 2) (w 1) (w 0) x )
    (h.ren (m := n+6) (l := k) ![5, 4, 3, 2, 1, 0] Fin.elim0))))))
def Pf.ap7 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Pf (n := 7) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (ha : PfF a) (hb : PfF b) (hc : PfF c) (hd : PfF d) (he : PfF e) (hf : PfF f) (hg : PfF g) :
    Pf fun 𝔐 _ v V => P 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) (e 𝔐 v V) (f 𝔐 v V) (g 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ w x V => P 𝔐  x (b 𝔐 w V) (c 𝔐 w V) (d 𝔐 w V) (e 𝔐 w V) (f 𝔐 w V) (g 𝔐 w V))
    (hb.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 0) x (c 𝔐 (fun j => w j.succ) V) (d 𝔐 (fun j => w j.succ) V) (e 𝔐 (fun j => w j.succ) V) (f 𝔐 (fun j => w j.succ) V) (g 𝔐 (fun j => w j.succ) V))
    (hc.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 1) (w 0) x (d 𝔐 (fun j => w j.succ.succ) V) (e 𝔐 (fun j => w j.succ.succ) V) (f 𝔐 (fun j => w j.succ.succ) V) (g 𝔐 (fun j => w j.succ.succ) V))
    (hd.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 2) (w 1) (w 0) x (e 𝔐 (fun j => w j.succ.succ.succ) V) (f 𝔐 (fun j => w j.succ.succ.succ) V) (g 𝔐 (fun j => w j.succ.succ.succ) V))
    (he.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 3) (w 2) (w 1) (w 0) x (f 𝔐 (fun j => w j.succ.succ.succ.succ) V) (g 𝔐 (fun j => w j.succ.succ.succ.succ) V))
    (hf.up.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 4) (w 3) (w 2) (w 1) (w 0) x (g 𝔐 (fun j => w j.succ.succ.succ.succ.succ) V))
    (hg.up.up.up.up.up.up.elim (R := fun 𝔐 _ w x V => P 𝔐 (w 5) (w 4) (w 3) (w 2) (w 1) (w 0) x )
    (h.ren (m := n+7) (l := k) ![6, 5, 4, 3, 2, 1, 0] Fin.elim0)))))))

def PfF.app1 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N} (h : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0)) (ha : PfF a) :
    PfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) :=
  ⟨Pf.ap2 (P := fun 𝔐 _ y x0 => y = F 𝔐 x0) h.d (.var 0) ha.up⟩
def PfF.app2 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} (h : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1)) (ha : PfF a) (hb : PfF b) :
    PfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) (b 𝔐 v V) :=
  ⟨Pf.ap3 (P := fun 𝔐 _ y x0 x1 => y = F 𝔐 x0 x1) h.d (.var 0) ha.up hb.up⟩
def PfF.app3 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (h : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2)) (ha : PfF a) (hb : PfF b) (hc : PfF c) :
    PfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) :=
  ⟨Pf.ap4 (P := fun 𝔐 _ y x0 x1 x2 => y = F 𝔐 x0 x1 x2) h.d (.var 0) ha.up hb.up hc.up⟩
def PfF.app4 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (h : PfF (n := 4) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2) (v 3)) (ha : PfF a) (hb : PfF b) (hc : PfF c) (hd : PfF d) :
    PfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) :=
  ⟨Pf.ap5 (P := fun 𝔐 _ y x0 x1 x2 x3 => y = F 𝔐 x0 x1 x2 x3) h.d (.var 0) ha.up hb.up hc.up hd.up⟩
def PfF.app5 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (h : PfF (n := 5) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2) (v 3) (v 4)) (ha : PfF a) (hb : PfF b) (hc : PfF c) (hd : PfF d) (he : PfF e) :
    PfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) (e 𝔐 v V) :=
  ⟨Pf.ap6 (P := fun 𝔐 _ y x0 x1 x2 x3 x4 => y = F 𝔐 x0 x1 x2 x3 x4) h.d (.var 0) ha.up hb.up hc.up hd.up he.up⟩
def PfF.app6 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (h : PfF (n := 6) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) (ha : PfF a) (hb : PfF b) (hc : PfF c) (hd : PfF d) (he : PfF e) (hf : PfF f) :
    PfF fun 𝔐 _ v V => F 𝔐 (a 𝔐 v V) (b 𝔐 v V) (c 𝔐 v V) (d 𝔐 v V) (e 𝔐 v V) (f 𝔐 v V) :=
  ⟨Pf.ap7 (P := fun 𝔐 _ y x0 x1 x2 x3 x4 x5 => y = F 𝔐 x0 x1 x2 x3 x4 x5) h.d (.var 0) ha.up hb.up hc.up hd.up he.up hf.up⟩
end
end

/-! ### Terms, cases -/

/-- The pair of two terms. -/
def pT {n : ℕ} (s t : Tm n) : Tm n := .add (.mul (.add s t) (.add s t)) s
theorem fst_iff {𝔐 : Model.{0}} [RCA0 𝔐] (y x : 𝔐.N) : (∃ a, a < x + 1 ∧ ∃ b, b < x + 1 ∧ (x = RCA0.pair a b ∧ y = a)) ∨ ((¬ ∃ a, a < x + 1 ∧ ∃ b, b < x + 1 ∧ x = RCA0.pair a b) ∧ y = 0) ↔ y = WeakBase.fst x := by
  by_cases h : ∃ a b, x = RCA0.pair a b
  · obtain ⟨a, b, rfl⟩ := h
    have la := (lt_succ_le _ _).mpr (fst_le_pair a b)
    have lb := (lt_succ_le _ _).mpr (snd_le_pair a b)
    rw [fst_pair]
    constructor
    · rintro (⟨a', -, b', -, e, rfl⟩ | ⟨h, -⟩)
      · exact (pair_inj e).1.symm
      · exact absurd ⟨a, la, b, lb, rfl⟩ h
    · rintro rfl; exact .inl ⟨_, la, b, lb, rfl, rfl⟩
  · rw [fst_none h]
    exact ⟨fun k => k.elim (fun ⟨a, _, b, _, e, _⟩ => absurd ⟨a, b, e⟩ h) And.right, fun e => .inr ⟨fun ⟨a, _, b, _, e⟩ => h ⟨a, b, e⟩, e⟩⟩
theorem snd_iff {𝔐 : Model.{0}} [RCA0 𝔐] (y x : 𝔐.N) : (∃ a, a < x + 1 ∧ ∃ b, b < x + 1 ∧ (x = RCA0.pair a b ∧ y = b)) ∨ ((¬ ∃ a, a < x + 1 ∧ ∃ b, b < x + 1 ∧ x = RCA0.pair a b) ∧ y = 0) ↔ y = WeakBase.snd x := by
  by_cases h : ∃ a b, x = RCA0.pair a b
  · obtain ⟨a, b, rfl⟩ := h
    have la := (lt_succ_le _ _).mpr (fst_le_pair a b)
    have lb := (lt_succ_le _ _).mpr (snd_le_pair a b)
    rw [snd_pair]
    constructor
    · rintro (⟨a', -, b', -, e, rfl⟩ | ⟨h, -⟩)
      · exact (pair_inj e).2.symm
      · exact absurd ⟨a, la, b, lb, rfl⟩ h
    · rintro rfl; exact .inl ⟨a, la, _, lb, rfl, rfl⟩
  · rw [snd_none h]
    exact ⟨fun k => k.elim (fun ⟨a, _, b, _, e, _⟩ => absurd ⟨a, b, e⟩ h) And.right, fun e => .inr ⟨fun ⟨a, _, b, _, e⟩ => h ⟨a, b, e⟩, e⟩⟩

section
variable {n k : ℕ} {F G H K : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
namespace Pf
def eqF (h : PfF F) (l : PfF G) : Pf fun 𝔐 _ v V => F 𝔐 v V = G 𝔐 v V := .ap2 (P := fun _ _ x y => x = y) (.ofB (.var 0 ≐ .var 1) (.eq _ _) fun _ _ _ _ => Iff.rfl) h l
def ltF (h : PfF F) (l : PfF G) : Pf fun 𝔐 _ v V => F 𝔐 v V < G 𝔐 v V := .ap2 (P := fun _ _ x y => x < y) (.ofB (.var 0 ≺ .var 1) (.lt _ _) fun _ _ _ _ => Iff.rfl) h l
def leF (h : PfF F) (l : PfF G) : Pf fun 𝔐 _ v V => F 𝔐 v V ≤ G 𝔐 v V := (ltF l h).not.cast fun _ _ _ _ => not_lt
end Pf
namespace PfF
def add (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => F 𝔐 v V + G 𝔐 v V := .app2 (F := fun _ _ x y => x + y) (.ofT (.add (.var 0) (.var 1)) fun _ _ _ _ => rfl) h l
def mul (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => F 𝔐 v V * G 𝔐 v V := .app2 (F := fun _ _ x y => x * y) (.ofT (.mul (.var 0) (.var 1)) fun _ _ _ _ => rfl) h l
def pair (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => RCA0.pair (F 𝔐 v V) (G 𝔐 v V) := .app2 (F := fun _ _ x y => RCA0.pair x y) (.ofT (pT (.var 0) (.var 1)) fun _ _ _ _ => rfl) h l
def fst (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.fst (F 𝔐 v V) := .app1 (F := fun _ _ x => WeakBase.fst x)
  ⟨(Pf.or (.bex (n := 2) (k := 0) (B := fun _ _ w _ => w 1 + 1) (R := fun 𝔐 _ w a _ => ∃ b, b < w 1 + 1 ∧ (w 1 = RCA0.pair a b ∧ w 0 = a)) (.add (.var 1) .one)
      (.bex (n := 3) (k := 0) (B := fun _ _ w _ => w 2 + 1) (R := fun 𝔐 _ w b _ => w 2 = RCA0.pair (w 0) b ∧ w 1 = w 0) (.add (.var 2) .one) (.and (.eqF (.var 3) (.pair (.var 1) (.var 0))) (.eqF (.var 2) (.var 1)))))
    (.and (.not (.bex (n := 2) (k := 0) (B := fun _ _ w _ => w 1 + 1) (R := fun 𝔐 _ w a _ => ∃ b, b < w 1 + 1 ∧ w 1 = RCA0.pair a b) (.add (.var 1) .one)
      (.bex (n := 3) (k := 0) (B := fun _ _ w _ => w 2 + 1) (R := fun 𝔐 _ w b _ => w 2 = RCA0.pair (w 0) b) (.add (.var 2) .one) (.eqF (.var 3) (.pair (.var 1) (.var 0)))))) (.eqF (.var 0) .zero))).cast fun 𝔐 _ w _ => fst_iff (w 0) (w 1)⟩ h
def snd (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.snd (F 𝔐 v V) := .app1 (F := fun _ _ x => WeakBase.snd x)
  ⟨(Pf.or (.bex (n := 2) (k := 0) (B := fun _ _ w _ => w 1 + 1) (R := fun 𝔐 _ w a _ => ∃ b, b < w 1 + 1 ∧ (w 1 = RCA0.pair a b ∧ w 0 = b)) (.add (.var 1) .one)
      (.bex (n := 3) (k := 0) (B := fun _ _ w _ => w 2 + 1) (R := fun 𝔐 _ w b _ => w 2 = RCA0.pair (w 0) b ∧ w 1 = b) (.add (.var 2) .one) (.and (.eqF (.var 3) (.pair (.var 1) (.var 0))) (.eqF (.var 2) (.var 0)))))
    (.and (.not (.bex (n := 2) (k := 0) (B := fun _ _ w _ => w 1 + 1) (R := fun 𝔐 _ w a _ => ∃ b, b < w 1 + 1 ∧ w 1 = RCA0.pair a b) (.add (.var 1) .one)
      (.bex (n := 3) (k := 0) (B := fun _ _ w _ => w 2 + 1) (R := fun 𝔐 _ w b _ => w 2 = RCA0.pair (w 0) b) (.add (.var 2) .one) (.eqF (.var 3) (.pair (.var 1) (.var 0)))))) (.eqF (.var 0) .zero))).cast fun 𝔐 _ w _ => snd_iff (w 0) (w 1)⟩ h
def rem (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => WeakBase.rem (F 𝔐 v V) (G 𝔐 v V) := .app2 (F := fun _ _ a b => WeakBase.rem a b)
  ⟨(Pf.and (.ltF (.var 0) (.add (.var 2) .one)) (.bex (n := 3) (k := 0) (B := fun _ _ w _ => w 1 + 1) (R := fun 𝔐 _ w q _ => w 1 = q * (w 2 + 1) + w 0) (.add (.var 1) .one)
    (.eqF (.var 2) (.add (.mul (.var 0) (.add (.var 3) .one)) (.var 1))))).cast fun 𝔐 _ w _ => by
      constructor
      · rintro ⟨h, q, -, e⟩; exact (rem_eq h e).symm
      · intro e
        change w 0 = WeakBase.rem (w 1) (w 2) at e
        rw [e]; exact ⟨rem_lt _ _, rem_spec _ _⟩⟩ h l
def ent (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => WeakBase.ent (F 𝔐 v V) (G 𝔐 v V) := h.snd.fst.rem ((l.add .one).mul h.snd.snd)
def len (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.len (F 𝔐 v V) := h.fst
/-- Definition by cases. -/
def ite {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop} {i : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, Decidable (P 𝔐 v V)} (p : Pf P) (h : PfF F) (l : PfF G) :
    PfF fun 𝔐 _ v V => @_root_.ite _ (P 𝔐 v V) (i 𝔐 v V) (F 𝔐 v V) (G 𝔐 v V) :=
  ⟨(((p.ren (m := n+1) (l := k) Fin.succ id).and h.d).or ((p.ren (m := n+1) (l := k) Fin.succ id).not.and l.d)).cast fun 𝔐 _ w V => by
    by_cases c : P 𝔐 (fun i => w i.succ) V
    · rw [if_pos c]; exact ⟨fun h => h.elim And.right fun h => absurd c h.1, fun h => .inl ⟨c, h⟩⟩
    · rw [if_neg c]; exact ⟨fun h => h.elim (fun h => absurd h.1 c) And.right, fun h => .inr ⟨c, h⟩⟩⟩
end PfF

/-- **The only y with the property R**, where there is one. -/
def PfF.the {R : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → 𝔐.N → (Fin k → 𝔐.sets) → Prop} (u : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V y z, R 𝔐 v y V → R 𝔐 v z V → y = z)
    (t : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, ∃ y, R 𝔐 v y V) (h : Pf (n := n+1) (k := k) fun 𝔐 _ w V => R 𝔐 (fun i => w i.succ) (w 0) V) : PfF fun 𝔐 _ v V => theOne fun y => R 𝔐 v y V :=
  ⟨h.cast fun 𝔐 _ w V => by
    have s : R 𝔐 (fun i => w i.succ) (theOne fun y => R 𝔐 (fun i => w i.succ) y V) V := by rw [theOne, dif_pos (t _ _ _)]; exact (t _ _ _).choose_spec
    exact ⟨fun h => u _ _ _ _ _ h s, fun e => e ▸ s⟩⟩
end

/-! ### Sequences of values -/

section
variable {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def Pf.isSeq (h : PfF F) : Pf fun 𝔐 _ v V => IsSeq (F 𝔐 v V) :=
  .ap1 (P := fun _ _ s => IsSeq s) (.ball (n := 1) (k := 0) (B := fun _ _ v _ => v 0) (R := fun 𝔐 _ v t _ => ¬ (len t = len (v 0) ∧ ∀ i, i < len (v 0) → ent t i = ent (v 0) i)) (.var 0) (.not (.and (.eqF (.len (.var 0)) (.len (.var 1)))
    (.ball (n := 2) (k := 0) (B := fun _ _ v _ => len (v 1)) (R := fun 𝔐 _ v i _ => ent (v 0) i = ent (v 1) i) (.len (.var 1)) (.eqF (.ent (.var 1) (.var 0)) (.ent (.var 2) (.var 0))))))) h
/-- **The sequence g 0, …, g (B-1).** -/
def PfF.mkS (h : PfF F) {g : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N → 𝔐.N} (hg : PfF (n := n+1) (k := k) fun 𝔐 _ w V => g 𝔐 (fun i => w i.succ) V (w 0)) :
    PfF fun 𝔐 _ v V => WeakBase.mkS (F 𝔐 v V) (g 𝔐 v V) :=
  .the (R := fun 𝔐 _ v s V => IsSeq s ∧ WeakBase.len s = F 𝔐 v V ∧ ∀ i, i < F 𝔐 v V → WeakBase.ent s i = g 𝔐 v V i)
    (fun _ _ _ _ _ _ h k => seq_ext h.1 k.1 (h.2.1.trans k.2.1.symm) fun i hi => (h.2.2 i (h.2.1 ▸ hi)).trans (k.2.2 i (h.2.1 ▸ hi)).symm)
    (fun 𝔐 _ v V => ⟨_, mkS_spec (g := g 𝔐 v V) (Fn.comp (hg.fn 𝔐 V) (σ := Fin.cons (fun w => w 0) fun i _ => v i) fun i => Fin.cases (.var 0) (fun _ => .const _) i) (F 𝔐 v V)⟩)
    (.and (.isSeq (.var 0)) (.and (.eqF (.len (.var 0)) h.up) (.ball (B := fun 𝔐 _ w V => F 𝔐 (fun j => w j.succ) V) (R := fun 𝔐 _ w i V => WeakBase.ent (w 0) i = g 𝔐 (fun j => w j.succ) V i) h.up
      (.eqF (.ent (.var 1) (.var 0)) ⟨hg.d.ren (m := n+3) (l := k) (Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ)) id⟩))))
end

/-! ### More functions -/

section
variable {n k : ℕ} {F G H K : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def Pf.neF (h : PfF F) (l : PfF G) : Pf fun 𝔐 _ v V => F 𝔐 v V ≠ G 𝔐 v V := (Pf.eqF h l).not
namespace PfF
def pd (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.pd (F 𝔐 v V) :=
  .app1 (F := fun _ _ x => WeakBase.pd x) ⟨(Pf.or (.eqF (.var 1) (.add (.var 0) .one)) (.and (.eqF (.var 1) .zero) (.eqF (.var 0) .zero))).cast fun 𝔐 _ w _ => by
    change _ ↔ w 0 = WeakBase.pd (w 1)
    rcases RCA0.zero_or_succ (w 1) with e | ⟨y, e⟩
    · rw [e, pd_zero]; exact ⟨fun h => h.elim (fun h => absurd h.symm (RCA0.succ_ne_zero _)) And.right, fun h => .inr ⟨rfl, h⟩⟩
    · rw [e, pd_succ]; exact ⟨fun h => h.elim (fun h => (RCA0.succ_inj _ _ h).symm) fun h => absurd h.1 (RCA0.succ_ne_zero _), fun h => .inl (by rw [h])⟩⟩ h
def cons (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => WeakBase.cons (F 𝔐 v V) (G 𝔐 v V) := (h.pair l).add .one
def hd (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.hd (F 𝔐 v V) := h.pd.fst
def tl (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.tl (F 𝔐 v V) := h.pd.snd
def atom (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.atom (F 𝔐 v V) := .cons .zero h
def node (h : PfF F) (l : PfF G) (a : PfF H) (b : PfF K) : PfF fun 𝔐 _ v V => WeakBase.node (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) (K 𝔐 v V) := .cons (h.add .one) (.cons l (.cons a b))
def lb (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.lb (F 𝔐 v V) := h.hd.pd
def t1 (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.t1 (F 𝔐 v V) := h.tl.hd
def t2 (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.t2 (F 𝔐 v V) := h.tl.tl.hd
def t3 (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.t3 (F 𝔐 v V) := h.tl.tl.tl
def op (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.op (F 𝔐 v V) := h.hd.hd
def xp (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.xp (F 𝔐 v V) := h.hd.tl
def ato (h : PfF F) : PfF fun 𝔐 _ v V => WeakBase.ato (F 𝔐 v V) := h.op.pd
def mv (h : PfF F) (l : PfF G) (a : PfF H) (b : PfF K) : PfF fun 𝔐 _ v V => WeakBase.mv (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) (K 𝔐 v V) := .cons h (.cons l (.cons a b))
def tm (h : PfF F) (l : PfF G) (a : PfF H) : PfF fun 𝔐 _ v V => WeakBase.tm (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := .cons (.cons h l) a
end PfF
end

/-! ### Functions with the values <, ≡, > -/

section
variable {n k : ℕ} {A B C D : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Ordering} {F G H : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def Pf.prop (p : Prop) [Decidable p] : Pf (n := n) (k := k) fun _ _ _ _ => p := if h : p then .cast .tru fun _ _ _ _ => iff_of_true trivial h else .cast (.not .tru) fun _ _ _ _ => iff_of_false (fun k => k trivial) h
namespace PfO
def const (r : Ordering) : PfO (n := n) (k := k) fun _ _ _ _ => r := ⟨fun s => .prop (r = s)⟩
def sel (h : PfO A) (a : PfO B) (b : PfO C) (c : PfO D) : PfO fun 𝔐 _ v V => WeakBase.sel (A 𝔐 v V) (B 𝔐 v V) (C 𝔐 v V) (D 𝔐 v V) :=
  ⟨fun r => (((h.d .lt).and (a.d r)).or (((h.d .eq).and (b.d r)).or ((h.d .gt).and (c.d r)))).cast fun 𝔐 _ v V => by cases A 𝔐 v V <;> simp⟩
def swap (h : PfO A) : PfO fun 𝔐 _ v V => (A 𝔐 v V).swap := ⟨fun r => ((h.sel (.const .gt) (.const .eq) (.const .lt)).d r).cast fun 𝔐 _ v V => by cases A 𝔐 v V <;> simp⟩
def ite {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → Prop} {i : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] v V, Decidable (P 𝔐 v V)} (p : Pf P) (h : PfO A) (l : PfO B) :
    PfO fun 𝔐 _ v V => @_root_.ite _ (P 𝔐 v V) (i 𝔐 v V) (A 𝔐 v V) (B 𝔐 v V) :=
  ⟨fun r => ((p.and (h.d r)).or (p.not.and (l.d r))).cast fun 𝔐 _ v V => by by_cases c : P 𝔐 v V <;> simp [c]⟩
def ofnum (h : PfF F) : PfO fun 𝔐 _ v V => WeakBase.ofnum (F 𝔐 v V) := .ite (.eqF h .zero) (.const _) (.ite (.eqF h .one) (.const _) (.const _))
/-- From the value as a number. -/
def ofF (h : PfF fun 𝔐 _ v V => (WeakBase.onum (A 𝔐 v V) : 𝔐.N)) : PfO A := ⟨fun r => ((ofnum h).d r).cast fun _ _ _ _ => by rw [ofnum_onum]⟩
def app2 {A : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → Ordering} (h : PfO (n := 2) (k := 0) fun 𝔐 _ v _ => A 𝔐 (v 0) (v 1)) (ha : PfF F) (hb : PfF G) : PfO fun 𝔐 _ v V => A 𝔐 (F 𝔐 v V) (G 𝔐 v V) :=
  ⟨fun r => .ap2 (P := fun 𝔐 _ x y => A 𝔐 x y = r) (h.d r) ha hb⟩
end PfO
def Pf.eqO (h : PfO A) (l : PfO B) : Pf fun 𝔐 _ v V => A 𝔐 v V = B 𝔐 v V :=
  (((h.d .lt).and (l.d .lt)).or (((h.d .eq).and (l.d .eq)).or ((h.d .gt).and (l.d .gt)))).cast fun 𝔐 _ v V => by cases A 𝔐 v V <;> cases B 𝔐 v V <;> simp
/-- Cases on the value of a comparison, for numbers. -/
def PfF.sel (h : PfO A) (a : PfF F) (b : PfF G) (c : PfF H) : PfF fun 𝔐 _ v V => WeakBase.sel (A 𝔐 v V) (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) :=
  (PfF.ite (P := fun 𝔐 _ v V => A 𝔐 v V = .lt) (i := fun _ _ _ _ => inferInstance) (h.d .lt) a (.ite (P := fun 𝔐 _ v V => A 𝔐 v V = .eq) (i := fun _ _ _ _ => inferInstance) (h.d .eq) b c)).cast
    fun 𝔐 _ v V => by cases A 𝔐 v V <;> simp
def PfF.onum (h : PfO A) : PfF fun 𝔐 _ v V => (WeakBase.onum (A 𝔐 v V) : 𝔐.N) := .sel h .zero .one (.add .one .one)
end

/-! ### Tables -/

section
variable {n k : ℕ} {F G H K : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def PfF.tv (h : PfF F) (l : PfF G) : PfF fun 𝔐 _ v V => Fnf.tv (F 𝔐 v V) (G 𝔐 v V) := (h.ent l).pd
def PfF.tv2 (h : PfF F) (l : PfF G) (m : PfF H) : PfF fun 𝔐 _ v V => Fnf.tv2 (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) := h.tv (l.pair m)
def PfF.tv3 (h : PfF F) (l : PfF G) (m : PfF H) (o : PfF K) : PfF fun 𝔐 _ v V => Fnf.tv3 (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) (K 𝔐 v V) := h.tv (l.pair (m.pair o))
end

/-- **The formula for a relation or a function that is built from known ones.** The rules for new functions are given as arguments, as `[h.app2]` for `h : PfF fun 𝔐 _ v _ => F (v 0) (v 1)`. -/
syntax "pff" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| pff) => `(tactic| pff [])
  | `(tactic| pff [$ts,*]) => do
    let alts ← ts.getElems.mapM fun t => `(tactic| apply $t)
    `(tactic| repeat' first
      | assumption
      | exact PfF.var _
      | exact PfF.zero
      | exact PfF.one
      | exact PfO.const _
      $[| $alts:tactic]*
      | apply PfF.tv3
      | apply PfF.tv2
      | apply PfF.tv
      | apply PfF.node
      | apply PfF.atom
      | apply PfF.lb
      | apply PfF.t1
      | apply PfF.t2
      | apply PfF.t3
      | apply PfF.mv
      | apply PfF.tm
      | apply PfF.op
      | apply PfF.xp
      | apply PfF.ato
      | apply PfF.cons
      | apply PfF.hd
      | apply PfF.tl
      | apply PfF.pd
      | apply PfF.pair
      | apply PfF.add
      | apply PfF.mul
      | apply PfF.ite
      | apply PfF.sel
      | apply PfF.onum
      | apply PfO.ite
      | apply PfO.sel
      | apply PfO.swap
      | apply PfO.ofnum
      | apply Pf.eqF
      | apply Pf.neF
      | apply Pf.ltF
      | apply Pf.leF
      | apply Pf.eqO
      | apply Pf.and
      | apply Pf.or
      | apply Pf.iff
      | apply Pf.not
      | apply Pf.imp
      | apply Pf.isSeq
      | apply PfF.ent
      | apply PfF.len
      | apply PfF.fst
      | apply PfF.snd
      | apply PfF.mkS
      | apply PfF.mkS)
/-- `pff` with cheap unification: no definition is unfolded, so a rule that does not fit fails at once (except in the rules for cases, which come last, because of the decision procedures). The rules for named functions are given in the list. -/
syntax "pfr" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| pfr) => `(tactic| pfr [])
  | `(tactic| pfr [$ts,*]) => do
    let alts ← ts.getElems.mapM fun t => `(tactic| with_reducible apply $t)
    `(tactic| repeat' first
      | with_reducible assumption
      | with_reducible exact PfF.var _
      | with_reducible exact PfF.zero
      | with_reducible exact PfF.one
      | with_reducible exact PfO.const _
      $[| $alts:tactic]*
      | with_reducible apply PfF.tv3
      | with_reducible apply PfF.tv2
      | with_reducible apply PfF.tv
      | with_reducible apply PfF.node
      | with_reducible apply PfF.atom
      | with_reducible apply PfF.lb
      | with_reducible apply PfF.t1
      | with_reducible apply PfF.t2
      | with_reducible apply PfF.t3
      | with_reducible apply PfF.mv
      | with_reducible apply PfF.tm
      | with_reducible apply PfF.op
      | with_reducible apply PfF.xp
      | with_reducible apply PfF.ato
      | with_reducible apply PfF.cons
      | with_reducible apply PfF.hd
      | with_reducible apply PfF.tl
      | with_reducible apply PfF.pd
      | with_reducible apply PfF.pair
      | with_reducible apply PfF.add
      | with_reducible apply PfF.mul
      | with_reducible apply PfF.sel
      | with_reducible apply PfF.onum
      | with_reducible apply PfO.sel
      | with_reducible apply PfO.swap
      | with_reducible apply PfO.ofnum
      | with_reducible apply Pf.eqF
      | with_reducible apply Pf.neF
      | with_reducible apply Pf.ltF
      | with_reducible apply Pf.leF
      | with_reducible apply Pf.eqO
      | with_reducible apply Pf.and
      | with_reducible apply Pf.or
      | with_reducible apply Pf.iff
      | with_reducible apply Pf.not
      | with_reducible apply Pf.imp
      | with_reducible apply Pf.isSeq
      | with_reducible apply PfF.ent
      | with_reducible apply PfF.len
      | with_reducible apply PfF.fst
      | with_reducible apply PfF.snd
      | with_reducible apply PfF.mkS
      | apply PfF.ite
      | apply PfO.ite)
/-! ### Recursion -/

open Classical in
/-- **The values are given by closed finite tables.** -/
theorem ctab_iff {𝔐 : Model.{0}} [RCA0 𝔐] {T : (𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N} {F μ B : 𝔐.N → 𝔐.N} (hF : Fn fun v : Fin 1 → 𝔐.N => F (v 0)) (hμ : Fn fun v : Fin 1 → 𝔐.N => μ (v 0)) (hB : Fn fun v : Fin 1 → 𝔐.N => B (v 0))
    (cl : ∀ x, F x = T F x) (loc : ∀ G G' x, (∀ y, μ y < μ x → y < B x → G y = G' y) → T G x = T G' x) (x y : 𝔐.N) :
    (∃ s, (∀ z, z < WeakBase.len s → WeakBase.ent s z = 0 ∨ (tv s z = T (tv s) z ∧ ∀ i, i < B z → μ z ≤ μ i ∨ (i < WeakBase.len s ∧ WeakBase.ent s i ≠ 0))) ∧ x < WeakBase.len s ∧ WeakBase.ent s x ≠ 0 ∧ y = tv s x) ↔ y = F x := by
  constructor
  · rintro ⟨s, g, l, e, rfl⟩
    have key : ∀ k z, μ z = k → z < WeakBase.len s → WeakBase.ent s z ≠ 0 → tv s z = F z := by
      refine strong2 (R := fun k z => μ z = k → z < WeakBase.len s → WeakBase.ent s z ≠ 0 → tv s z = F z) (by unfold tv; rdd [hμ.app1, hF.app1, fn_pd.app1]) ?_
      rintro k ih z rfl l e
      obtain ⟨a, b⟩ := (g z l).resolve_left e
      rw [a, cl z]
      refine loc _ _ _ fun i h1 h2 => ?_
      obtain ⟨c, d⟩ := (b i h2).resolve_left (not_le.mpr h1)
      exact ih _ h1 i rfl c d
    exact key _ x rfl l e
  · rintro rfl
    obtain ⟨M, hM, M0, M1, M2⟩ := grow_ex hB x
    have mono : ∀ d j, M j ≤ M (j + d) := by
      intro d
      refine strong2 (R := fun d j => M j ≤ M (j + d)) (Fn.leF (hM.app1 (.var 1)) (hM.app1 (.add (.var 1) (.var 0)))) (fun d ih j => ?_) d
      rcases RCA0.zero_or_succ d with rfl | ⟨d, rfl⟩
      · rw [_root_.add_zero]
      · rw [← add_assoc]; exact (ih d (lt_succ_self d) j).trans (M1 _)
    let D (z : 𝔐.N) : Prop := ∃ j, j < μ x + 1 ∧ (μ z + j ≤ μ x ∧ z < M j)
    let g (z : 𝔐.N) : 𝔐.N := if D z then F z + 1 else 0
    have hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0) := .ite (Fn.exF (R := fun v j => μ (v 0) + j ≤ μ x ∧ v 0 < M j) (.const _) (by rdd [hμ.app1, hM.app1])) (by rdd [hF.app1]) (.const _)
    have sp := mkS_spec hg (M (μ x))
    have low {z : 𝔐.N} (h : D z) : z < M (μ x) := by
      obtain ⟨j, a, -, b⟩ := h
      obtain ⟨d, e⟩ := exists_add_of_le ((lt_succ_le _ _).mp a)
      rw [e]; exact b.trans_le (mono d j)
    have dx : D x := ⟨0, (lt_succ_le _ _).mpr _root_.zero_le, by rw [_root_.add_zero], by rw [M0]; exact lt_succ_self x⟩
    have vl {z : 𝔐.N} (h : D z) : WeakBase.ent (WeakBase.mkS (M (μ x)) g) z = F z + 1 := by rw [sp.2.2 _ (low h)]; exact if_pos h
    refine ⟨WeakBase.mkS (M (μ x)) g, fun z l => ?_, by rw [sp.2.1]; exact low dx, by rw [vl dx]; exact RCA0.succ_ne_zero _, by rw [tv, vl dx, pd_succ]⟩
    by_cases dz : D z
    swap
    · rw [sp.2.1] at l
      exact .inl (by rw [sp.2.2 _ l]; exact if_neg dz)
    have di {i : 𝔐.N} (h1 : μ i < μ z) (h2 : i < B z) : D i := by
      obtain ⟨j, a, b, c⟩ := dz
      have q : μ i + (j + 1) ≤ μ x := by
        rw [add_comm j, ← add_assoc]; exact (add_le_add_left ((succ_le _ _).mpr h1) j).trans b
      exact ⟨j + 1, (lt_succ_le _ _).mpr (le_add_self.trans q), q, h2.trans_le (M2 _ _ c)⟩
    refine .inr ⟨?_, fun i h2 => or_iff_not_imp_left.mpr fun h1 => ?_⟩
    · rw [tv, vl dz, pd_succ, cl]
      exact loc _ _ _ fun i h1 h2 => by rw [tv, vl (di h1 h2), pd_succ]
    · have := di (not_le.mp h1) h2
      exact ⟨by rw [sp.2.1]; exact low this, by rw [vl this]; exact RCA0.succ_ne_zero _⟩

section
/-- **A function given by its clauses.** T uses the function only at arguments y with μ y < μ x and y < B x. -/
def PfF.rec1 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N)
    (h : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => T 𝔐 (Fnf.tv (v 1)) (v 0))
    (μ B : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N) (hμ : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => μ 𝔐 (v 0)) (hB : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => B 𝔐 (v 0))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 1 → 𝔐.N => F 𝔐 (v 0)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] x, F 𝔐 x = T 𝔐 (F 𝔐) x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' x, (∀ y, μ 𝔐 y < μ 𝔐 x → y < B 𝔐 x → G y = G' y) → T 𝔐 G x = T 𝔐 G' x) :
    PfF (n := 1) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) :=
  .ofSg ((Sg.ex (n := 2) (k := 0) (R := fun 𝔐 _ v s _ => (∀ z, z < WeakBase.len s → WeakBase.ent s z = 0 ∨ (Fnf.tv s z = T 𝔐 (Fnf.tv s) z ∧ ∀ i, i < B 𝔐 z → μ 𝔐 z ≤ μ 𝔐 i ∨ (i < WeakBase.len s ∧ WeakBase.ent s i ≠ 0))) ∧
      v 1 < WeakBase.len s ∧ WeakBase.ent s (v 1) ≠ 0 ∧ v 0 = Fnf.tv s (v 1))
    (Pf.and (.ball (n := 3) (k := 0) (B := fun _ _ v _ => WeakBase.len (v 0)) (R := fun 𝔐 _ v z _ => WeakBase.ent (v 0) z = 0 ∨ (Fnf.tv (v 0) z = T 𝔐 (Fnf.tv (v 0)) z ∧ ∀ i, i < B 𝔐 z → μ 𝔐 z ≤ μ 𝔐 i ∨ (i < WeakBase.len (v 0) ∧ WeakBase.ent (v 0) i ≠ 0)))
        (.len (.var 0)) (.or (.eqF (.ent (.var 1) (.var 0)) .zero) (.and (.eqF (.tv (.var 1) (.var 0)) ⟨h.d.ren (m := 5) (l := 0) ![0, 1, 2] id⟩)
          (.ball (n := 4) (k := 0) (B := fun 𝔐 _ v _ => B 𝔐 (v 0)) (R := fun 𝔐 _ v i _ => μ 𝔐 (v 0) ≤ μ 𝔐 i ∨ (i < WeakBase.len (v 1) ∧ WeakBase.ent (v 1) i ≠ 0)) (PfF.app1 (F := fun 𝔐 _ x => B 𝔐 x) hB (.var 0))
            (.or (.leF (PfF.app1 (F := fun 𝔐 _ x => μ 𝔐 x) hμ (.var 1)) (PfF.app1 (F := fun 𝔐 _ x => μ 𝔐 x) hμ (.var 0))) (.and (.ltF (.var 0) (.len (.var 2))) (.neF (.ent (.var 2) (.var 0)) .zero)))))))
      (.and (.ltF (.var 2) (.len (.var 0))) (.and (.neF (.ent (.var 0) (.var 2)) .zero) (.eqF (.var 1) (.tv (.var 0) (.var 2)))))).pos).cast fun 𝔐 _ v _ =>
    ctab_iff (fn 𝔐) (hμ.fn 𝔐 nil) (hB.fn 𝔐 nil) (cl 𝔐) (loc 𝔐) (v 1) (v 0))

/-- **Two arguments.** T uses the function only at (q, y) with μ q y < μ p x and q, y ≤ b p x. -/
def PfF.rec2 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N → 𝔐.N)
    (h : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => T 𝔐 (Fnf.tv2 (v 2)) (v 0) (v 1))
    (μ b : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N) (hμ : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => μ 𝔐 (v 0) (v 1)) (hb : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => b 𝔐 (v 0) (v 1))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => F 𝔐 (v 0) (v 1)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p x, F 𝔐 p x = T 𝔐 (F 𝔐) p x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' p x, (∀ q y, μ 𝔐 q y < μ 𝔐 p x → q ≤ b 𝔐 p x → y ≤ b 𝔐 p x → G q y = G' q y) → T 𝔐 G p x = T 𝔐 G' p x) :
    PfF (n := 2) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) :=
  (PfF.app1 (F := fun 𝔐 _ c => F 𝔐 (WeakBase.fst c) (WeakBase.snd c)) (.rec1 (fun 𝔐 _ G c => T 𝔐 (fun x y => G (RCA0.pair x y)) (WeakBase.fst c) (WeakBase.snd c))
      ((PfF.app3 (n := 2) (k := 0) (F := fun 𝔐 _ x y s => T 𝔐 (Fnf.tv2 s) x y) h (.fst (.var 0)) (.snd (.var 0)) (.var 1)).cast fun _ _ _ _ => rfl)
      (fun 𝔐 _ c => μ 𝔐 (WeakBase.fst c) (WeakBase.snd c)) (fun 𝔐 _ c => RCA0.pair (b 𝔐 (WeakBase.fst c) (WeakBase.snd c)) (b 𝔐 (WeakBase.fst c) (WeakBase.snd c)) + 1)
      (PfF.app2 (F := fun 𝔐 _ x y => μ 𝔐 x y) hμ (.fst (.var 0)) (.snd (.var 0)))
      (.add (.pair (PfF.app2 (F := fun 𝔐 _ x y => b 𝔐 x y) hb (.fst (.var 0)) (.snd (.var 0))) (PfF.app2 (F := fun 𝔐 _ x y => b 𝔐 x y) hb (.fst (.var 0)) (.snd (.var 0)))) .one) (fun 𝔐 _ => by have := fn 𝔐; rdd [this.app2])
      (fun 𝔐 _ c => (cl 𝔐 _ _).trans (by simp only [fst_pair, snd_pair]))
      (fun 𝔐 _ G G' c l => loc 𝔐 _ _ _ _ fun x' y' k k1 k2 => l _ (by rwa [fst_pair, snd_pair]) ((lt_succ_le _ _).mpr (pair_mono k1 k2)))) (.pair (.var 0) (.var 1))).cast fun _ _ _ _ => by rw [fst_pair, snd_pair]

/-- **Three arguments.** -/
def PfF.rec3 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N)
    (h : PfF (n := 4) (k := 0) fun 𝔐 _ v _ => T 𝔐 (Fnf.tv3 (v 3)) (v 0) (v 1) (v 2))
    (μ b : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N) (hμ : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => μ 𝔐 (v 0) (v 1) (v 2)) (hb : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => b 𝔐 (v 0) (v 1) (v 2))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 3 → 𝔐.N => F 𝔐 (v 0) (v 1) (v 2)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p q x, F 𝔐 p q x = T 𝔐 (F 𝔐) p q x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' p q x, (∀ p' q' y, μ 𝔐 p' q' y < μ 𝔐 p q x → p' ≤ b 𝔐 p q x → q' ≤ b 𝔐 p q x → y ≤ b 𝔐 p q x → G p' q' y = G' p' q' y) → T 𝔐 G p q x = T 𝔐 G' p q x) :
    PfF (n := 3) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) (v 2) :=
  (PfF.app2 (F := fun 𝔐 _ p c => F 𝔐 p (WeakBase.fst c) (WeakBase.snd c)) (.rec2 (F := fun 𝔐 _ p c => F 𝔐 p (WeakBase.fst c) (WeakBase.snd c)) (fun 𝔐 _ G p c => T 𝔐 (fun p x y => G p (RCA0.pair x y)) p (WeakBase.fst c) (WeakBase.snd c))
      ((PfF.app4 (n := 3) (k := 0) (F := fun 𝔐 _ p x y s => T 𝔐 (Fnf.tv3 s) p x y) h (.var 0) (.fst (.var 1)) (.snd (.var 1)) (.var 2)).cast fun _ _ _ _ => rfl)
      (fun 𝔐 _ p c => μ 𝔐 p (WeakBase.fst c) (WeakBase.snd c)) (fun 𝔐 _ p c => RCA0.pair (b 𝔐 p (WeakBase.fst c) (WeakBase.snd c)) (b 𝔐 p (WeakBase.fst c) (WeakBase.snd c)))
      (PfF.app3 (F := fun 𝔐 _ p x y => μ 𝔐 p x y) hμ (.var 0) (.fst (.var 1)) (.snd (.var 1)))
      (.pair (PfF.app3 (F := fun 𝔐 _ p x y => b 𝔐 p x y) hb (.var 0) (.fst (.var 1)) (.snd (.var 1))) (PfF.app3 (F := fun 𝔐 _ p x y => b 𝔐 p x y) hb (.var 0) (.fst (.var 1)) (.snd (.var 1)))) (fun 𝔐 _ => Fn.app3 (F := F 𝔐) (fn 𝔐) (.var 0) (by rdd) (by rdd))
      (fun 𝔐 _ p c => by have e := cl 𝔐 p (WeakBase.fst c) (WeakBase.snd c); simpa only [fst_pair, snd_pair] using e)
      (fun 𝔐 _ G G' p c l => loc 𝔐 _ _ _ _ _ fun p' x' y' k k1 k2 k3 => l _ _ (by rwa [fst_pair, snd_pair]) (k1.trans (by unfold RCA0.pair; exact le_add_self)) (pair_mono k2 k3))) (.var 0) (.pair (.var 1) (.var 2))).cast fun _ _ _ _ => by rw [fst_pair, snd_pair]

/-- F p x is computed from values F q y with y < x and q ≤ b p x. -/
def PfF.recp {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N → 𝔐.N)
    (h : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => T 𝔐 (Fnf.tv2 (v 2)) (v 0) (v 1))
    (b : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N) (hb : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => b 𝔐 (v 0) (v 1))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => F 𝔐 (v 0) (v 1)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p x, F 𝔐 p x = T 𝔐 (F 𝔐) p x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' p x, (∀ q y, y < x → q ≤ b 𝔐 p x → G q y = G' q y) → T 𝔐 G p x = T 𝔐 G' p x) :
    PfF (n := 2) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) :=
  .rec2 T h (fun _ _ _ x => x) (fun 𝔐 _ p x => b 𝔐 p x + x) (.var 1) (hb.add (.var 1)) fn cl fun 𝔐 _ G G' p x l => loc 𝔐 G G' p x fun q y a c => l q y a (c.trans le_self_add) (a.le.trans le_add_self)
/-- The same with the parameter fixed. -/
def PfF.recq {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N → 𝔐.N)
    (h : PfF (n := 3) (k := 0) fun 𝔐 _ v _ => T 𝔐 (Fnf.tv2 (v 2)) (v 0) (v 1))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => F 𝔐 (v 0) (v 1)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p x, F 𝔐 p x = T 𝔐 (F 𝔐) p x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' p x, (∀ y, y < x → G p y = G' p y) → T 𝔐 G p x = T 𝔐 G' p x) :
    PfF (n := 2) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) (v 1) :=
  .recp T h (fun _ _ p _ => p) (.var 0) fn cl fun 𝔐 _ G G' p x l => loc 𝔐 G G' p x fun y a => l p y a le_rfl
/-- One argument, with calls at smaller arguments. -/
def PfF.reco {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N)
    (h : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => T 𝔐 (Fnf.tv (v 1)) (v 0))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 1 → 𝔐.N => F 𝔐 (v 0)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] x, F 𝔐 x = T 𝔐 (F 𝔐) x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] G G' x, (∀ y, y < x → G y = G' y) → T 𝔐 G x = T 𝔐 G' x) :
    PfF (n := 1) (k := 0) fun 𝔐 _ v _ => F 𝔐 (v 0) :=
  .rec1 T h (fun _ _ x => x) (fun _ _ x => x) (.var 0) (.var 0) fn cl fun 𝔐 _ G G' x l => loc 𝔐 G G' x fun y a => l y a a

open Classical in
/-- **A relation with two arguments given by its clauses.** -/
def Pf.rec2 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → Prop} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (𝔐.N → 𝔐.N → Prop) → 𝔐.N → 𝔐.N → Prop)
    (h : Pf (n := 3) (k := 0) fun 𝔐 _ v _ => T 𝔐 (fun p x => Fnf.tv2 (v 2) p x = 1) (v 0) (v 1))
    (μ b : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N) (hμ : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => μ 𝔐 (v 0) (v 1)) (hb : PfF (n := 2) (k := 0) fun 𝔐 _ v _ => b 𝔐 (v 0) (v 1))
    (sig : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 2 → 𝔐.N => P 𝔐 (v 0) (v 1)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] p x, P 𝔐 p x ↔ T 𝔐 (P 𝔐) p x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] R R' p x, (∀ q y, μ 𝔐 q y < μ 𝔐 p x → q ≤ b 𝔐 p x → y ≤ b 𝔐 p x → (R q y ↔ R' q y)) → (T 𝔐 R p x ↔ T 𝔐 R' p x)) :
    Pf (n := 2) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0) (v 1) :=
  (Pf.eqF (PfF.rec2 (F := fun 𝔐 _ p x => if P 𝔐 p x then 1 else 0) (fun 𝔐 _ G p x => if T 𝔐 (fun q y => G q y = 1) p x then 1 else 0) (.ite h .one .zero) μ b hμ hb (fun 𝔐 _ => .ite (sig 𝔐) (.const _) (.const _))
    (fun 𝔐 _ p x => by
      have e (k x : 𝔐.N) : ((if P 𝔐 k x then (1 : 𝔐.N) else 0) = 1) = P 𝔐 k x := by by_cases c : P 𝔐 k x <;> simp [c, one_ne.symm]
      simp only [e, ← cl]) fun 𝔐 _ G G' p x l => by simp only [loc 𝔐 (fun k x => G k x = 1) (fun k x => G' k x = 1) p x fun q y a c d => by rw [l q y a c d]]) .one).cast fun 𝔐 _ v _ => by
    by_cases c : P 𝔐 (v 0) (v 1) <;> simp [c, one_ne.symm]

end
end
end LogicUnity.CrossRepo.WeakBase.Fnf
