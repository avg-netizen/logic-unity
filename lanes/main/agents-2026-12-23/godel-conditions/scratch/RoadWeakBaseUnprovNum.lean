import LogicUnity.CrossRepo.RoadWeakBaseUnprovCode
import LogicUnity.CrossRepo.RoadWeakBasePitSen

/-!
# WEAK BASE: the codes of formulas are standard numbers

`cN φ`, `oN ψ`: the number of the code of a sentence φ, and of ψ with its variable open, as natural numbers. **`L_cN`**, `L_oN`: in every model of RCA₀ the codes `cS φ`, `go nil ψ` are the values of these numbers. The codes are made with `cons` and the numbers of the nodes only (`v_cons`, `v_nd`).
-/

namespace LogicUnity.CrossRepo.WeakBase.Unprov
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Gtz.Std

set_option autoImplicit false
variable {𝔐 : Model.{0}} [RCA0 𝔐] {n k : ℕ}

/-- The value of a natural number in a model. -/
def V𝔐 (𝔐 : Model.{0}) [RCA0 𝔐] (x : standard.N) : 𝔐.N := L (show ℕ from x)
theorem L_stN : ∀ j : ℕ, (L j : standard.N) = (show standard.N from j)
  | 0 => L_zero
  | j+1 => by rw [L_succ, L_stN j]; rfl
theorem v_L (j : ℕ) : V𝔐 𝔐 (L j) = L j := by rw [L_stN]; rfl
theorem v_zero : V𝔐 𝔐 0 = 0 := L_zero
theorem v_cons (x y : standard.N) : V𝔐 𝔐 (cons x y) = cons (V𝔐 𝔐 x) (V𝔐 𝔐 y) := by
  have e : (cons x y : standard.N) = (((show ℕ from x) + (show ℕ from y)) * ((show ℕ from x) + (show ℕ from y)) + (show ℕ from x) + 1 : ℕ) := rfl
  rw [V𝔐, e]
  simp only [V𝔐, L, cons, RCA0.pair]
  push_cast; rfl
theorem v_nd (j : ℕ) (x y : standard.N) : V𝔐 𝔐 (nd j x y) = nd j (V𝔐 𝔐 x) (V𝔐 𝔐 y) := by
  change V𝔐 𝔐 (cons (L j) (cons x y)) = cons (L j) (cons _ _)
  rw [v_cons, v_cons, v_L]
theorem v_cT {e : Fin n → standard.N} (t : Syn.Tm n) : V𝔐 𝔐 (cT e t) = cT (fun i => V𝔐 𝔐 (e i)) t := by
  induction t with
  | var => rfl
  | zero => simp only [cT, v_nd, v_zero]
  | one => simp only [cT, v_nd, v_zero]
  | add _ _ a b => simp only [cT, v_nd, a, b]
  | mul _ _ a b => simp only [cT, v_nd, a, b]
theorem v_cF (φ : Fml Syn.Tm n k) : ∀ (e : Fin n → ℕ → standard.N) (d : ℕ), V𝔐 𝔐 (cF e d φ) = cF (fun i j => V𝔐 𝔐 (e i j)) d φ ∧ V𝔐 𝔐 (ng (cF e d φ)) = ng (cF (fun i j => V𝔐 𝔐 (e i j)) d φ) := by
  induction φ with
  | eq s t => intro e d; simp only [cF, ng_Eq, v_nd, v_cT, and_self]
  | lt s t => intro e d; simp only [cF, ng_Ex, ng_Eq, v_nd, v_cT, v_L, v_zero, and_self]
  | mem => intro e d; simp only [cF, ng_Ne, v_nd, v_zero, and_self]
  | not φ a => intro e d; simp only [cF, ng_ng_cF]; exact (a e d).symm
  | and φ ψ a b => intro e d; simp only [cF, ng_An, v_nd, a e d, b e d, and_self]
  | all φ a =>
    intro e d
    have h : (fun i j => V𝔐 𝔐 ((Fin.cons (bnd d) e : Fin _ → ℕ → standard.N) i j)) = Fin.cons (bnd d) fun i j => V𝔐 𝔐 (e i j) := by
      funext i j
      induction i using Fin.cases with
      | zero => simp only [Fin.cons_zero, bnd, v_nd, v_L, v_zero]
      | succ i => rfl
    have q := a (Fin.cons (bnd d) e) (d+1)
    rw [h] at q
    simp only [cF, ng_Al, v_nd, q, v_zero, and_self]
  | allS φ a => intro e d; exact a e d

/-- **The number of the code of a sentence.** -/
noncomputable def cN (φ : Sentence) : ℕ := (cS φ : standard.N)
/-- **The number of the code of a formula with its variable open.** -/
noncomputable def oN (ψ : Fml Syn.Tm 1 0) : ℕ := (go nil ψ : standard.N)
/-- **In every model the code of φ is the value of this number.** -/
theorem L_cN (φ : Sentence) : (L (cN φ) : 𝔐.N) = cS φ := by
  refine (v_cF φ _ _).1.trans (congrArg (cF · 0 φ) (funext fun i => i.elim0))
theorem L_oN (ψ : Fml Syn.Tm 1 0) : (L (oN ψ) : 𝔐.N) = go nil ψ := by
  refine (v_cF ψ _ _).1.trans (congrArg (cF · 1 ψ) (funext fun i => funext fun j => ?_))
  induction i using Fin.cases with
  | zero => simp only [Fin.cons_zero, bnd, v_nd, v_L, v_zero]
  | succ i => exact i.elim0
end LogicUnity.CrossRepo.WeakBase.Unprov
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.L_oN
