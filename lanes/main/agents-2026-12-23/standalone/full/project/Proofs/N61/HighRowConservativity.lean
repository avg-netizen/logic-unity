-- Origin: logic-lineages, module Proofs.N61.HighRowConservativity; 106 of 120 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Veblen
import Proofs.N61.StrictRows

/-! # HighRowConservativity

5 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`lower_rows_conservative_through`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

noncomputable def eraseAbove (k : ℕ) (A : ℕ → Prop) : Matrix → Matrix
  | .row j i l =>
    if j ≤ k then .row j i l else if A j then .eqn i l else .neg (.eqn i i)
  | .neg p => .neg (eraseAbove k A p)
  | .conj p q => .conj (eraseAbove k A p) (eraseAbove k A q)
  | p => p

theorem eraseAbove_scope (k : ℕ) (A : ℕ → Prop) {n : ℕ} {p : Matrix} (hp : p.inScope n) :
    (eraseAbove k A p).inScope n := by
  induction p with
  | eqn i j | le i j | add i j l => exact hp
  | row j i l =>
    unfold eraseAbove
    split
    · exact hp
    · split
      · exact hp
      · exact ⟨hp.1,hp.1⟩
  | neg p ih => exact ih hp
  | conj p q ih ih' => exact ⟨ih hp.1,ih' hp.2⟩

theorem eraseAbove_eval {R S : Rows} {A B : ℕ → Prop} {additive : Bool} {c : Ord} {k : ℕ}
    (hAllow : ∀ j ≤ k, A j ↔ B j)
    (hLow : ∀ j ≤ k, ∀ x < c, ∀ y < c, R j x y ↔ S j x y)
    (hHigh : ∀ j, k < j → A j → ∀ x < c, ∀ y < c, R j x y ↔ x=y)
    {n : ℕ} (p : Matrix) (hp : p.inScope n) (v : ℕ → Ord) (hv : ∀ i < n, v i < c) :
    p.eval R A additive v ↔ (eraseAbove k A p).eval S B additive v := by
  induction p with
  | eqn i j | le i j | add i j l => rfl
  | row j i l =>
    by_cases hJ : j ≤ k
    · simpa only [eraseAbove,if_pos hJ,Matrix.eval] using
        and_congr (hAllow j hJ) (hLow j hJ _ (hv i hp.1) _ (hv l hp.2))
    · by_cases ha : A j
      · simpa [eraseAbove,hJ,ha,Matrix.eval] using
          hHigh j (lt_of_not_ge hJ) ha _ (hv i hp.1) _ (hv l hp.2)
      · simp [eraseAbove,hJ,ha,Matrix.eval]
  | neg p ih => exact not_congr (ih hp)
  | conj p q ih ih' => exact and_congr (ih hp.1) (ih' hp.2)

theorem eraseAbove_sigma {R S : Rows} {A B : ℕ → Prop} {additive : Bool} {c d : Ord} {k : ℕ}
    (hd : d ≤ c) (hAllow : ∀ j ≤ k, A j ↔ B j)
    (hLow : ∀ j ≤ k, ∀ x < c, ∀ y < c, R j x y ↔ S j x y)
    (hHigh : ∀ j, k < j → A j → ∀ x < c, ∀ y < c, R j x y ↔ x=y)
    (p : Matrix) (blocks : List ℕ) (n : ℕ) (v : ℕ → Ord)
    (hp : p.inScope (blocks.sum+n)) (hv : ∀ i < n, v i < c) :
    sigma R A additive d p blocks v ↔ sigma S B additive d (eraseAbove k A p) blocks v := by
  induction blocks generalizing n v with
  | nil =>
    exact eraseAbove_eval hAllow hLow hHigh p (by simpa using hp) v hv
  | cons m ks ih =>
    have he : (m::ks).sum+n=ks.sum+(m+n) := by simp; omega
    apply exists_congr
    intro w
    apply and_congr_right
    intro hw
    apply not_congr
    exact ih (m+n) (push m w v) (he ▸ hp)
      (push_below hv fun i => (hw i).trans_le hd)
where
  push_below {c : Ord} {m n : ℕ} {v : ℕ → Ord} {w : Fin m → Ord}
      (hV : ∀ i < n, v i < c) (hw : ∀ j, w j < c) :
      ∀ i < m+n, push m w v i < c := by
    intro i hi
    unfold push
    split
    · exact hw _
    · exact hV _ (by omega)

theorem lower_rows_conservative_through {R S : Rows} {A : ℕ → Prop} {additive : Bool}
    {K : ℕ} (hR : presents A additive R) (hS : presents (· ≤ K) additive S)
    (hAllow : ∀ j ≤ K, A j) (t : Ord)
    (hThreshold : ∀ j, K < j → A j → ∀ x y, x < y → R j x y → t ≤ x) :
    ∀ c ≤ Order.succ t, ∀ j ≤ K, ∀ a, R j a c ↔ S j a c := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro hc j hj a
    have low : ∀ j ≤ K, ∀ x < c, ∀ y < c, R j x y ↔ S j x y := by
      intro j hj x _ y hy
      exact ih y hy (hy.le.trans hc) j hj x
    have highR : ∀ j, K < j → A j → ∀ x < c, ∀ y < c, R j x y ↔ x=y := by
      intro j hj hA x _ y hy
      have hyt : y ≤ t := Order.lt_succ_iff.mp (hy.trans_le hc)
      have hJ : 0 < j := Nat.zero_lt_of_lt hj
      refine ⟨fun h => ?_,fun he => he ▸ row_reflexive hR hJ hA _⟩
      by_contra he
      have HH := lt_of_le_of_ne (presented_row_le hR hA h) he
      exact (HH.trans_le hyt).not_ge (hThreshold j hj hA x y HH h)
    have highS : ∀ j, K < j → j ≤ K → ∀ x < c, ∀ y < c, S j x y ↔ x=y :=
      fun _ hj hJ => False.elim (hj.not_ge hJ)
    have allow : ∀ j ≤ K, A j ↔ j ≤ K := fun j hj => iff_of_true (hAllow j hj) hj
    rcases Nat.eq_zero_or_pos j with rfl|hPos
    · exact (hR.1 _ _).trans (hS.1 _ _).symm
    · rw [hR.2 j hPos (hAllow j hj),hS.2 j hPos hj]
      apply and_congr_right
      intro hac
      constructor
      · intro H ks hK n p hp v hv
        have hV : ∀ i < n, v i < c := fun i hi => (hv i hi).trans_le hac
        have he₁ := eraseAbove_sigma (additive := additive) hac (fun j hj => (allow j hj).symm)
          (fun j hj x hx y hy => (low j hj x hx y hy).symm) highS p ks n v hp hV
        have he₂ := eraseAbove_sigma (additive := additive) le_rfl (fun j hj => (allow j hj).symm)
          (fun j hj x hx y hy => (low j hj x hx y hy).symm) highS p ks n v hp hV
        exact he₁.trans ((H ks hK n _ (eraseAbove_scope K _ hp) v hv).trans he₂.symm)
      · intro H ks hK n p hp v hv
        have hV : ∀ i < n, v i < c := fun i hi => (hv i hi).trans_le hac
        have he₁ := eraseAbove_sigma (additive := additive) hac allow low highR p ks n v hp hV
        have he₂ := eraseAbove_sigma (additive := additive) le_rfl allow low highR p ks n v hp hV
        exact he₁.trans ((H ks hK n _ (eraseAbove_scope K _ hp) v hv).trans he₂.symm)

end Proofs.N61
