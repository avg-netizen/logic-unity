-- Origin: logic-lineages, module Proofs.N61.AdditiveSuccessor; 48 of 254 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Principal
import Proofs.N61.IV6Levels
import Proofs.N61.ZeroLanguage

/-! # AdditiveSuccessor

5 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`row_reflexive`, `finite_sup_lt`, `rowOne_right_at_limit`, `rowOne_strict_principal`,
`positive_of_strict_rowOne`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

theorem row_reflexive {R : Rows} {A : ℕ → Prop} {additive : Bool} (hR : presents A additive R)
    {k : ℕ} (hk : 0 < k) (hA : A k) (a : Ord) : R k a a :=
  (hR.2 k hk hA a a).mpr ⟨le_rfl,fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem finite_sup_lt {a : Ord} (ha : 0 < a) {n : ℕ} (w : Fin n → Ord)
    (hw : ∀ i, w i < a) : Finset.univ.sup w < a := by
  apply (Finset.sup_lt_iff (by exact ha)).mpr
  exact fun i _ => hw i

theorem rowOne_right_at_limit {R : Rows} {A : ℕ → Prop} {additive : Bool} (hR : presents A additive R)
    (hA : A 1) {a b : Ord} (hab : a < b)
    (hLim : ∀ p < b, ∃ d < b, p < d)
    (h : ∀ d, a ≤ d → d < b → R 1 a d) : R 1 a b := by
  refine (hR.2 1 Nat.one_pos hA a b).mpr ⟨hab.le,fun ks hks n p hp v hv => ?_⟩
  refine ⟨one_block_up hab.le p ks hks v,?_⟩
  intro hS
  rcases ks with (_|⟨k,(_|⟨l,ls⟩)⟩)
  · exact hS
  · obtain ⟨w,hw,hW⟩ := hS
    obtain ⟨d,hd,hMax⟩ := hLim (max a (Finset.univ.sup w))
      (max_lt hab (finite_sup_lt ((zero_le : 0 ≤ a).trans_lt hab) w hw))
    have hAd : a ≤ d := (le_max_left _ _).trans hMax.le
    have hD := (hR.2 1 Nat.one_pos hA a d).mp (h d hAd hd)
    apply (hD.2 [k] (by simp) n p hp v hv).mpr
    exact ⟨w,fun i => (Finset.le_sup (f := w) (Finset.mem_univ i)).trans_lt
      ((le_max_right _ _).trans_lt hMax),hW⟩
  · simp at hks

theorem rowOne_strict_principal {R : Rows} {A : ℕ → Prop} (hR : presents A true R)
    (hA : A 1) {a b : Ord} (hab : a < b) (h : R 1 a b) : IsPrincipal (· + ·) a := by
  apply isPrincipal_add_iff_add_lt_ne_self.mpr
  intro i hi j hj hij
  let p : Matrix := .neg (.add 1 2 0)
  let v : ℕ → Ord := fun k => if k = 0 then i else j
  have hV : ∀ k < 2, v k < a := by
    intro k _
    unfold v
    split <;> assumption
  have hp : p.inScope ([1].sum+2) := by simp [p,Matrix.inScope]
  have hs : sigma R A true b p [1] v := by
    refine ⟨fun _ => a,fun _ => hab,?_⟩
    simp [sigma,p,Matrix.eval,v,hij]
  obtain ⟨w,hw,hW⟩ := ((hR.2 1 Nat.one_pos hA a b).mp h).2 [1] (by simp) 2 p hp v hV |>.mpr hs
  have he : i+j = w 0 := by simpa [sigma,p,Matrix.eval,v] using hW
  exact (hw 0).ne (he.symm.trans hij)

theorem positive_of_strict_rowOne {R : Rows} {A : ℕ → Prop} {additive : Bool}
    (hR : presents A additive R) (hA : A 1) {a b : Ord} (hab : a < b) (h : R 1 a b) : 0 < a := by
  by_contra! ha
  have e : a = 0 := le_antisymm ha zero_le
  subst a
  exact zero_row_strict_impossible hR Nat.one_pos hA hab h

end Proofs.N61
