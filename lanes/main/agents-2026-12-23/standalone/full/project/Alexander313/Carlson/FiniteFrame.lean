-- Origin: alexander-open-problems-results, module Alexander313.Carlson.FiniteFrame; 41 of 129 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Mathlib.Logic.Encodable.Pi
import Mathlib.Tactic.DeriveEncodable
import Alexander313.Carlson.FiniteRelabeling

/-! # FiniteFrame

4 of the 13 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.FiniteRelabeling:
`toFinOfNonempty`, `toFinOfNonempty_invFun_strictMono`.
-/

noncomputable section

namespace Alexander313.Carlson

variable {α : Type*} [LinearOrder α]

namespace FiniteRelabeling

/-- Relabel a finite frame by its increasing ranks, reserving the last label
for points outside the frame. The ambient type only needs to be nonempty;
the frame itself may be empty. -/
def toFin (S : Finset α) [Nonempty α] : FiniteRelabeling S (Fin (S.card + 1)) where
  toFun x := if hx : x ∈ S then
    ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩).castSucc
    else Fin.last S.card
  invFun i := if hi : i.val < S.card then
    S.orderEmbOfFin rfl ⟨i.val, hi⟩
    else Classical.choice inferInstance
  left_inv := by
    intro x hx
    simp only [dif_pos hx, Fin.val_castSucc]
    rw [dif_pos (((S.orderIsoOfFin rfl).symm ⟨x, hx⟩).isLt)]
    exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)
  mono := by
    intro x hx y hy hxy
    simp only [dif_pos hx, dif_pos hy]
    exact Fin.castSucc_lt_castSucc_iff.mpr ((S.orderIsoOfFin rfl).symm.strictMono hxy)

/-- A nonempty frame can use exactly its cardinality as its label bound.
Every finite label is then a genuine increasing rank in the frame. -/
def toFinOfNonempty (S : Finset α) (hne : S.Nonempty) :
    FiniteRelabeling S (Fin S.card) where
  toFun x := if hx : x ∈ S then
    (S.orderIsoOfFin rfl).symm ⟨x, hx⟩
    else ⟨0, Finset.card_pos.mpr hne⟩
  invFun := S.orderEmbOfFin rfl
  left_inv := by
    intro x hx
    simp only [dif_pos hx]
    exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)
  mono := by
    intro x hx y hy hxy
    simp only [dif_pos hx, dif_pos hy]
    exact (S.orderIsoOfFin rfl).symm.strictMono hxy

@[simp] theorem toFinOfNonempty_invFun (S : Finset α) (hne : S.Nonempty) :
    (toFinOfNonempty S hne).invFun = S.orderEmbOfFin rfl := rfl

/-- The inverse map of an exact finite relabeling is globally increasing. -/
theorem toFinOfNonempty_invFun_strictMono (S : Finset α) (hne : S.Nonempty) :
    StrictMono (toFinOfNonempty S hne).invFun :=
  (S.orderEmbOfFin rfl).strictMono

end FiniteRelabeling

end Alexander313.Carlson

end
