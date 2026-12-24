import LogicUnity.CrossRepo.RoadMixedRecogNot
import LogicUnity.CrossRepo.RoadMixedRecogWqo
import RoadMixedRecogProg

/-!
# Recognized Mixed tapes, part 8: the theorems on tapes

`kept U`: the rows of the forest F* of the source that the parser of the library finds for U, with depth, label and mark. `SCov U V` (U ⊑* V): there is a map of these rows (`IsMapS`).
**`not_less`** (Theorem A): for recognized tapes U ⊑* V excludes V ≺ U. **`scov_wqo`** (Theorem B): ⊑* is a well-quasi-order. `scovB`: a program, **`scovB_iff`**.
Here the forest comes from the source, not from the entries of the rows. Values and their order only.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open LogicUnity.CrossRepo.BOPath.Above.Product (epsStep)
open LogicUnity.CrossRepo.MixedRows (Lab L1)

/-- The source that the parser finds. -/
def src (U : Pat) : Mixed := source (epsStep 5) U
theorem src_legal {U : Pat} (h : Rec U) : (src U).legal := LogicUnity.CrossRepo.RoadFiniteProof.Aud.source_legal_free h
def kept (U : Pat) : Ms := fs 0 (fr (src U))
/-- **U ⊑\* V.** -/
def SCov (U V : Pat) : Prop := ∃ f, IsMapS (kept U) (kept V) f
theorem SCov.refl (U : Pat) : SCov U U := ⟨id, .refl _⟩
theorem SCov.trans {U V W : Pat} : SCov U V → SCov V W → SCov U W := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.trans k⟩
theorem scov_iff {U V : Pat} : SCov U V ↔ Inc .top (fr (src U)) (fr (src V)) := maps_iff
/-- **Theorem A.** For recognized tapes U ⊑* V excludes V ≺ U. -/
theorem not_less {U V : Pat} (hU : Rec U) (hV : Rec V) (h : SCov U V) : ¬ Less V U := fun k =>
  fr_le (src_legal hU) (src_legal hV) (scov_iff.mp h) (by
    have k : cmpExpr ((src V).toExpr 0) ((src U).toExpr 0) = .lt := k
    show cmpExpr ((src U).toExpr 0) ((src V).toExpr 0) = .gt
    rw [L1.skew, k]; rfl)
/-- **Theorem B.** ⊑* is a well-quasi-order. -/
theorem scov_wqo : WellQuasiOrdered SCov := fun f => by
  obtain ⟨i, j, l, h⟩ := fr_wqo fun n => src (f n)
  exact ⟨i, j, l, scov_iff.mpr h⟩
/-- **The program.** -/
def scovB (U V : Pat) : Bool := covB (kept U) (kept V)
theorem scovB_iff (U V : Pat) : scovB U V = true ↔ SCov U V := covB_iff _ _
instance (U V : Pat) : Decidable (SCov U V) := decidable_of_iff _ (scovB_iff U V)

/-- The two sources of `same_read`, which have the same list `read`, are told apart: neither forest goes into the other. -/
theorem W_apart : ¬ Inc .top (fr (W 0)) (fr (W 1)) ∧ ¬ Inc .top (fr (W 1)) (fr (W 0)) := by
  rw [← remS_iff, ← remS_iff]; exact ⟨by decide +kernel, by decide +kernel⟩
#print axioms not_less
#print axioms scov_wqo
#print axioms scovB_iff
end LogicUnity.CrossRepo.MixedRecog
