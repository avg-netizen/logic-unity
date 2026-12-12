import LogicUnity.Lanes.AstraC4.TernaryDescentDegree
import LogicUnity.Lanes.AstraC4.FilteredDifferenceDegree

/-! Transfer difference-word vanishing to the full homogeneous matrices. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix DifferenceSpace

noncomputable section

/-- A first binary difference kills the homogeneous coordinate. If leading
words with at least `k` differences vanish, the full marked degree is at most `k`. -/
theorem bitDegree_of_leading_word_zero {d : ℕ} (I : MatrixInterp d) (k : ℕ)
    (localZero : ∀ w : List Bool, k ≤ w.count true →
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin w = 0) :
    BitDegree I k := by
  let F := (I.mat .f).mulVecLin
  let E := (I.mat .t - I.mat .f).mulVecLin
  let f := (leading I .f).mulVecLin
  let e := (leading I .t - leading I .f).mulVecLin
  let S := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d+1) => ℝ) (Fin.last d)).ker
  have lastF (x) : F x (Fin.last d) = x (Fin.last d) := last_mulVec I .f x
  have lastE (x) : E x (Fin.last d) = 0 := by
    change ((I.mat .t - I.mat .f) *ᵥ x) (Fin.last d) = 0
    simp [Matrix.sub_mulVec,last_mulVec]
  have firstF (x) (hx : x (Fin.last d) = 0) : firstCoords (F x) = f (firstCoords x) :=
    first_mulVec I .f hx
  have firstE (x) (hx : x (Fin.last d) = 0) : firstCoords (E x) = e (firstCoords x) := by
    change firstCoords ((I.mat .t - I.mat .f) *ᵥ x) =
      (leading I .t - leading I .f) *ᵥ firstCoords x
    rw [Matrix.sub_mulVec, map_sub, first_mulVec I _ hx, first_mulVec I _ hx, Matrix.sub_mulVec]
  have enters (x) (w : List Bool) (hw : 1 ≤ w.count true) : word F E w x ∈ S := by
    change word F E w x (Fin.last d) = 0
    induction w with
    | nil => simp at hw
    | cons b w ih =>
      cases b
      · simpa only [word_cons, if_false, Bool.false_eq_true, Module.End.mul_apply, lastF] using
          ih (by simpa using hw)
      · simpa only [word_cons, if_true, Module.End.mul_apply] using lastE (word F E w x)
  have restrictWord (x) (hx : x ∈ S) (w : List Bool) :
      word F E w x ∈ S ∧ firstCoords (word F E w x) = word f e w (firstCoords x) := by
    induction w with
    | nil => simpa using hx
    | cons b w ih =>
      have hw : word F E w x (Fin.last d) = 0 := ih.1
      cases b
      · change F (word F E w x) (Fin.last d) = 0 ∧
          firstCoords (F (word F E w x)) = f (word f e w (firstCoords x))
        exact ⟨(lastF _).trans hw,(firstF _ hw).trans (congrArg f ih.2)⟩
      · change E (word F E w x) (Fin.last d) = 0 ∧
          firstCoords (E (word F E w x)) = e (word f e w (firstCoords x))
        exact ⟨lastE _, (firstE _ hw).trans (congrArg e ih.2)⟩
  have kills (x) (hx : x ∈ S) (w : List Bool) (hw : k ≤ w.count true) : word F E w x = 0 := by
    obtain ⟨hl,hf⟩ := restrictWord x hx w
    have hz : firstCoords (word F E w x) = 0 := hf.trans (by rw [localZero w hw]; rfl)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hl
    · exact congrFun hz j
  apply (degreeLE_iff_bitDegree I k).mp
  intro w hw
  have zero := word_mem_then_zero F E (rightMarkerColumn I) S 1 k
    (enters _) kills w (by omega)
  change leftMarkerFunctional I (word F E w (rightMarkerColumn I)) = 0
  rw [zero, map_zero]

end
end LogicUnity.Lanes.AstraC4
