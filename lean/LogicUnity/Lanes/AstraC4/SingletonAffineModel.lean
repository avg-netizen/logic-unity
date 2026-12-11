import LogicUnity.Lanes.AstraC4.SingletonAffineWords
import LogicUnity.Lanes.AstraC3.PaddedMoment

/-! A marked split model whose empty-tail offset has its own mixed cutoff. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

/-- Offset coefficients share both masks across every tail. Tail coefficients
record the change from the original right-marker column. -/
inductive SingletonAffineKey where
  | offset (left right : List Bool)
  | tail (suffix left right : List Bool)
  deriving DecidableEq

private def affineKeep (a b : ℕ) (l r : List Bool) : Bool :=
  decide (l.count true < a ∨ r.count true < b)

private def affineMaskTerms {κ : Type} (k j a b : ℕ) (p : List Bool)
    (key : List Bool → List Bool → κ) : List (κ × ℕ) :=
  (allMasks k).flatMap fun l => (allMasks j).flatMap fun r =>
    if fitsB l (p.take k) && fitsB r (p.drop k) && affineKeep a b l r then
      [(key l r, 1)] else []

/-- The offset uses cutoff `(a,b+1)`. The tail change uses `(a,b)`. -/
def singletonAffineTerms (k j a b : ℕ) (e : PadPoint) : List (SingletonAffineKey × ℕ) :=
  affineMaskTerms k j a (b+1) e.prefixBits .offset ++
    if e.tailBits.isEmpty then [] else
      affineMaskTerms k j a b e.prefixBits (.tail e.tailBits)

/-- The split is inside the binary prefix; both original markers are retained. -/
def singletonAffineWord (k : ℕ) (middle : List Sym) (e : PadPoint) : List Sym :=
  [.lmark] ++ binWord (e.prefixBits.take k) ++ middle ++
    binWord (e.prefixBits.drop k) ++ binWord e.tailBits ++ [.rmark]

noncomputable section

private def affineMaskValue (k j : ℕ) (p : List Bool)
    (f : List Bool → List Bool → ℝ) : ℝ :=
  ((allMasks k).map fun l => if fitsB l (p.take k) then
    ((allMasks j).map fun r => if fitsB r (p.drop k) then f l r else 0).sum else 0).sum

private theorem value_flatMap {α κ : Type} (v : κ → ℝ) (xs : List α)
    (f : α → List (κ × ℕ)) :
    valueOfTerms v (xs.flatMap f) = (xs.map fun x => valueOfTerms v (f x)).sum := by
  induction xs with
  | nil => simp [valueOfTerms]
  | cons x xs ih =>
    simp only [List.flatMap_cons, valueOfTerms, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

private theorem affineMaskTerms_value {κ : Type} (k j a b : ℕ) (p : List Bool)
    (key : List Bool → List Bool → κ) (v : κ → ℝ)
    (zero : ∀ l r, a ≤ l.count true → b ≤ r.count true → v (key l r) = 0) :
    valueOfTerms v (affineMaskTerms k j a b p key) =
      affineMaskValue k j p (fun l r => v (key l r)) := by
  unfold affineMaskTerms affineMaskValue
  rw [value_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  rw [value_flatMap]
  by_cases hl : fitsB l (p.take k) = true
  · simp only [hl, if_true, Bool.true_and]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    by_cases hr : fitsB r (p.drop k) = true
    · simp only [hr, if_true, Bool.true_and]
      by_cases hk : affineKeep a b l r = true
      · simp [hk, valueOfTerms]
      · have counts : a ≤ l.count true ∧ b ≤ r.count true := by
          simpa [affineKeep, not_or, Nat.not_lt] using hk
        simp [hk, valueOfTerms, zero l r counts.1 counts.2]
    · simp [hr, valueOfTerms]
  · simp [hl, valueOfTerms]

private theorem affineMaskValue_add (k j : ℕ) (p : List Bool)
    (f g : List Bool → List Bool → ℝ) :
    affineMaskValue k j p (fun l r => f l r + g l r) =
      affineMaskValue k j p f + affineMaskValue k j p g := by
  unfold affineMaskValue
  have inner (l : List Bool) :
      ((allMasks j).map fun r => if fitsB r (p.drop k) then f l r + g l r else 0).sum =
        ((allMasks j).map fun r => if fitsB r (p.drop k) then f l r else 0).sum +
        ((allMasks j).map fun r => if fitsB r (p.drop k) then g l r else 0).sum := by
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro r _
    split <;> simp
  simp_rw [inner]
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro l _
  split <;> simp

/-- A leading split bound yields a marked model with a constrained offset.
The affine part is represented by mask coefficients, with one extra right
difference in its cutoff. -/
theorem singleton_affine_model_of_leading_split (I : MatrixInterp 4)
    (middle : List Sym) (k j a b : ℕ)
    (zero : ∀ (x : Fin 4 → ℝ) (l r : List Bool), a ≤ l.count true → b ≤ r.count true →
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin l
        ((I.eval middle).submatrix Fin.castSucc Fin.castSucc *ᵥ
          word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin r x) = 0) :
    PadModelFor I (k+j) 0 (fun _ => true) (singletonAffineTerms k j a b)
      (singletonAffineWord k middle) := by
  let base (l r : List Bool) := fullSplitCoefficient I middle [.rmark] l r
  let gap (s l r : List Bool) :=
    fullSplitCoefficient I middle (binWord s ++ [.rmark]) l r - base l r
  let value : SingletonAffineKey → ℝ
    | .offset l r => base l r
    | .tail s l r => gap s l r
  refine ⟨value, ?_⟩
  intro e hp _ _
  have expansion (s : List Bool) :
      I.eval (singletonAffineWord k middle ⟨e.prefixBits, [], s⟩) 0 4 =
        affineMaskValue k j e.prefixBits
          (fun l r => fullSplitCoefficient I middle (binWord s ++ [.rmark]) l r) := by
    simpa [singletonAffineWord, affineMaskValue, hp, List.append_assoc] using
      fullSplit_value_expand I middle (binWord s ++ [.rmark])
        (e.prefixBits.take k) (e.prefixBits.drop k)
  have offsetValue : valueOfTerms value
      (affineMaskTerms k j a (b+1) e.prefixBits .offset) =
        affineMaskValue k j e.prefixBits base := by
    apply affineMaskTerms_value
    exact fun l r hl hr => fullSplitCoefficient_zero_of_leading I middle a b zero _ l r hl hr
  have tailValue : valueOfTerms value
      (affineMaskTerms k j a b e.prefixBits (.tail e.tailBits)) =
        affineMaskValue k j e.prefixBits (gap e.tailBits) := by
    apply affineMaskTerms_value
    exact fun l r hl hr => fullSplitCoefficient_gap_zero_of_leading I middle a b zero _ _ l r hl hr
  have ext : I.eval (singletonAffineWord k middle e) 0 4 =
      affineMaskValue k j e.prefixBits base +
        affineMaskValue k j e.prefixBits (gap e.tailBits) := by
    rw [← affineMaskValue_add]
    simpa [singletonAffineWord, gap, base, add_sub_cancel_left] using expansion e.tailBits
  by_cases ht : e.tailBits = []
  · have hgap : gap [] = 0 := by funext l r; simp [gap, base, binWord]
    have hz : affineMaskValue k j e.prefixBits 0 = 0 := by simp [affineMaskValue]
    rw [ht, hgap, hz, add_zero] at ext
    simpa [singletonAffineTerms, ht, valueOfTerms] using ext.trans offsetValue.symm
  · have hn : e.tailBits.isEmpty = false := Bool.eq_false_iff.mpr (by simpa using ht)
    rw [singletonAffineTerms]
    simp only [hn, Bool.false_eq_true, if_false, valueOfTerms, List.map_append, List.sum_append]
    exact ext.trans (congrArg₂ (· + ·) offsetValue.symm tailValue.symm)

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.singleton_affine_model_of_leading_split
