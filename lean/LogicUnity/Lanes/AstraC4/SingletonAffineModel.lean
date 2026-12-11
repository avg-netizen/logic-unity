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

private def affineMaskTerms {κ : Type} (k j : ℕ) (keep : List Bool → List Bool → Bool)
    (p : List Bool)
    (key : List Bool → List Bool → κ) : List (κ × ℕ) :=
  (allMasks k).flatMap fun l => (allMasks j).flatMap fun r =>
    if fitsB l (p.take k) && fitsB r (p.drop k) && keep l r then
      [(key l r, 1)] else []

private def affineTermsWith (k j : ℕ) (offset tail : List Bool → List Bool → Bool)
    (e : PadPoint) : List (SingletonAffineKey × ℕ) :=
  affineMaskTerms k j offset e.prefixBits .offset ++
    if e.tailBits.isEmpty then [] else
      affineMaskTerms k j tail e.prefixBits (.tail e.tailBits)

/-- The offset uses cutoff `(a,b+1)`. The tail change uses `(a,b)`. -/
def singletonAffineTerms (k j a b : ℕ) (e : PadPoint) : List (SingletonAffineKey × ℕ) :=
  affineTermsWith k j (affineKeep a (b+1)) (affineKeep a b) e

private def jointKeep (shift : ℕ) (cuts : List (ℕ × ℕ)) (l r : List Bool) : Bool :=
  cuts.all fun p => affineKeep p.1 (p.2 + shift) l r

/-- Keep a mask only if it survives every cutoff, with the one-step right
shift applied to offsets but not to anchored tails. -/
def singletonJointAffineTerms (k j : ℕ) (cuts : List (ℕ × ℕ))
    (e : PadPoint) : List (SingletonAffineKey × ℕ) :=
  affineTermsWith k j (jointKeep 1 cuts) (jointKeep 0 cuts) e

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

private theorem affineMaskTerms_value {κ : Type} (k j : ℕ)
    (keep : List Bool → List Bool → Bool) (p : List Bool)
    (key : List Bool → List Bool → κ) (v : κ → ℝ)
    (zero : ∀ l r, keep l r = false → v (key l r) = 0) :
    valueOfTerms v (affineMaskTerms k j keep p key) =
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
      by_cases hk : keep l r = true
      · simp [hk, valueOfTerms]
      · simp [hk, valueOfTerms, zero l r (Bool.eq_false_iff.mpr hk)]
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

/-- The actual full marked coefficients used in the affine model. -/
def singletonAffineCoeff (I : MatrixInterp 4) (middle : List Sym) : SingletonAffineKey → ℝ
  | .offset l r => fullSplitCoefficient I middle [.rmark] l r
  | .tail t l r => fullSplitCoefficient I middle (binWord t ++ [.rmark]) l r -
      fullSplitCoefficient I middle [.rmark] l r

private theorem affine_eval_of_coefficient_cuts (I : MatrixInterp 4)
    (middle : List Sym) (k j : ℕ) (keepOffset keepTail : List Bool → List Bool → Bool)
    (offset_zero : ∀ l r, keepOffset l r = false →
      fullSplitCoefficient I middle [.rmark] l r = 0)
    (tail_zero : ∀ s l r, keepTail l r = false →
      fullSplitCoefficient I middle (binWord s ++ [.rmark]) l r -
        fullSplitCoefficient I middle [.rmark] l r = 0) :
    ∀ (e : PadPoint), e.prefixBits.length = k+j → I.eval (singletonAffineWord k middle e) 0 4 =
      valueOfTerms (singletonAffineCoeff I middle) (affineTermsWith k j keepOffset keepTail e) := by
  let base (l r : List Bool) := fullSplitCoefficient I middle [.rmark] l r
  let gap (s l r : List Bool) :=
    fullSplitCoefficient I middle (binWord s ++ [.rmark]) l r - base l r
  let value := singletonAffineCoeff I middle
  intro e hp
  have expansion (s : List Bool) :
      I.eval (singletonAffineWord k middle ⟨e.prefixBits, [], s⟩) 0 4 =
        affineMaskValue k j e.prefixBits
          (fun l r => fullSplitCoefficient I middle (binWord s ++ [.rmark]) l r) := by
    simpa [singletonAffineWord, affineMaskValue, hp, List.append_assoc] using
      fullSplit_value_expand I middle (binWord s ++ [.rmark])
        (e.prefixBits.take k) (e.prefixBits.drop k)
  have offsetValue : valueOfTerms value
      (affineMaskTerms k j keepOffset e.prefixBits .offset) =
        affineMaskValue k j e.prefixBits base := by
    apply affineMaskTerms_value
    exact offset_zero
  have tailValue : valueOfTerms value
      (affineMaskTerms k j keepTail e.prefixBits (.tail e.tailBits)) =
        affineMaskValue k j e.prefixBits (gap e.tailBits) := by
    apply affineMaskTerms_value
    exact tail_zero e.tailBits
  have ext : I.eval (singletonAffineWord k middle e) 0 4 =
      affineMaskValue k j e.prefixBits base +
        affineMaskValue k j e.prefixBits (gap e.tailBits) := by
    rw [← affineMaskValue_add]
    simpa [singletonAffineWord, gap, base, add_sub_cancel_left] using expansion e.tailBits
  by_cases ht : e.tailBits = []
  · have hgap : gap [] = 0 := by funext l r; simp [gap, base, binWord]
    have hz : affineMaskValue k j e.prefixBits 0 = 0 := by simp [affineMaskValue]
    rw [ht, hgap, hz, add_zero] at ext
    simpa [affineTermsWith, ht, valueOfTerms] using ext.trans offsetValue.symm
  · have hn : e.tailBits.isEmpty = false := Bool.eq_false_iff.mpr (by simpa using ht)
    rw [affineTermsWith]
    simp only [hn, Bool.false_eq_true, if_false, valueOfTerms, List.map_append, List.sum_append]
    exact ext.trans (congrArg₂ (· + ·) offsetValue.symm tailValue.symm)

private theorem counts_of_discard {a b : ℕ} {l r : List Bool}
    (h : affineKeep a b l r = false) : a ≤ l.count true ∧ b ≤ r.count true := by
  have h' := Bool.eq_false_iff.mp h
  simpa [affineKeep, not_or, Nat.not_lt] using h'

private theorem joint_discard_witness (shift : ℕ) (cuts : List (ℕ × ℕ)) (l r : List Bool)
    (h : jointKeep shift cuts l r = false) :
    ∃ p ∈ cuts, p.1 ≤ l.count true ∧ p.2 + shift ≤ r.count true := by
  induction cuts with
  | nil => simp [jointKeep] at h
  | cons p ps ih =>
    by_cases hp : affineKeep p.1 (p.2+shift) l r = true
    · have h' : jointKeep shift ps l r = false := by simpa [jointKeep, hp] using h
      obtain ⟨q, hq, qs⟩ := ih h'
      exact ⟨q, List.mem_cons_of_mem _ hq, qs⟩
    · exact ⟨p, List.mem_cons_self, counts_of_discard (Bool.eq_false_iff.mpr hp)⟩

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
  refine ⟨singletonAffineCoeff I middle, fun e hp _ _ => ?_⟩
  apply affine_eval_of_coefficient_cuts I middle k j _ _ _ _ e hp
  · intro l r h
    have z := counts_of_discard h
    exact fullSplitCoefficient_zero_of_leading I middle a b zero _ l r z.1 z.2
  · intro s l r h
    have z := counts_of_discard h
    exact fullSplitCoefficient_gap_zero_of_leading I middle a b zero _ _ l r z.1 z.2

/-- Multiple mixed vanishing bounds constrain a single marked polynomial.
The coefficients are shared, not independent witnesses for separate models. -/
theorem singleton_affine_eval_of_leading_splits (I : MatrixInterp 4)
    (middle : List Sym) (k j : ℕ) (cuts : List (ℕ × ℕ))
    (zero : ∀ a b, (a,b) ∈ cuts → ∀ (x : Fin 4 → ℝ) (l r : List Bool),
      a ≤ l.count true → b ≤ r.count true →
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin l
        ((I.eval middle).submatrix Fin.castSucc Fin.castSucc *ᵥ
          word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin r x) = 0) :
    ∀ (e : PadPoint), e.prefixBits.length = k+j → I.eval (singletonAffineWord k middle e) 0 4 =
      valueOfTerms (singletonAffineCoeff I middle) (singletonJointAffineTerms k j cuts e) := by
  intro e hp
  apply affine_eval_of_coefficient_cuts I middle k j _ _ _ _ e hp
  · intro l r h
    obtain ⟨⟨a,b⟩, member, hl, hr⟩ := joint_discard_witness 1 cuts l r h
    exact fullSplitCoefficient_zero_of_leading I middle a b (zero a b member) _ l r hl hr
  · intro s l r h
    obtain ⟨⟨a,b⟩, member, hl, hr⟩ := joint_discard_witness 0 cuts l r h
    exact fullSplitCoefficient_gap_zero_of_leading I middle a b (zero a b member) _ _ l r hl hr

theorem singleton_affine_model_of_leading_splits (I : MatrixInterp 4)
    (middle : List Sym) (k j : ℕ) (cuts : List (ℕ × ℕ))
    (zero : ∀ a b, (a,b) ∈ cuts → ∀ (x : Fin 4 → ℝ) (l r : List Bool),
      a ≤ l.count true → b ≤ r.count true →
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin l
        ((I.eval middle).submatrix Fin.castSucc Fin.castSucc *ᵥ
          word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin r x) = 0) :
    PadModelFor I (k+j) 0 (fun _ => true) (singletonJointAffineTerms k j cuts)
      (singletonAffineWord k middle) := by
  exact ⟨singletonAffineCoeff I middle, fun e hp _ _ =>
    singleton_affine_eval_of_leading_splits I middle k j cuts zero e hp⟩

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.singleton_affine_model_of_leading_split

#print axioms LogicUnity.Lanes.AstraC4.singleton_affine_model_of_leading_splits
