import LogicUnity.Lanes.AstraC4.SingletonAffineModel
import LogicUnity.Lanes.AstraC4.SingletonAlternatingPad
import LogicUnity.Lanes.AstraC4.SingletonMixedPadModel

/-! Exact affine coefficients for two independently selected
interleaved pads. Every empty-tail offset is retained. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

inductive PadZeroProfile where | regular | fZero | tZero
  deriving DecidableEq

def PadZeroProfile.letter : PadZeroProfile→Fin 3→Sym
  | .regular => tritSym
  | .fZero => mixedPadRight false
  | .tZero => mixedPadRight true

theorem PadZeroProfile.letter_digit (p : PadZeroProfile) (i : Fin 3) : IsDigit (p.letter i) := by
  cases p <;> fin_cases i <;> simp [PadZeroProfile.letter,mixedPadRight,IsDigit,tritSym]

private def alternatingKeep (l r : List Bool) : Bool :=
  decide (l.count true=0 ∨ r.count true=0)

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


abbrev AlternatingPadKey := List (Fin 3) × SingletonAffineKey

def alternatingPadFeatures (e : PadPoint) : List (AlternatingPadKey × ℕ) :=
  (affineTermsWith 2 3 (fun _ _=>true) alternatingKeep e).map
    (fun ⟨key,w⟩=>((e.trits,key),w))

private def alternatingWord (k : ℕ) (p q : Sym) (e : PadPoint) : List Sym :=
  [.lmark]++binWord (e.prefixBits.take k)++[p]++binWord (e.prefixBits.drop k)++
    [q]++binWord e.tailBits++[.rmark]

def alternatingPadWord (a b : PadZeroProfile) (e : PadPoint) : List Sym :=
  alternatingWord 2 (a.letter (e.trits.getD 0 0)) (b.letter (e.trits.getD 1 0)) e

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


private def alternatingCoeff (I : MatrixInterp 4) (p q : Sym) : SingletonAffineKey→ℝ
  | .offset l r=>fullSplitCoefficient I [p] [q,.rmark] l r
  | .tail t l r=>fullSplitCoefficient I [p] (q::(binWord t++[.rmark])) l r -
      fullSplitCoefficient I [p] [q,.rmark] l r

private theorem alternating_eval_of_coefficient_cuts (I : MatrixInterp 4)
    (p q : Sym) (k j : ℕ) (keepOffset keepTail : List Bool → List Bool → Bool)
    (offset_zero : ∀ l r, keepOffset l r = false →
      fullSplitCoefficient I [p] [q,.rmark] l r = 0)
    (tail_zero : ∀ s l r, keepTail l r = false →
      fullSplitCoefficient I [p] (q::(binWord s ++ [.rmark])) l r -
        fullSplitCoefficient I [p] [q,.rmark] l r = 0) :
    ∀ (e : PadPoint), e.prefixBits.length = k+j → I.eval (alternatingWord k p q e) 0 4 =
      valueOfTerms (alternatingCoeff I p q) (affineTermsWith k j keepOffset keepTail e) := by
  let base (l r : List Bool) := fullSplitCoefficient I [p] [q,.rmark] l r
  let gap (s l r : List Bool) :=
    fullSplitCoefficient I [p] (q::(binWord s ++ [.rmark])) l r - base l r
  let value := alternatingCoeff I p q
  intro e hp
  have expansion (s : List Bool) :
      I.eval (alternatingWord k p q ⟨e.prefixBits, [], s⟩) 0 4 =
        affineMaskValue k j e.prefixBits
          (fun l r => fullSplitCoefficient I [p] (q::(binWord s ++ [.rmark])) l r) := by
    simpa [alternatingWord, affineMaskValue, hp, List.append_assoc] using
      fullSplit_value_expand I [p] (q::(binWord s ++ [.rmark]))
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
  have ext : I.eval (alternatingWord k p q e) 0 4 =
      affineMaskValue k j e.prefixBits base +
        affineMaskValue k j e.prefixBits (gap e.tailBits) := by
    rw [← affineMaskValue_add]
    simpa [alternatingWord, gap, base, add_sub_cancel_left] using expansion e.tailBits
  by_cases ht : e.tailBits = []
  · have hgap : gap [] = 0 := by funext l r; simp [gap, base, binWord]
    have hz : affineMaskValue k j e.prefixBits 0 = 0 := by simp [affineMaskValue]
    rw [ht, hgap, hz, add_zero] at ext
    simpa [affineTermsWith, ht, valueOfTerms] using ext.trans offsetValue.symm
  · have hn : e.tailBits.isEmpty = false := Bool.eq_false_iff.mpr (by simpa using ht)
    rw [affineTermsWith]
    simp only [hn, Bool.false_eq_true, if_false, valueOfTerms, List.map_append, List.sum_append]
    exact ext.trans (congrArg₂ (· + ·) offsetValue.symm tailValue.symm)


theorem singleton_alternating_pad_model (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e)
    (low : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (high : leading I .t (e 2) (e 2)=leading I .f (e 2) (e 2))
    (a b : PadZeroProfile)
    (za : ∀ i, leading I (a.letter i) (e 1) (e 1)=0)
    (zb : ∀ i, leading I (b.letter i) (e 3) (e 3)=0) :
    PadModelFor I 5 2 (fun _=>true) alternatingPadFeatures (alternatingPadWord a b) := by
  refine ⟨fun k=>alternatingCoeff I (a.letter (k.1.getD 0 0)) (b.letter (k.1.getD 1 0)) k.2,?_⟩
  intro x hx _ _
  let i := x.trits.getD 0 0
  let j := x.trits.getD 1 0
  have E := alternating_eval_of_coefficient_cuts I (a.letter i) (b.letter j) 2 3 (fun _ _=>true)
    alternatingKeep (by intro l r h; contradiction)
    (fun s l r h=>by
      have m : 1≤l.count true ∧ 1≤r.count true := by
        have F : ¬(l.count true=0 ∨ r.count true=0) := by
          intro hh
          have pos : alternatingKeep l r=true := by simp [alternatingKeep,hh]
          rw [pos] at h
          contradiction
        constructor <;> omega
      exact sub_eq_zero.mpr (singleton_alternating_anchored_bound I e ht low high
        (a.letter_digit i) (b.letter_digit j) (za i) (zb j) _ _ l r m.1 m.2))
    x hx
  simpa only [alternatingPadFeatures,alternatingPadWord,valueOfTerms,List.map_map,Function.comp_def,i,j] using E

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.singleton_alternating_pad_model
