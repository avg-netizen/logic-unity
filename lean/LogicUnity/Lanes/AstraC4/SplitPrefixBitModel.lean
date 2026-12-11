import LogicUnity.Lanes.AstraC4.SingletonFiltration

/-! Anchored bit moments with separate binary masks on each side of a fixed word. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

/-- Split the prefix after `k` bits and place the two context words at the split
and immediately before the tail. -/
def splitPrefixPadWord (k : ℕ) (middle right : List (Fin 3) → List Sym) (e : PadPoint) :
    List Sym :=
  [.lmark] ++ binWord (e.prefixBits.take k) ++ middle e.trits ++
    binWord (e.prefixBits.drop k) ++ right e.trits ++ binWord e.tailBits ++ [.rmark]

/-- The two masks remain separate, since a cutoff only applies when both
difference thresholds are reached. -/
inductive SplitPrefixKey where
  | offset (p : List Bool) (c : List (Fin 3))
  | term (c : List (Fin 3)) (s left right : List Bool)
  deriving DecidableEq

private def keepMasks (a b : ℕ) (l r : List Bool) : Bool :=
  decide (l.count true < a ∨ r.count true < b)

/-- Empty-tail offsets and the bit terms for mask pairs below either cutoff. -/
def splitPrefixTerms (k j a b : ℕ) (e : PadPoint) : List (SplitPrefixKey × ℕ) :=
  (.offset e.prefixBits e.trits, 1) ::
    if e.tailBits.isEmpty then [] else
    (allMasks k).flatMap (fun l =>
      if fitsB l (e.prefixBits.take k) then
        ((allMasks j).filter (fun r => keepMasks a b l r && fitsB r (e.prefixBits.drop k))).map
          (fun r => (.term e.trits e.tailBits l r, 1))
      else [])

noncomputable section

private abbrev masks (I : MatrixInterp 4) (p : List Bool) :=
  (allMasks p.length).map (fun m => if fitsB m p then
    bitTerm (leading I .f) (leading I .t - leading I .f) m else 0)

private theorem linearWord_binWord_eq_masks (I : MatrixInterp 4) (p : List Bool) :
    linearWord I (binWord p) = (masks I p).sum := by
  unfold AstraC3.linearWord masks
  rw [eval_binWord]
  ext i j
  simp only [Matrix.submatrix_apply, list_sum_apply, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  by_cases hm : fitsB m p
  · simpa [hm, Matrix.submatrix_apply] using
      congrFun (congrFun (homogeneous_bitTerm_leading I m) i) j
  · simp [hm]

private def readSplit (I : MatrixInterp 4) (M : Block) (x : V4) : Block →+ Block →+ ℝ where
  toFun := fun L =>
    { toFun := fun R => leftMarkerRow I (L *ᵥ (M *ᵥ (R *ᵥ x)))
      map_zero' := by simp
      map_add' := by intro R R'; simp [Matrix.add_mulVec, Matrix.mulVec_add] }
  map_zero' := by ext R; simp
  map_add' := by
    intro L L'
    ext R
    change leftMarkerRow I ((L + L') *ᵥ (M *ᵥ (R *ᵥ x))) =
      leftMarkerRow I (L *ᵥ (M *ᵥ (R *ᵥ x))) + leftMarkerRow I (L' *ᵥ (M *ᵥ (R *ᵥ x)))
    rw [Matrix.add_mulVec, map_add]

set_option maxHeartbeats 2500000 in
/-- Simultaneous vanishing at the two word thresholds gives a marked model
with original marker matrices and tail-dependent coefficients. -/
theorem pad_bit_model_of_split_prefix (I : MatrixInterp 4) (k j h a b : ℕ)
    (middle right : List (Fin 3) → List Sym) (allow : List (Fin 3) → Bool)
    (zero : ∀ c, c.length = h → allow c = true → ∀ (x : V4) (l r : List Bool),
      a ≤ l.count true → b ≤ r.count true →
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin l
        (linearWord I (middle c) *ᵥ
          word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin r
            (linearWord I (right c) *ᵥ x)) = 0) :
    PadModelFor I (k + j) h (fun e => allow e.trits) (splitPrefixTerms k j a b)
      (splitPrefixPadWord k middle right) := by
  let offset (p : List Bool) (c : List (Fin 3)) :=
    I.eval (splitPrefixPadWord k middle right ⟨p, c, []⟩) 0 4
  let seed (s : List Bool) := suffixColumn I (binWord s ++ [.rmark]) - suffixColumn I [.rmark]
  let term (c : List (Fin 3)) (s l r : List Bool) :=
    readSplit I (linearWord I (middle c)) (linearWord I (right c) *ᵥ seed s)
      (bitTerm (leading I .f) (leading I .t - leading I .f) l)
      (bitTerm (leading I .f) (leading I .t - leading I .f) r)
  let value : SplitPrefixKey → ℝ
    | .offset p c => offset p c
    | .term c s l r => term c s l r
  refine ⟨value, ?_⟩
  intro e hp hc admissible
  by_cases ht : e.tailBits = []
  · simp [splitPrefixTerms, valueOfTerms, value, offset, splitPrefixPadWord, ht]
  let L := e.prefixBits.take k
  let R := e.prefixBits.drop k
  let pre := binWord L ++ middle e.trits ++ binWord R ++ right e.trits
  let read := readSplit I (linearWord I (middle e.trits)) (linearWord I (right e.trits) *ᵥ seed e.tailBits)
  let D := bitTerm (leading I .f) (leading I .t - leading I .f)
  let leftTerms (m : List Bool) := if fitsB m L then D m else 0
  let rightTerms (m : List Bool) := if fitsB m R then D m else 0
  have hL : L.length = k := by simp [L, hp]
  have hR : R.length = j := by simp [R, hp]
  have gap := marked_gap_eq (d := 3) I pre (binWord e.tailBits ++ [.rmark]) [.rmark]
  have gap' : I.eval (splitPrefixPadWord k middle right e) 0 4 - offset e.prefixBits e.trits =
      read (linearWord I (binWord L)) (linearWord I (binWord R)) := by
    rw [← leading_eval I pre] at gap
    change _ - _ = leftMarkerRow I (linearWord I pre *ᵥ
      (suffixColumn I (binWord e.tailBits ++ [.rmark]) - suffixColumn I [.rmark])) at gap
    simp only [pre, linearWord_append, ← Matrix.mulVec_mulVec] at gap
    simpa only [L, R, splitPrefixPadWord, offset, binWord, List.map_nil, List.nil_append,
      List.append_assoc, read, readSplit, AddMonoidHom.coe_mk, ZeroHom.coe_mk, seed,
      show Fin.last (3 + 1) = (4 : Fin 5) from rfl] using gap
  rw [linearWord_binWord_eq_masks, linearWord_binWord_eq_masks] at gap'
  change _ = read ((allMasks L.length).map leftTerms).sum ((allMasks R.length).map rightTerms).sum at gap'
  have evalSum (s : List (Block →+ ℝ)) (x : Block) : s.sum x = (s.map (fun f => f x)).sum := by
    induction s with
    | nil => rfl
    | cons f s ih => simp [ih]
  rw [hL, hR, map_list_sum read, evalSum] at gap'
  simp only [List.map_map, Function.comp_def] at gap'
  have vanished (l r : List Bool) (bad : keepMasks a b l r = false) :
      term e.trits e.tailBits l r = 0 := by
    have counts : a ≤ l.count true ∧ b ≤ r.count true := by
      simpa [keepMasks, not_or, Nat.not_lt] using bad
    have z := zero e.trits hc admissible (seed e.tailBits) l r counts.1 counts.2
    rw [difference_word_apply, difference_word_apply] at z
    have result := congrArg (leftMarkerRow I) z
    rw [map_zero] at result
    exact result
  have sumRight (l : List Bool) (ms : List (List Bool)) :
      (ms.map (fun r => read (D l) (rightTerms r))).sum =
      ((ms.filter (fun r => keepMasks a b l r && fitsB r R)).map
        (fun r => term e.trits e.tailBits l r)).sum := by
    induction ms with
    | nil => rfl
    | cons r ms ih =>
      change read (D l) (rightTerms r) + _ = _
      cases fit : fitsB r R with
      | false =>
        have head : read (D l) (rightTerms r) = 0 := by
          simp only [rightTerms, fit, Bool.false_eq_true, if_false, map_zero]
        simp only [head, zero_add, List.filter_cons, fit, Bool.and_false, Bool.false_eq_true, if_false]
        exact ih
      | true =>
        cases keep : keepMasks a b l r with
        | true =>
          have head : read (D l) (rightTerms r) = term e.trits e.tailBits l r := by
            rw [show rightTerms r = D r from if_pos fit]
          simp only [head, List.filter_cons, fit, keep, Bool.and_self, if_true, List.map_cons,
            List.sum_cons]
          exact congrArg (term e.trits e.tailBits l r + ·) ih
        | false =>
          have head : read (D l) (rightTerms r) = 0 := by
            rw [show rightTerms r = D r from if_pos fit]
            exact vanished l r keep
          simp only [head, zero_add, List.filter_cons, keep, Bool.false_and, Bool.false_eq_true, if_false]
          exact ih
  have sumLeft (ms : List (List Bool)) :
      (ms.map (fun l => read (leftTerms l) ((allMasks j).map rightTerms).sum)).sum =
      (ms.flatMap (fun l =>
        if fitsB l L then
          ((allMasks j).filter (fun r => keepMasks a b l r && fitsB r R)).map
            (fun r => term e.trits e.tailBits l r)
        else [])).sum := by
    induction ms with
    | nil => rfl
    | cons l ms ih =>
      cases fit : fitsB l L with
      | false =>
        have head : read (leftTerms l) ((allMasks j).map rightTerms).sum = 0 := by
          simp only [leftTerms, fit, Bool.false_eq_true, if_false, map_zero, AddMonoidHom.zero_apply]
        simp only [List.map_cons, List.sum_cons, head, zero_add, List.flatMap_cons, fit,
          Bool.false_eq_true, if_false, List.nil_append]
        exact ih
      | true =>
        have head : read (leftTerms l) ((allMasks j).map rightTerms).sum =
            (((allMasks j).filter (fun r => keepMasks a b l r && fitsB r R)).map
              (fun r => term e.trits e.tailBits l r)).sum := by
          rw [show leftTerms l = D l from if_pos fit, map_list_sum, List.map_map]
          exact sumRight l (allMasks j)
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, if_pos fit, List.sum_append, head]
        exact congrArg (_ + ·) ih
  have hn : e.tailBits.isEmpty = false := Bool.eq_false_iff.mpr (by simpa using ht)
  have gap'' := gap'.trans (sumLeft (allMasks k))
  simp only [splitPrefixTerms, hn, Bool.false_eq_true, ↓reduceIte, valueOfTerms, List.map_cons,
    List.sum_cons, value, Nat.cast_one, one_mul]
  simp only [List.map_flatMap, apply_ite, List.map_nil, List.map_map, Function.comp_def,
    value, Nat.cast_one, one_mul]
  exact (sub_eq_iff_eq_add.mp gap'').trans (add_comm _ _)

/-- The middle trit repeated at the split and before the tail realizes the
marked split model for an ordered matching–unequal–matching–unequal support. -/
theorem split_prefix_model_of_ordered_middle_pads (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (k j a m b n : ℕ) (size : a + m + b + n = 4)
    (lower : ∀ i : Fin 4, i.val < a → leading I .t (e i) (e i) = leading I .f (e i) (e i))
    (middle : ∀ i : Fin 4, a ≤ i.val → i.val < a + m → leading I .d1 (e i) (e i) = 0)
    (upper : ∀ i : Fin 4, a + m ≤ i.val → i.val < a + m + b →
      leading I .t (e i) (e i) = leading I .f (e i) (e i))
    (right : ∀ i : Fin 4, a + m + b ≤ i.val → leading I .d1 (e i) (e i) = 0) :
    PadModelFor I (k + j) 0 (fun _ => true) (splitPrefixTerms k j a b)
      (splitPrefixPadWord k (fun _ => List.replicate m .d1) (fun _ => List.replicate n .d1)) := by
  apply pad_bit_model_of_split_prefix I k j 0 a b _ _ (fun _ => true)
  intro _ _ _ x l r hl hr
  have pad (t : ℕ) : AstraC3.linearWord I (List.replicate t .d1) = (leading I .d1) ^ t := by
    simp [AstraC3.linearWord, leading_eval, List.map_replicate, List.prod_replicate]
  rw [pad, pad]
  exact ordered_split_middle_word_zero ht a m b n size lower middle upper right x l r hl hr

end
end LogicUnity.Lanes.AstraC4
