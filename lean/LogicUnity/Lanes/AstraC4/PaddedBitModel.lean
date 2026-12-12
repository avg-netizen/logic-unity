import LogicUnity.Lanes.AstraC3.PaddedModel
import LogicUnity.Lanes.AstraC4.MarkedDegreeFinite
import LogicUnity.Lanes.AstraC4.ObservableRank

/-! Bit moments for marked binary prefixes separated from their tails by a ternary pad. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

/-- An arbitrary anchored offset or a bit coefficient shared across prefixes. -/
inductive PadBitKey where
  | offset (p : List Bool) (c : List (Fin 3))
  | term (c : List (Fin 3)) (s m : List Bool)
  deriving DecidableEq

/-- Only masks with nonzero weight appear. The empty tail uses the offset alone. -/
def bitPadTerms (k D : ℕ) (e : PadPoint) : List (PadBitKey × ℕ) :=
  (.offset e.prefixBits e.trits, 1) ::
    if e.tailBits.isEmpty then [] else
      ((allMasks k).filter (fun m => decide (m.count true ≤ D) && fitsB m e.prefixBits)).map
        (fun m => (.term e.trits e.tailBits m, 1))

noncomputable section

/-- A binary difference word has zero off-diagonal entries in its bottom row. -/
theorem homogeneous_bitTerm_bottom (I : MatrixInterp 4) (m : List Bool) (j : Fin 4) :
    bitTerm (I.mat .f) (I.mat .t - I.mat .f) m (Fin.last 4) j.castSucc = 0 := by
  induction m with
  | nil => exact Matrix.one_apply_ne (Ne.symm (Fin.castSucc_ne_last j))
  | cons b m ih =>
    let G := if b then I.mat .t - I.mat .f else I.mat .f
    change (G * bitTerm (I.mat .f) (I.mat .t - I.mat .f) m) (Fin.last 4) j.castSucc = 0
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, ih, mul_zero, add_zero]
    apply Finset.sum_eq_zero
    intro i _
    have row : G (Fin.last 4) i.castSucc = 0 := by
      have rowZero (a : Sym) : I.mat a (Fin.last 4) i.castSucc = 0 :=
        (I.bottom_row a i.castSucc).trans (if_neg (Fin.castSucc_ne_last i))
      cases b
      · exact rowZero .f
      · exact sub_eq_zero.mpr ((rowZero .t).trans (rowZero .f).symm)
    rw [row, zero_mul]

/-- Binary difference words commute with taking their homogeneous leading block. -/
theorem homogeneous_bitTerm_leading (I : MatrixInterp 4) (m : List Bool) :
    (bitTerm (I.mat .f) (I.mat .t - I.mat .f) m).submatrix Fin.castSucc Fin.castSucc =
      bitTerm (leading I .f) (leading I .t - leading I .f) m := by
  induction m with
  | nil => simp [bitTerm, Matrix.submatrix_one, Fin.castSucc_injective]
  | cons b m ih =>
    let G := if b then I.mat .t - I.mat .f else I.mat .f
    let tail := bitTerm (I.mat .f) (I.mat .t - I.mat .f) m
    have head : G.submatrix Fin.castSucc Fin.castSucc =
        if b then leading I .t - leading I .f else leading I .f := by
      cases b <;> rfl
    change (G * tail).submatrix Fin.castSucc Fin.castSucc =
      (if b then leading I .t - leading I .f else leading I .f) *
        bitTerm (leading I .f) (leading I .t - leading I .f) m
    rw [← head, ← ih]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_castSucc,
      homogeneous_bitTerm_bottom, tail, mul_zero, add_zero]

private theorem leading_binWord_expansion (I : MatrixInterp 4) (p : List Bool) :
    linearWord I (binWord p) = ((allMasks p.length).map (fun m =>
      if fitsB m p then bitTerm (leading I .f) (leading I .t - leading I .f) m else 0)).sum := by
  unfold linearWord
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

/-- A fixed word separates the variable prefix from the binary tail. -/
def rightContextPadWord (pad : List (Fin 3) → List Sym) (e : PadPoint) : List Sym :=
  [.lmark] ++ binWord e.prefixBits ++ pad e.trits ++ binWord e.tailBits ++ [.rmark]

/-- A bit-degree bound on the right-padded leading action gives a marked
model anchored at the empty binary tail. -/
theorem pad_bit_model_of_right_context_where (I : MatrixInterp 4) (k h D : ℕ)
    (pad : List (Fin 3) → List Sym) (allow : List (Fin 3) → Bool)
    (zero : ∀ (c : List (Fin 3)), c.length = h → allow c = true → ∀ (m : List Bool), D < m.count true → ∀ x : V4,
      bitTerm (leading I .f) (leading I .t - leading I .f) m *ᵥ
        (linearWord I (pad c) *ᵥ x) = 0) :
    PadModelFor I k h (fun e => allow e.trits) (bitPadTerms k D) (rightContextPadWord pad) := by
  let offset (p : List Bool) (c : List (Fin 3)) := I.eval (rightContextPadWord pad ⟨p, c, []⟩) 0 4
  let z (c : List (Fin 3)) (s : List Bool) := linearWord I (pad c) *ᵥ
    (suffixColumn I (binWord s ++ [.rmark]) - suffixColumn I [.rmark])
  let term (c : List (Fin 3)) (s m : List Bool) := leftMarkerRow I
    (bitTerm (leading I .f) (leading I .t - leading I .f) m *ᵥ z c s)
  let value : PadBitKey → ℝ
    | .offset p c => offset p c
    | .term c s m => term c s m
  refine ⟨value, ?_⟩
  intro e hp hc admissible
  by_cases ht : e.tailBits = []
  · simp [bitPadTerms, valueOfTerms, value, offset, rightContextPadWord, ht]
  have gap := marked_gap_eq (d := 3) I (binWord e.prefixBits ++ pad e.trits)
    (binWord e.tailBits ++ [.rmark]) [.rmark]
  have leading : linearWord I (binWord e.prefixBits ++ pad e.trits) =
      ((binWord e.prefixBits ++ pad e.trits).map (LogicUnity.Lanes.AstraC2.leading I)).prod :=
    leading_eval I _
  rw [← leading, linearWord_append, ← Matrix.mulVec_mulVec] at gap
  let read : Block →+ ℝ :=
    { toFun := fun M => leftMarkerRow I (M *ᵥ z e.trits e.tailBits)
      map_zero' := by simp
      map_add' := by intro A B; simp [Matrix.add_mulVec] }
  change _ - _ = read (linearWord I (binWord e.prefixBits)) at gap
  rw [leading_binWord_expansion, hp, map_list_sum, List.map_map] at gap
  have readTerm (m : List Bool) : read (bitTerm (LogicUnity.Lanes.AstraC2.leading I .f)
      (LogicUnity.Lanes.AstraC2.leading I .t - LogicUnity.Lanes.AstraC2.leading I .f) m) =
      term e.trits e.tailBits m := rfl
  have filterSum (ms : List (List Bool)) :
      (ms.map (fun m => read
        (if fitsB m e.prefixBits then bitTerm (LogicUnity.Lanes.AstraC2.leading I .f)
          (LogicUnity.Lanes.AstraC2.leading I .t - LogicUnity.Lanes.AstraC2.leading I .f) m else 0))).sum =
      ((ms.filter (fun m => decide (m.count true ≤ D) && fitsB m e.prefixBits)).map
        (fun m => term e.trits e.tailBits m)).sum := by
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      by_cases hm : fitsB m e.prefixBits = true
      · by_cases hd : m.count true ≤ D
        · simp [hm, hd, ih, readTerm]
        · have hz : term e.trits e.tailBits m = 0 := by
            unfold term z
            rw [zero _ hc admissible _ (Nat.lt_of_not_ge hd), map_zero]
          simp [hm, hd, ih, readTerm, hz]
      · have hf : fitsB m e.prefixBits = false := Bool.eq_false_iff.mpr hm
        simp [hf, ih]
  have gap' : I.eval (rightContextPadWord pad e) 0 4 - offset e.prefixBits e.trits =
      (((allMasks k).filter (fun m => decide (m.count true ≤ D) && fitsB m e.prefixBits)).map
        (fun m => term e.trits e.tailBits m)).sum := by
    simpa [Function.comp_def, filterSum, rightContextPadWord, offset, binWord, List.append_assoc] using gap
  have hn : e.tailBits.isEmpty = false := Bool.eq_false_iff.mpr (by simpa using ht)
  simp only [bitPadTerms, hn, Bool.false_eq_true, ↓reduceIte, valueOfTerms, List.map_cons,
    List.sum_cons, List.map_map, Function.comp_def, value, Nat.cast_one, one_mul]
  exact (sub_eq_iff_eq_add.mp gap').trans (add_comm _ _)

/-- An unconditional word bound gives a model for every pad of the specified shape. -/
theorem pad_bit_model_of_right_context (I : MatrixInterp 4) (k h D : ℕ)
    (pad : List (Fin 3) → List Sym)
    (zero : ∀ (c : List (Fin 3)), c.length = h → ∀ (m : List Bool), D < m.count true → ∀ x : V4,
      bitTerm (leading I .f) (leading I .t - leading I .f) m *ᵥ
        (linearWord I (pad c) *ᵥ x) = 0) :
    PadModelFor I k h (fun _ => true) (bitPadTerms k D) (rightContextPadWord pad) :=
  pad_bit_model_of_right_context_where I k h D pad (fun _ => true) (fun c hc _ => zero c hc)

/-- Specialization to a right pad of ternary digits. -/
theorem pad_bit_model_of_right_pad (I : MatrixInterp 4) (k h D : ℕ)
    (zero : ∀ (c : List (Fin 3)), c.length = h → ∀ (m : List Bool), D < m.count true → ∀ x : V4,
      bitTerm (leading I .f) (leading I .t - leading I .f) m *ᵥ
        (linearWord I (c.map tritSym) *ᵥ x) = 0) :
    PadModelWith I k h (fun _ => true) (bitPadTerms k D) :=
  pad_bit_model_of_right_context I k h D (List.map tritSym) zero

/-- A marked binary prefix followed by one fixed binary digit and a variable tail. -/
def fixedBinaryPadWord (b : Bool) : PadPoint → List Sym :=
  rightContextPadWord (fun _ => binWord [b])

def fixedBinaryZeroPadWord : PadPoint → List Sym := fixedBinaryPadWord false

def fixedBinaryOnePadWord : PadPoint → List Sym := fixedBinaryPadWord true

/-- A fixed binary digit supplies the same anchored features as a right ternary pad. -/
theorem pad_bit_model_of_fixed_binary_digit (I : MatrixInterp 4) (b : Bool) (k D : ℕ)
    (zero : ∀ (x : V4) (m : List Bool), D < m.count true →
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin m
        ((leading I (if b then .t else .f)).mulVecLin x) = 0) :
    PadModelFor I k 0 (fun _ => true) (bitPadTerms k D) (fixedBinaryPadWord b) := by
  apply pad_bit_model_of_right_context
  intro c hc m hm x
  rw [← difference_word_apply]
  cases b <;> simpa [binWord, linearWord, leading, MatrixInterp.eval] using zero x m hm

/-- Specialization to a fixed binary zero after the variable prefix. -/
theorem pad_bit_model_of_fixed_binary_zero (I : MatrixInterp 4) (k D : ℕ)
    (zero : ∀ (x : V4) (m : List Bool), D < m.count true →
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin m
        ((leading I .f).mulVecLin x) = 0) :
    PadModelFor I k 0 (fun _ => true) (bitPadTerms k D) fixedBinaryZeroPadWord :=
  pad_bit_model_of_fixed_binary_digit I false k D zero

/-- Specialization to one ternary digit, using a linear difference-word bound. -/
theorem pad_bit_model_of_single_trit (I : MatrixInterp 4) (k D : ℕ)
    (zero : ∀ (c : Fin 3) (x : V4) (m : List Bool), D < m.count true →
      word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin m
        ((leading I (tritSym c)).mulVecLin x) = 0) :
    PadModelWith I k 1 (fun _ => true) (bitPadTerms k D) := by
  apply pad_bit_model_of_right_pad
  intro c hc m hm x
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hc
  rw [← difference_word_apply]
  simpa [linearWord, leading, MatrixInterp.eval] using zero a x m hm

end
end LogicUnity.Lanes.AstraC4
