import LogicUnity.Lanes.AstraC4.PaddedBitModel
import LogicUnity.Lanes.AstraC4.SinkTernaryPaddedDegree

/-! A single trit on the left gives tail-dependent low-degree coefficients and
one additional degree of coefficients shared across all tails. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

/-- Mask coefficients below the cutoff depend on the tail. The final degree has a common bias. -/
inductive SinkPadKey where
  | term (trits : List (Fin 3)) (tail mask : List Bool)
  | bias (trits : List (Fin 3)) (mask : List Bool)
  deriving DecidableEq

/-- Put a chosen word between the left marker and the variable binary prefix. -/
def leftContextPadWord (pad : List (Fin 3) → List Sym) (e : PadPoint) : List Sym :=
  [.lmark] ++ pad e.trits ++ binWord e.prefixBits ++ binWord e.tailBits ++ [.rmark]

def leftTritPadWord : PadPoint → List Sym := leftContextPadWord (List.map tritSym)

def sinkPadTerms (k D : ℕ) (e : PadPoint) : List (SinkPadKey × ℕ) :=
  ((allMasks k).filter (fun m => decide (m.count true ≤ D + 1) && fitsB m e.prefixBits)).map
    (fun m => (if m.count true ≤ D then .term e.trits e.tailBits m else .bias e.trits m, 1))

noncomputable section

private abbrev maskMatrix (I : MatrixInterp 4) (m : List Bool) :=
  bitTerm (I.mat .f) (I.mat .t - I.mat .f) m

private def markedMask (I : MatrixInterp 4) (pad : List Sym) (m : List Bool) :=
  I.eval ([.lmark] ++ pad) * maskMatrix I m

private theorem markedMask_support (I : MatrixInterp 4) (pad : List Sym) (m : List Bool)
    (zero : ∀ x : V4, (linearWord I pad).mulVecLin
      (word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin m x) = 0)
    (j : Fin 4) : markedMask I pad m 0 j.castSucc = 0 := by
  have van : linearWord I pad * bitTerm (leading I .f) (leading I .t - leading I .f) m = 0 := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec, ← difference_word_apply]
    exact zero x
  have bottom : maskMatrix I m (Fin.last 4) j.castSucc = 0 := homogeneous_bitTerm_bottom I m j
  have h (i : Fin 5) : (I.eval pad * maskMatrix I m) i j.castSucc = 0 := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Matrix.mul_apply]
      simp only [I.eval_bottom pad, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact bottom
    · rw [Matrix.mul_apply, Fin.sum_univ_castSucc, bottom, mul_zero, add_zero]
      have he (l : Fin 4) : maskMatrix I m l.castSucc j.castSucc =
          bitTerm (leading I .f) (leading I .t - leading I .f) m l j :=
        congrFun (congrFun (homogeneous_bitTerm_leading I m) l) j
      simp only [he]
      exact congrFun (congrFun van k) j
  rw [markedMask, show I.eval ([.lmark] ++ pad) = I.mat .lmark * I.eval pad by rfl,
    Matrix.mul_assoc, Matrix.mul_apply]
  simp only [h, mul_zero, Finset.sum_const_zero]

private theorem mul_at_supported_row (A B : Matrix (Fin 5) (Fin 5) ℝ)
    (h : ∀ j : Fin 4, A 0 j.castSucc = 0) (j : Fin 5) :
    (A * B) 0 j = A 0 (Fin.last 4) * B (Fin.last 4) j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, h, zero_mul, Finset.sum_const_zero, zero_add]

private theorem markedMask_above_cutoff (I : MatrixInterp 4) (c : List Sym) (D : ℕ)
    (support : ∀ m : List Bool, D < m.count true → ∀ j : Fin 4, markedMask I c m 0 j.castSucc = 0)
    (m : List Bool) (hm : D + 1 < m.count true) (j : Fin 5) : markedMask I c m 0 j = 0 := by
  induction m using List.reverseRecOn generalizing j with
  | nil => simp at hm
  | append_singleton m b ih =>
    have app : markedMask I c (m ++ [b]) =
        markedMask I c m * (if b then I.mat .t - I.mat .f else I.mat .f) := by
      simp [markedMask, maskMatrix, bitTerm, Matrix.mul_assoc]
    rw [app]
    cases b
    · have hm' : D + 1 < m.count true := by simpa using hm
      simp [Matrix.mul_apply, ih hm']
    · have hm' : D < m.count true := by simpa using hm
      rw [mul_at_supported_row _ _ (support m hm')]
      simp only [if_true, Matrix.sub_apply, I.bottom_row .t j, I.bottom_row .f j, sub_self, mul_zero]

/-- A degree bound on left-padded leading matrices produces a marked model with
tail-dependent coefficients up to degree D and shared coefficients at degree D+1. -/
theorem sink_pad_model_of_left_context (I : MatrixInterp 4) (k h D : ℕ)
    (pad : List (Fin 3) → List Sym)
    (zero : ∀ c : List (Fin 3), c.length = h → ∀ (x : V4) (m : List Bool), D < m.count true →
      (linearWord I (pad c)).mulVecLin
        (word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin m x) = 0) :
    PadModelFor I k h (fun _ => true) (sinkPadTerms k D) (leftContextPadWord pad) := by
  let suffix (s : List Bool) := I.eval (binWord s ++ [.rmark])
  let term (c : List (Fin 3)) (s m : List Bool) := (markedMask I (pad c) m * suffix s) 0 4
  let bias (c : List (Fin 3)) (m : List Bool) := markedMask I (pad c) m 0 4
  let value : SinkPadKey → ℝ
    | .term c s m => term c s m
    | .bias c m => bias c m
  refine ⟨value, ?_⟩
  intro e hp hc _
  have support (m : List Bool) (hm : D < m.count true) (j : Fin 4) :
      markedMask I (pad e.trits) m 0 j.castSucc = 0 :=
    markedMask_support I _ m (fun x => zero e.trits hc x m hm) j
  have tailFree (m : List Bool) (hm : D < m.count true) :
      term e.trits e.tailBits m = bias e.trits m := by
    change (markedMask I (pad e.trits) m * suffix e.tailBits) 0 4 = markedMask I (pad e.trits) m 0 4
    rw [mul_at_supported_row _ _ (support m hm)]
    have last : suffix e.tailBits (Fin.last 4) 4 = 1 := (I.eval_bottom _ _).trans (if_pos rfl)
    rw [last, mul_one]
    rfl
  have van (m : List Bool) (hm : D + 1 < m.count true) : term e.trits e.tailBits m = 0 :=
    (tailFree m (by omega)).trans (markedMask_above_cutoff I _ D support m hm 4)
  let read : Matrix (Fin 5) (Fin 5) ℝ →+ ℝ :=
    { toFun := fun M => (I.eval ([.lmark] ++ pad e.trits) * M * suffix e.tailBits) 0 4
      map_zero' := by simp
      map_add' := by intro A B; simp [Matrix.mul_add, Matrix.add_mul] }
  have expand : I.eval (leftContextPadWord pad e) 0 4 = read (I.eval (binWord e.prefixBits)) := by
    change I.eval _ 0 4 = (I.eval _ * I.eval _ * I.eval _) 0 4
    rw [← I.eval_append, ← I.eval_append]
    simp only [leftContextPadWord, List.append_assoc]
  rw [expand, eval_binWord, hp, map_list_sum, List.map_map]
  have readMask (m) : read (maskMatrix I m) = term e.trits e.tailBits m := rfl
  unfold sinkPadTerms valueOfTerms
  simp only [List.map_map, Function.comp_def, Nat.cast_one, one_mul]
  change ((allMasks k).map (fun m => read (if fitsB m e.prefixBits then maskMatrix I m else 0))).sum = _
  generalize allMasks k = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    by_cases fit : fitsB m e.prefixBits = true
    · by_cases low : m.count true ≤ D
      · have keep : m.count true ≤ D + 1 := by omega
        simp [fit, low, keep, ih, readMask, value]
      · by_cases keep : m.count true ≤ D + 1
        · simp [fit, low, keep, ih, readMask, value, tailFree m (by omega)]
        · simp [fit, keep, ih, readMask, van m (by omega)]
    · have misses : fitsB m e.prefixBits = false := Bool.eq_false_iff.mpr fit
      simp [misses, ih]

/-- The left-context model specializes to a single ternary digit. -/
theorem sink_pad_model_of_trit_word_zero (I : MatrixInterp 4) (k D : ℕ)
    (zero : ∀ (c : Fin 3) (x : V4) (m : List Bool), D < m.count true →
      (leading I (tritSym c)).mulVecLin
        (word (leading I .f).mulVecLin (leading I .t - leading I .f).mulVecLin m x) = 0) :
    PadModelFor I k 1 (fun _ => true) (sinkPadTerms k D) leftTritPadWord := by
  apply sink_pad_model_of_left_context
  intro c hc x m hm
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hc
  simpa [AstraC3.linearWord, leading, MatrixInterp.eval] using zero a x m hm

/-- Under strictness the regular-binary, matching-sink configuration gives the hybrid
quadratic model with tail-independent cubic coefficients at every prefix length. -/
theorem strict_sink_three_state_pad_model (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (diag : leading I .t s s = leading I .f s s)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0) (k : ℕ) :
    PadModelFor I k 1 (fun _ => true) (sinkPadTerms k 2) leftTritPadWord :=
  sink_pad_model_of_trit_word_zero I k 2
    (strict_sink_three_state_trit_word_zero I hw h00 hs s o sink hc diag hf ht)

end
end LogicUnity.Lanes.AstraC4
