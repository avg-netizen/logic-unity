import LogicUnity.Lanes.AstraC3.PaddedModel
import LogicUnity.Lanes.AstraC4.ObservableRank
import LogicUnity.Lanes.AstraC4.TernaryPadCertificatePlane
import LogicUnity.Lanes.AstraC4.TernaryPadCertificateLine

/-! Marked moment obstructions from a fixed binary zero followed by a ternary pad. -/

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC3 Matrix
noncomputable section

private theorem bitNumber_snoc_false (p : List Bool) :
    bitNumber (p ++ [false]) = 2 * bitNumber p := by
  induction p with
  | nil => simp [bitNumber]
  | cons b p ih =>
    cases b
    · simp [bitNumber, ih]
    · simp [bitNumber, ih, pow_succ]
      omega

private theorem pad_model_of_fixed_false_with_offset (I : MatrixInterp 4) {k h D : ℕ} (hD : D ≤ 1)
    (offset : List Bool → List (Fin 3) → ℝ) (coeff : List Sym → List Sym → ℕ → ℝ)
    (formula :
      ∀ (p : List Bool) (c : List (Fin 3)) (s : List Bool), p.length = k → c.length = h →
      let pad := .f :: c.map tritSym
      let tail := binWord s ++ [.rmark]
      I.eval ([.lmark] ++ binWord p ++ pad ++ tail) 0 4 =
        offset (p ++ [false]) c +
          ∑ j ∈ Finset.range (D+1), ((bitNumber p).choose j : ℝ) * coeff pad tail j) :
    PadModelWhere I (k+1) h D PadPoint.endsInFalse := by
  let weight : PadKey → ℝ
    | .offset p c => offset p c
    | .term c s j =>
      coeff (.f :: c.map tritSym) (binWord s ++ [.rmark]) j / (if j = 0 then 1 else 2)
  refine ⟨weight, ?_⟩
  intro e hlen htrits hend
  obtain ⟨p, hp⟩ := List.getLast?_eq_some_iff.mp (beq_iff_eq.mp hend)
  have hplen : p.length = k := by simpa [hp] using hlen
  let pad := Sym.f :: e.trits.map tritSym
  let tail := binWord e.tailBits ++ [.rmark]
  have eval := formula p e.trits e.tailBits hplen htrits
  calc
    I.eval e.word 0 4 = I.eval ([.lmark] ++ binWord p ++ pad ++ tail) 0 4 := by
      simp [PadPoint.word, hp, pad, tail, binWord, List.append_assoc]
    _ = offset (p ++ [false]) e.trits +
          ∑ j ∈ Finset.range (D+1), ((bitNumber p).choose j : ℝ) * coeff pad tail j := eval
    _ = valueOfTerms weight (terms D e) := by
      obtain rfl | rfl : D = 0 ∨ D = 1 := by omega
      · simp [valueOfTerms, terms, weight, pad, tail, hp]
      · simp [valueOfTerms, terms, weight, pad, tail, Finset.sum_range_succ, hp,
          show List.range 2 = [0, 1] from rfl, bitNumber_snoc_false, Nat.cast_mul]
        ring

/-- For a prefix ending in binary zero, its value is twice that of the
preceding binary word. The degree-zero and degree-one moment models therefore
apply to polynomial formulas in the preceding word's value. -/
theorem pad_model_of_fixed_false_polynomial (I : MatrixInterp 4) {k h D : ℕ} (hD : D ≤ 1)
    (formula : ∃ coeff : List Sym → List Sym → ℕ → ℝ,
      ∀ (p : List Bool) (c : List (Fin 3)) (s : List Bool), p.length = k → c.length = h →
      let pad := .f :: c.map tritSym
      let tail := binWord s ++ [.rmark]
      I.eval ([.lmark] ++ binWord p ++ pad ++ tail) 0 4 =
        wordColumn I ([.lmark] ++ binWord p ++ pad) 0 +
          ∑ j ∈ Finset.range (D+1), ((bitNumber p).choose j : ℝ) * coeff pad tail j) :
    PadModelWhere I (k+1) h D PadPoint.endsInFalse := by
  obtain ⟨coeff, formula⟩ := formula
  apply pad_model_of_fixed_false_with_offset I hD
    (fun p c => wordColumn I ([.lmark] ++ binWord p ++ c.map tritSym) 0) coeff
  intro p c s hp hc
  simpa [binWord, List.append_assoc] using formula p c s hp hc

/-- It suffices that the binary–ternary pad send every marked suffix
difference to a subspace with the stated polynomial binary action. Anchor the
offset at the right marker with an empty binary tail. -/
theorem pad_model_of_fixed_false_gaps (I : MatrixInterp 4) {k h D : ℕ} (hD : D ≤ 1)
    (W : Submodule ℝ (Fin 4 → ℝ)) (coeff : ℕ → (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (binary : ∀ (p : List Bool) (v : Fin 4 → ℝ), p.length = k → v ∈ W →
      linearWord I (binWord p) *ᵥ v =
        ∑ j ∈ Finset.range (D+1), ((bitNumber p).choose j : ℝ) • coeff j v)
    (range : ∀ (c : List (Fin 3)) (s : List Bool), c.length = h →
      linearWord I (.f :: c.map tritSym) *ᵥ
        (wordColumn I (binWord s ++ [.rmark]) - wordColumn I [.rmark]) ∈ W) :
    PadModelWhere I (k+1) h D PadPoint.endsInFalse := by
  let offset (p : List Bool) (c : List (Fin 3)) :=
    I.eval ([.lmark] ++ binWord p ++ c.map tritSym ++ [.rmark]) 0 4
  let term (pad tail : List Sym) (j : ℕ) :=
    leftMarkerRow I (coeff j (linearWord I pad *ᵥ (wordColumn I tail - wordColumn I [.rmark])))
  apply pad_model_of_fixed_false_with_offset I hD offset term
  intro p c s hp hc
  let pad := Sym.f :: c.map tritSym
  let tail := binWord s ++ [.rmark]
  have gap := marked_gap_eq (d := 3) I (binWord p ++ pad) tail [.rmark]
  have leading : linearWord I (binWord p ++ pad) =
      ((binWord p ++ pad).map (LogicUnity.Lanes.AstraC2.leading I)).prod :=
    leading_eval I _
  rw [← leading, linearWord_append, ← Matrix.mulVec_mulVec] at gap
  change _ - _ = leftMarkerRow I (linearWord I (binWord p) *ᵥ
    (linearWord I pad *ᵥ (wordColumn I tail - wordColumn I [.rmark]))) at gap
  rw [binary p _ hp (range c s hc), map_sum] at gap
  simp only [map_smul, smul_eq_mul] at gap
  have gap' : I.eval ([.lmark] ++ binWord p ++ pad ++ tail) 0 4 -
      offset (p ++ [false]) c =
      ∑ j ∈ Finset.range (D+1), ((bitNumber p).choose j : ℝ) * term pad tail j := by
    simpa [offset, term, pad, tail, binWord, List.append_assoc] using gap
  exact (sub_eq_iff_eq_add.mp gap').trans (add_comm _ _)

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.pad_model_of_fixed_false_polynomial
#print axioms LogicUnity.Lanes.AstraC4.pad_model_of_fixed_false_gaps
