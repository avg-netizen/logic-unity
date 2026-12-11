import LogicUnity.Lanes.AstraC4.SourceBlockDegree

/-! The digit action on a sink row is affine in its own coordinate. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.OpusC Matrix

/-- A leading state with no outgoing off-diagonal digit entries. -/
def SinkSingleton (I : MatrixInterp 4) (s : Fin 4) : Prop :=
  ∀ a, IsDigit a → ∀ j, j ≠ s → leading I a s j = 0

variable (I : MatrixInterp 4) (s : Fin 4) (sink : SinkSingleton I s)
include sink

private theorem sink_mul (a b : Sym) (ha : IsDigit a) (j : Fin 5) :
    (I.mat a * I.mat b) s.castSucc j =
      leading I a s s * I.mat b s.castSucc j +
        I.mat a s.castSucc (Fin.last 4) * (if j = Fin.last 4 then 1 else 0) := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, I.bottom_row, Finset.sum_eq_single s]
  · rfl
  · intro k _ hk
    change leading I a s k * _ = 0
    rw [sink a ha k hk, zero_mul]
  · simp

/-- The right-marker rules at a sink, including the translations in the last column. -/
theorem sinkSingleton_right_marker (hw : I.WeaklyOrients) (j : Fin 5) :
    let R := I.mat .rmark s.castSucc j
    let p := fun a => leading I a s s * R +
        I.mat a s.castSucc (Fin.last 4) * (if j = Fin.last 4 then 1 else 0)
    R ≤ p .f ∧ p .d2 ≤ p .t := by
  have f := hw .fR s.castSucc j
  have t := hw .tR s.castSucc j
  simpa only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one,
    sink_mul I s sink .f .rmark trivial, sink_mul I s sink .d2 .rmark trivial,
    sink_mul I s sink .t .rmark trivial] using And.intro f t

/-- A positive entry in a leading right-marker column forces both dynamic scalar inequalities. -/
theorem sinkSingleton_of_positive_marker_entry (hw : I.WeaklyOrients) (j : Fin 4)
    (hj : 0 < leading I .rmark s j) :
    1 ≤ leading I .f s s ∧ leading I .d2 s s ≤ leading I .t s s := by
  obtain ⟨f,t⟩ := sinkSingleton_right_marker I s sink hw j.castSucc
  simp only [if_neg (Fin.castSucc_ne_last j), mul_zero, add_zero] at f t
  exact ⟨(mul_le_mul_iff_left₀ hj).mp ((one_mul _).le.trans f),
    (mul_le_mul_iff_left₀ hj).mp t⟩

/-- A strict sink has an exit via a digit translation or the normalized right marker. -/
theorem sinkSingleton_seen (h00 : ∀ a, 1 ≤ I.mat a 0 0) (hw : I.WeaklyOrients)
    {r : Rule} (hs : I.StrictlyOrients r) :
    (∃ a, IsDigit a ∧ 0 < I.mat a s.castSucc (Fin.last 4)) ∨
      0 < I.mat .rmark s.castSucc 0 ∨ 0 < I.mat .rmark s.castSucc (Fin.last 4) := by
  classical
  by_contra! h
  obtain ⟨hd,hr0,hrl⟩ := h
  have hs0 : s.castSucc ≠ 0 := by
    intro he
    rw [he] at hr0
    linarith [h00 .rmark]
  apply dim4_no_isolated_row (normMarkers I) s.castSucc hs0 (Fin.castSucc_ne_last s)
    (normMarkers_first I h00) (normMarkers_weak I hw) _ r (normMarkers_strict I hs)
  intro a j hj
  by_cases ha : IsDigit a
  · have hm : a ≠ .lmark ∧ a ≠ .rmark := by cases a <;> simp_all [IsDigit]
    rw [normMarkers_digit I a hm]
    refine Fin.lastCases ?_ (fun k => ?_) j hj
    · exact fun _ => le_antisymm (hd a ha) (I.nonneg _ _ _)
    · exact fun hk => sink a ha k (fun he => hk (congrArg Fin.castSucc he))
  cases a <;> try exact False.elim (ha trivial)
  case lmark =>
    change (if Kept s.castSucc then _ else 0) = 0
    exact if_neg (fun hk => hk.elim hs0 (Fin.castSucc_ne_last s))
  case rmark =>
    change (if Kept j then _ else 0) = 0
    split_ifs with hk
    · rcases hk with rfl | rfl
      · exact le_antisymm hr0 (I.nonneg _ _ _)
      · exact le_antisymm hrl (I.nonneg _ _ _)
    · rfl

private theorem sink_diag (a b : Sym) (ha : IsDigit a) :
    (I.mat a * I.mat b) s.castSucc s.castSucc = leading I a s s * leading I b s s := by
  simpa only [leading, Matrix.submatrix_apply, if_neg (Fin.castSucc_ne_last s), mul_zero, add_zero] using
    sink_mul I s sink a b ha s.castSucc

/-- A nonzero middle trit at a sink forces equality of the two binary diagonals. -/
theorem sinkSingleton_binary_eq_of_d1_ne_zero (hw : I.WeaklyOrients)
    (hb : leading I .d1 s s ≠ 0) : leading I .t s s = leading I .f s s := by
  have e2 := digit_eq_diagonal I hw (r := .f2) trivial s.castSucc
  have e4 := digit_eq_diagonal I hw (r := .t1) trivial s.castSucc
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one,
    sink_diag I s sink .f _ trivial, sink_diag I s sink .t _ trivial,
    sink_diag I s sink .d1 _ trivial, sink_diag I s sink .d2 _ trivial] at e2 e4
  by_cases hf : leading I .f s s = 0
  · rw [hf, mul_zero] at e4
    exact ((mul_eq_zero.mp e4).resolve_right hb).trans hf.symm
  · have hc := mul_left_cancel₀ hf (e2.trans (mul_comm _ _))
    rw [hc, mul_comm (leading I .d1 s s)] at e4
    exact mul_right_cancel₀ hb e4

/-- Unequal binary diagonals force the middle trit to vanish. Each nonzero
binary diagonal also forces the opposite endpoint trit to vanish. -/
theorem sinkSingleton_unequal_ternary (hw : I.WeaklyOrients)
    (hne : leading I .t s s ≠ leading I .f s s) :
    leading I .d1 s s = 0 ∧
      (leading I .f s s ≠ 0 → leading I .d2 s s = 0) ∧
      (leading I .t s s ≠ 0 → leading I .d0 s s = 0) := by
  have hb : leading I .d1 s s = 0 := by
    by_contra h
    exact hne (sinkSingleton_binary_eq_of_d1_ne_zero I s sink hw h)
  have f := digit_eq_diagonal I hw (r := .f2) trivial s.castSucc
  have t := digit_eq_diagonal I hw (r := .t0) trivial s.castSucc
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one,
    sink_diag I s sink .f _ trivial, sink_diag I s sink .t _ trivial,
    sink_diag I s sink .d1 _ trivial, hb, zero_mul] at f t
  exact ⟨hb, (mul_eq_zero.mp f).resolve_left, (mul_eq_zero.mp t).resolve_left⟩

omit sink in
/-- In particular, the sink at the first coordinate always has equal binary diagonals. -/
theorem sinkSingleton_zero_binary_eq (I : MatrixInterp 4) (sink0 : SinkSingleton I 0)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) (hw : I.WeaklyOrients) :
    leading I .t 0 0 = leading I .f 0 0 :=
  sinkSingleton_binary_eq_of_d1_ne_zero I 0 sink0 hw (ne_of_gt (lt_of_lt_of_le zero_lt_one (h00 .d1)))

/-- If the middle trit is nonzero on the sink, its complementary three-state component
has middle rank exactly two in a strict interpretation. -/
theorem strict_sink_component_middle_rank_two_of_d1_ne_zero (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ≠ s) (hb : leading I .d1 s s ≠ 0) :
    ((leading I .d1).submatrix s.succAbove s.succAbove).rank = 2 := by
  have zero : (leading I .d1).det = 0 := by
    by_contra h
    exact no_strict_of_regular_middle I h00 hw h r hs
  rw [Matrix.det_succ_row (leading I .d1) s, Finset.sum_eq_single s] at zero
  · simp [pow_add, ← mul_pow] at zero
    apply strict_singular_three_state_rank_two I hw h00 hs s o hc .d1 trivial
    rw [local_det_minor I s o hc]
    exact zero.resolve_left hb
  · intro j _ hj
    simp [sink .d1 trivial j hj]
  · simp

end LogicUnity.Lanes.AstraC4
