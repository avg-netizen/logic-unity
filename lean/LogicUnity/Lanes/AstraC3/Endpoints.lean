import LogicUnity.Lanes.AstraC3.StableRange
import LogicUnity.Lanes.AstraC3.Reduction
import LogicUnity.Lanes.AstraC3.Swap

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix

/-- Any two nonsingular ternary digits suffice to rule out a strict rule. -/
theorem no_strict_of_two_ternary (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients)
    (pair : ((leading I .d0).det ≠ 0 ∧ (leading I .d1).det ≠ 0) ∨
      ((leading I .d0).det ≠ 0 ∧ (leading I .d2).det ≠ 0) ∨
      ((leading I .d1).det ≠ 0 ∧ (leading I .d2).det ≠ 0)) :
    ∀ r, ¬ I.StrictlyOrients r := by
  let G := componentDigit I
  have rel := radix_components I hw
  have dc {s : Sym} (hd : IsDigit s) (h : (leading I s).det ≠ 0) :
      (G s).det ≠ 0 := (component_det I hd).trans_ne h
  have four : let D := fun k : ℕ => (G .f)^k * (G .t-G .f)
              ∀ a b c d, D a * D b * D c * D d = 0 := by
    rcases pair with ⟨ha,hb⟩ | ⟨ha,hc⟩ | ⟨hb,hc⟩
    · exact endpoint_four rel (dc trivial ha) (Or.inl (dc trivial hb)) (compressed_f_trace_pos I h00).ne'
    · exact endpoint_four rel (dc trivial ha) (Or.inr (dc trivial hc)) (compressed_f_trace_pos I h00).ne'
    · have rev : RadixRelations (G .t) (G .f) (G .d2) (G .d1) (G .d0) :=
        ⟨rel.t2,rel.t1,rel.t0,rel.f2,rel.f1,rel.f0⟩
      exact swap_four _ _ (endpoint_four rev (dc trivial hc) (Or.inl (dc trivial hb))
        (compressed_digit_trace_pos I .t h00).ne')
  apply Moments4.no_strict_of_bitDegree4 I hw h00
  intro m hm
  simp [MatrixInterp.coef, five_differences_of_four I (lift_four_differences I four) m hm]

theorem no_strict_of_ternary_endpoints (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) (ha : (leading I .d0).det ≠ 0) (hc : (leading I .d2).det ≠ 0) :
    ∀ r, ¬ I.StrictlyOrients r := no_strict_of_two_ternary I h00 hw (Or.inr (Or.inl ⟨ha,hc⟩))

end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.no_strict_of_ternary_endpoints
#print axioms LogicUnity.Lanes.AstraC3.no_strict_of_two_ternary
