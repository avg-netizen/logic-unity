import LogicUnity.Lanes.AstraC3.LocalLift
import LogicUnity.Lanes.AstraC3.Middle
import LogicUnity.Lanes.AstraC3.Residual

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

/-- A regular ternary middle digit is impossible under strictness. No connectivity
or determinant condition on the binary digits is assumed. -/
theorem no_strict_of_regular_middle (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) (hb : (leading I .d1).det ≠ 0) : ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  have orig {s} (hd : IsDigit s) := strict_rank_ge_three I hw h00 hs hd
  have full : (leading I .d1).rank = 4 := by
    simpa using (leading I .d1).rank_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hb))
  have internal := four_of_local I (by
    intro o
    let G := localDigit I o
    have eq := local_relations I hw o
    have comp {s} (hd : IsDigit s) : 3 ≤ (G s).rank := (orig hd).trans (rank_localBlock I o _ (leading_supported I hd))
    have b : (G .d1).det ≠ 0 := by
      intro h
      have le := rank_localBlock I o _ (leading_supported I (a:=.d1) trivial)
      change (leading I .d1).rank ≤ (G .d1).rank at le
      rw [full,rank_three_of_singular h (comp trivial)] at le
      omega
    by_cases hf : (G .f).det = 0
    · by_cases ha : (G .d0).det = 0
      · by_cases hc : (G .d2).det = 0
        · have e := congrArg Matrix.det eq.t1
          rw [Matrix.det_mul,Matrix.det_mul,hf,mul_zero] at e
          have ht := (mul_eq_zero.mp e).resolve_right b
          exact middle_four eq b
            ((rank_three_of_singular hf (comp trivial)).trans (rank_three_of_singular ha (comp trivial)).symm)
            ((rank_three_of_singular ht (comp trivial)).trans (rank_three_of_singular hc (comp trivial)).symm)
            (local_trace_pos I h00 o .f).ne'
        · have rev : RadixRelations (G .t) (G .f) (G .d2) (G .d1) (G .d0) :=
            ⟨eq.t2,eq.t1,eq.t0,eq.f2,eq.f1,eq.f0⟩
          exact swap_four _ _ (endpoint_four rev hc (Or.inl b) (local_trace_pos I h00 o .t).ne')
      · exact endpoint_four eq ha (Or.inl b) (local_trace_pos I h00 o .f).ne'
    · obtain ⟨X,xd,tx,_,_,h2,h3⟩ := radix_translation eq hf b
      have ha := ((radix_determinants eq hf).2.1 b).2.trans_ne b
      have un := translation_unipotent xd hf ha (local_trace_pos I h00 o .f).ne' h2 h3
      dsimp only
      intro a b c d
      change (G .f)^a * (G .t-G .f) * ((G .f)^b * (G .t-G .f)) *
        ((G .f)^c * (G .t-G .f)) * ((G .f)^d * (G .t-G .f)) = 0
      change G .t = G .f * X at tx
      rw [tx]
      exact unipotent_four un h2 a b c d)
  apply Moments4.no_strict_of_bitDegree4 I hw h00 _ r hs
  intro m hm
  simp [MatrixInterp.coef, five_differences_of_four I (lift_four_differences I internal) m hm]

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.no_strict_of_regular_middle
