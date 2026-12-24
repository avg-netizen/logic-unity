import LogicUnity.CrossRepo.RoadWeakBaseBasOrd
/-! Controls for RoadWeakBaseBas*. The rows over a step use T(j) only at places j ≥ 4 (`rows_agree`); so for the library's `Segment T` it is enough to take `Stp.of B`, B the code of T(5). -/
namespace LogicUnity.CrossRepo.WeakBase.Bas
open RCA0 Urd
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐] {S S' : Stp 𝔐}
theorem Tb_agree (h : ∀ j, nu 4 ≤ j → S.T j = S'.T j) {j : 𝔐.N} (hj : nu 4 ≤ j) (k : 𝔐.N) : Tb S k j = Tb S' k j := by
  refine strong1 (R := fun k => Tb S k j = Tb S' k j) (by rdd [(fn_Tb S).app2, (fn_Tb S').app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero, Tb_zero, h j hj]
  · rw [Tb_succ, Tb_succ, ih _ (lt_succ_self _)]
theorem Lb_agree (h : ∀ j, nu 4 ≤ j → S.T j = S'.T j) {j : 𝔐.N} (hj : nu 4 ≤ j) (k P Q : 𝔐.N) : Lb S k P Q j = Lb S' k P Q j := by rw [Lb, Lb, Tb_agree h hj]
theorem mvR_agree (h : ∀ j, nu 4 ≤ j → S.T j = S'.T j) (k P Q d K w : 𝔐.N) : mvR S k P Q d K w = mvR S' k P Q d K w := by
  have f : frs S k P Q = frs S' k P Q := by rw [frs, frs, Lb_agree h (slo_ge _)]
  rw [mvR, mvR, f, Lb_agree h (slo_ge _)]
/-- **Two steps that agree at the places j ≥ 4 give the same rows.** -/
theorem rows_agree (h : ∀ j, nu 4 ≤ j → S.T j = S'.T j) (p k : 𝔐.N) : RR S k p = RR S' k p ∧ Rl S k p = Rl S' k p := by
  refine strong2 (R := fun p k => RR S k p = RR S' k p ∧ Rl S k p = Rl S' k p) (by rdd [(fn_RR S).app2, (fn_Rl S).app2, (fn_RR S').app2, (fn_Rl S').app2]) (fun p ih k => ⟨?_, ?_⟩) p k
  · unfold RR; rw [(RR_ex S).choose_spec.choose_spec.2.2.1 k p, (RR_ex S').choose_spec.choose_spec.2.2.1 k p]
    refine src_congr (fun h => (ih _ (tl_lt h) _).1) fun h' => ?_
    obtain ⟨a, b, c, -⟩ := mp_lt h'
    rw [mvR_agree h]
    exact congr (congr (congrArg₂ (fun x y => mvR S' k x y (leng (mpk p))) (ih _ a k).1 (ih _ b k).1) (ih _ c k).2) rfl
  · by_cases h : p = 0
    · rw [h, Rl_nil, Rl_nil]
    · unfold Rl; rw [(RR_ex S).choose_spec.choose_spec.2.2.2 k p, (RR_ex S').choose_spec.choose_spec.2.2.2 k p, if_neg h, if_neg h]
      exact congrArg₂ cons (ih _ (hd_lt h) k).1 (ih _ (tl_lt h) k).2
example (h : ∀ j, nu 4 ≤ j → S.T j = S'.T j) (p : 𝔐.N) : prt S p = prt S' p := by rw [prt, prt, (rows_agree h _ _).1]
/-- The order of the tapes over S, written with one source for each tape. -/
example {U V : 𝔐.N} (h : Tp S U) (k : Tp S V) : tLt S U V ↔ ∀ p q, Leg p → Leg q → prt S p = U → prt S q = V → sLt p q := by
  obtain ⟨p, hp, rfl⟩ := h; obtain ⟨q, hq, rfl⟩ := k
  refine ⟨fun l p' q' h' k' e f => ?_, fun l => (tLt_prt hp hq).mpr (l p q hp hq rfl rfl)⟩
  rw [← e, ← f] at l; exact (tLt_prt h' k').mp l
#print axioms rows_agree
#print axioms unique_reading
#print axioms prt_iff
#print axioms tp_lin
#print axioms tp_wo
#print axioms change
#print axioms carry
#print axioms order_any
end LogicUnity.CrossRepo.WeakBase.Bas
