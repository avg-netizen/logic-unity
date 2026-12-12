import LogicUnity.Lanes.AstraC4.TwoStatePersistence

/-! Binary differences when both binary digits have rank one and ternary one is regular. -/

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix
  Module DifferenceSpace

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem line_generator [FiniteDimensional ℝ V] {U : Submodule ℝ V}
    (hU : finrank ℝ U = 1) : ∃ u ∈ U, u ≠ 0 ∧ U = ℝ ∙ u := by
  have hne := Submodule.one_le_finrank_iff.mp hU.ge
  obtain ⟨u, hu, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨u, hu, h0, ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem u U).mpr hu)
  rw [hU, finrank_span_singleton h0]

private theorem regular_middle_lines {F T A B C : Module.End ℝ V}
    (rel : LinearRadix F T A B C) (hB : Function.Surjective B) :
    F.range.map B ≤ F.range ∧ T.range.map B ≤ T.range ∧
    T.range.map A = F.range ∧ F.range.map C = T.range := by
  have surj (P : Module.End ℝ V) : (P * B).range = P.range :=
    LinearMap.range_comp_of_range_eq_top P (LinearMap.range_eq_top.mpr hB)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.range_comp]
    change (B * F).range ≤ F.range
    rw [← rel.f2]
    exact LinearMap.range_comp_le_range _ _
  · rw [← LinearMap.range_comp]
    change (B * T).range ≤ T.range
    rw [← rel.t0]
    exact LinearMap.range_comp_le_range _ _
  · rw [← LinearMap.range_comp]
    change (A * T).range = F.range
    rw [← rel.f1, surj]
  · rw [← LinearMap.range_comp]
    change (C * F).range = T.range
    rw [← rel.t1, surj]

private theorem binary_agree_on_common_line [FiniteDimensional ℝ V]
    {F T A B C : Module.End ℝ V} (rel : LinearRadix F T A B C)
    (hF : finrank ℝ F.range = 1) (bB : Function.Bijective B)
    (same : F.range = T.range) :
    ∀ x ∈ F.range, T x = F x := by
  obtain ⟨bF, _, aT, _⟩ := regular_middle_lines rel bB.2
  obtain ⟨u, hu, hu0, u_span⟩ := line_generator hF
  have coeff {x : V} (hx : x ∈ F.range) : ∃ c : ℝ, c • u = x :=
    Submodule.mem_span_singleton.mp (u_span ▸ hx)
  obtain ⟨f, hf⟩ := coeff (LinearMap.mem_range_self F u)
  obtain ⟨t, ht⟩ := coeff (same.symm ▸ LinearMap.mem_range_self T u)
  obtain ⟨p, hp⟩ := coeff (bF (Submodule.mem_map_of_mem hu))
  obtain ⟨a, ha⟩ := coeff (aT ▸ Submodule.mem_map_of_mem (same ▸ hu))
  have hp0 : p ≠ 0 := by
    intro h
    apply hu0
    apply bB.1
    rw [map_zero, ← hp, h, zero_smul]
  have left : p * f = t * a := smul_left_injective ℝ hu0 (by
    simpa only [Module.End.mul_apply, ← hf, ← ht, ← hp, ← ha, map_smul, smul_smul]
      using LinearMap.congr_fun rel.f1 u)
  have right : a * t = t * p := smul_left_injective ℝ hu0 (by
    simpa only [Module.End.mul_apply, ← ht, ← hp, ← ha, map_smul, smul_smul]
      using LinearMap.congr_fun rel.t0 u)
  have ft : f = t := by
    apply mul_left_cancel₀ hp0
    rw [left, mul_comm t a, right, mul_comm]
  intro x hx
  obtain ⟨r, rfl⟩ := coeff hx
  rw [map_smul, map_smul, ← hf, ← ht, ft]

private theorem distinct_binary_lines_descend [FiniteDimensional ℝ V]
    {F T A B C : Module.End ℝ V} (hV : finrank ℝ V = 2)
    (rel : LinearRadix F T A B C) (hF : finrank ℝ F.range = 1)
    (hT : finrank ℝ T.range = 1) (bB : Function.Bijective B) (distinct : F.range ≠ T.range) :
    F * (T - F) = 0 ∧ T * (T - F) = 0 := by
  obtain ⟨bF, bT, aT, cF⟩ := regular_middle_lines rel bB.2
  have aF : F.range.map A ≤ F.range := by
    rw [← LinearMap.range_comp]
    change (A * F).range ≤ F.range
    rw [← rel.f0]
    exact LinearMap.range_comp_le_range _ _
  obtain ⟨u, hu, hu0, u_span⟩ := line_generator hF
  obtain ⟨v, hv, hv0, v_span⟩ := line_generator hT
  have coeffF {x : V} (hx : x ∈ F.range) : ∃ c : ℝ, c • u = x :=
    Submodule.mem_span_singleton.mp (u_span ▸ hx)
  have coeffT {x : V} (hx : x ∈ T.range) : ∃ c : ℝ, c • v = x :=
    Submodule.mem_span_singleton.mp (v_span ▸ hx)
  have top : F.range ⊔ T.range = ⊤ := by
    have disj : Disjoint F.range T.range := by
      rw [disjoint_iff]
      by_contra hn
      have lower := Submodule.one_le_finrank_iff.mpr hn
      have eF := Submodule.eq_of_le_of_finrank_le inf_le_left (hF ▸ lower)
      have eT := Submodule.eq_of_le_of_finrank_le inf_le_right (hT ▸ lower)
      exact distinct (eF.symm.trans eT)
    apply Submodule.eq_top_of_finrank_eq
    have h := F.range.finrank_sup_add_finrank_inf_eq T.range
    rw [disj.eq_bot, finrank_bot, add_zero, hF, hT] at h
    exact h.trans hV.symm
  have zero_on_generators (P : Module.End ℝ V) (pu : P u = 0) (pv : P v = 0) : P = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (top ▸ Submodule.mem_top :
      x ∈ F.range ⊔ T.range)
    obtain ⟨r, rfl⟩ := coeffF hy
    obtain ⟨s, rfl⟩ := coeffT hz
    simp [pu, pv]
  obtain ⟨f, hf⟩ := coeffF (LinearMap.mem_range_self F u)
  obtain ⟨g, hg⟩ := coeffF (LinearMap.mem_range_self F v)
  obtain ⟨h, hh⟩ := coeffT (LinearMap.mem_range_self T u)
  obtain ⟨t, ht⟩ := coeffT (LinearMap.mem_range_self T v)
  obtain ⟨p, hp⟩ := coeffF (bF (Submodule.mem_map_of_mem hu))
  obtain ⟨q, hq⟩ := coeffT (bT (Submodule.mem_map_of_mem hv))
  obtain ⟨a, ha⟩ := coeffF (aF (Submodule.mem_map_of_mem hu))
  obtain ⟨b, hb⟩ := coeffF (aT ▸ Submodule.mem_map_of_mem hv)
  obtain ⟨c, hc⟩ := coeffT (cF ▸ Submodule.mem_map_of_mem hu)
  have hp0 : p ≠ 0 := by
    intro e
    apply hu0
    apply bB.1
    rw [map_zero, ← hp, e, zero_smul]
  have hq0 : q ≠ 0 := by
    intro e
    apply hv0
    apply bB.1
    rw [map_zero, ← hq, e, zero_smul]
  have f1u : p * f = h * b := smul_left_injective ℝ hu0 (by
    simpa only [Module.End.mul_apply, ← hp, ← hf, ← hh, ← hb, map_smul, smul_smul]
      using LinearMap.congr_fun rel.f1 u)
  have f1v : q * g = t * b := smul_left_injective ℝ hu0 (by
    simpa only [Module.End.mul_apply, ← hq, ← hg, ← ht, ← hb, map_smul, smul_smul]
      using LinearMap.congr_fun rel.f1 v)
  have f2u : c * g = f * p := smul_left_injective ℝ hu0 (by
    simpa only [Module.End.mul_apply, ← hc, ← hg, ← hf, ← hp, map_smul, smul_smul]
      using LinearMap.congr_fun rel.f2 u)
  have t0u : a * h = h * q := smul_left_injective ℝ hv0 (by
    simpa only [Module.End.mul_apply, ← ha, ← hh, ← hq, map_smul, smul_smul]
      using LinearMap.congr_fun rel.t0 u)
  have t0v : b * h = t * q := smul_left_injective ℝ hv0 (by
    simpa only [Module.End.mul_apply, ← hb, ← hh, ← ht, ← hq, map_smul, smul_smul]
      using LinearMap.congr_fun rel.t0 v)
  have f0v : b * f = g * a := smul_left_injective ℝ hu0 (by
    simpa only [Module.End.mul_apply, ← hb, ← hf, ← hg, ← ha, map_smul, smul_smul]
      using LinearMap.congr_fun rel.f0 v)
  have pf : p * f = t * q := by linarith only [f1u, t0v, mul_comm h b]
  have hf0 : f ≠ 0 := by
    intro e
    have ht0 : t = 0 := by simpa only [e, mul_zero, zero_eq_mul, hq0, or_false] using pf
    have hg0 : g = 0 := by simpa only [ht0, zero_mul, mul_eq_zero, hq0, false_or] using f1v
    have F0 := zero_on_generators F (by simp [← hf, e]) (by simp [← hg, hg0])
    rw [F0, LinearMap.range_zero, finrank_bot] at hF
    exact Nat.zero_ne_one hF
  have hh0 : h ≠ 0 := by
    intro e
    have : p * f = 0 := by simpa [e] using f1u
    exact mul_ne_zero hp0 hf0 this
  have hg0 : g ≠ 0 := by
    intro e
    have : f * p = 0 := by simpa [e] using f2u.symm
    exact mul_ne_zero hf0 hp0 this
  have aq : a = q := mul_right_cancel₀ hh0 (t0u.trans (mul_comm h q))
  have ft : f = t := by
    apply mul_left_cancel₀ (mul_ne_zero hq0 hg0)
    calc
      (q * g) * f = (t * b) * f := by rw [f1v]
      _ = t * (b * f) := mul_assoc _ _ _
      _ = (q * g) * t := by rw [f0v, aq]; ring
  have gh : g * h = f * f := by
    apply mul_left_cancel₀ hq0
    calc
      q * (g * h) = (g * q) * h := by ring
      _ = (b * f) * h := by rw [f0v, aq]
      _ = (b * h) * f := by ring
      _ = q * (f * f) := by rw [t0v, ← ft]; ring
  refine ⟨zero_on_generators _ ?_ ?_, zero_on_generators _ ?_ ?_⟩
  · simp only [Module.End.mul_apply, LinearMap.sub_apply, map_sub, ← hf, ← hh, ← hg,
      map_smul, smul_smul]
    rw [mul_comm h g, gh, sub_self]
  · simp only [Module.End.mul_apply, LinearMap.sub_apply, map_sub, ← ht, ← hg, ← hf,
      map_smul, smul_smul]
    rw [← ft, mul_comm f g, sub_self]
  · simp only [Module.End.mul_apply, LinearMap.sub_apply, map_sub, ← hf, ← hh, ← ht,
      map_smul, smul_smul]
    rw [← ft, mul_comm h f, sub_self]
  · simp only [Module.End.mul_apply, LinearMap.sub_apply, map_sub, ← ht, ← hg, ← hh,
      map_smul, smul_smul]
    rw [← ft, gh, sub_self]

private theorem word_two_zero_of_descent {F E : Module.End ℝ V} (S : Submodule ℝ V)
    (enters : ∀ x, E x ∈ S) (stays : ∀ x ∈ S, F x ∈ S) (kills : ∀ x ∈ S, E x = 0)
    (w : List Bool) (hw : 2 ≤ w.count true) : word F E w = 0 := by
  have lands (x : V) (u : List Bool) (h : x ∈ S ∨ 1 ≤ u.count true) : word F E u x ∈ S := by
    induction u with
    | nil => simpa using h
    | cons b u ih =>
      cases b
      · simpa only [word_cons, Bool.false_eq_true, if_false, Module.End.mul_apply] using
          stays _ (ih (by simpa using h))
      · simpa only [word_cons, if_true, Module.End.mul_apply] using enters (word F E u x)
  apply LinearMap.ext
  intro x
  change word F E w x = 0
  apply word_mem_then_zero F E x S 1 1 _ _ w hw
  · exact fun u hu => lands x u (.inr hu)
  · intro y hy u hu
    induction u with
    | nil => simp at hu
    | cons b u ih =>
      cases b
      · simp [Module.End.mul_apply, ih (by simpa using hu)]
      · simpa only [word_cons, if_true, Module.End.mul_apply] using
          kills _ (lands y u (.inl hy))

/-- On a two-dimensional exact radix component with rank-one binary digits and
invertible ternary one, two binary differences suffice to kill any word. -/
theorem singular_binary_plane_two_differences_zero [FiniteDimensional ℝ V]
    {F T A B C : Module.End ℝ V} (hV : finrank ℝ V = 2)
    (rel : LinearRadix F T A B C) (hF : finrank ℝ F.range = 1)
    (hT : finrank ℝ T.range = 1) (bB : Function.Bijective B)
    (w : List Bool) (hw : 2 ≤ w.count true) : word F (T - F) w = 0 := by
  by_cases same : F.range = T.range
  · have agree := binary_agree_on_common_line rel hF bB same
    apply word_two_zero_of_descent F.range _ (fun x _ => LinearMap.mem_range_self F x) _ w hw
    · intro x
      exact F.range.sub_mem (same.symm ▸ LinearMap.mem_range_self T x) (LinearMap.mem_range_self F x)
    · exact fun x hx => sub_eq_zero.mpr (agree x hx)
  · obtain ⟨fE, tE⟩ := distinct_binary_lines_descend hV rel hF hT bB same
    apply word_two_zero_of_descent (F.ker ⊓ T.ker) _ _ _ w hw
    · exact fun x => ⟨LinearMap.congr_fun fE x, LinearMap.congr_fun tE x⟩
    · intro x hx
      rw [show F x = 0 from hx.1]
      exact Submodule.zero_mem _
    · intro x hx
      exact sub_eq_zero.mpr (hx.2.trans hx.1.symm)

/-- For an original two-state component of a strict candidate, singular binary
digits and regular ternary one give the same threshold on the padded words. -/
theorem strict_twoState_singular_binary_word_zero (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (hf : (localDigit I o .f).det = 0) (ht : (localDigit I o .t).det = 0)
    (hb : (localDigit I o .d1).det ≠ 0) (w : List Bool) (hwc : 2 ≤ w.count true) :
    bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w = 0 := by
  have rel := componentMinor_linearRadix I o e hc hw
  have f_rank := twoState_strict_singular_minor_rank_one I o e hc hw h00 hs (a := .f) trivial hf
  have t_rank := twoState_strict_singular_minor_rank_one I o e hc hw h00 hs (a := .t) trivial ht
  have b_reg := twoState_minor_bijective_of_regular I o e hc .d1 hb
  apply local_bitTerm_zero_of_componentMinor I o e hc 2 (by decide) _ w hwc
  exact singular_binary_plane_two_differences_zero (by simp) rel f_rank t_rank b_reg

/-- Every persistent two-state component of a strict candidate has singular
ternary one, regardless of the ranks of its binary digits. -/
theorem strict_persistent_twoState_middle_singular (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (e : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i ∈ Set.range e)
    (persistent : ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0) :
    (localDigit I o .d1).det = 0 := by
  by_contra hb
  by_cases hf : (localDigit I o .f).det = 0
  · have ht := (binary_singular_iff_of_regular_middle (local_relations I hw o) hb).mp hf
    obtain ⟨w, hwc, hn⟩ := persistent 2
    exact hn (strict_twoState_singular_binary_word_zero I hw h00 hs o e hc hf ht hb w hwc)
  · exact hb (local_middle_singular_of_persistent I hw h00 o hf persistent)

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.singular_binary_plane_two_differences_zero
#print axioms LogicUnity.Lanes.AstraC4.strict_twoState_singular_binary_word_zero
#print axioms LogicUnity.Lanes.AstraC4.strict_persistent_twoState_middle_singular
