import LogicUnity.Lanes.AstraC4.FilteredDifferenceDegree
import LogicUnity.Lanes.AstraC4.TernaryImage

/-! The binary difference for ternary digits with the same image and kernel line. -/

namespace LogicUnity.Lanes.AstraC4

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {F T A B C : Module.End ℝ V}

/-- If the ternary image and kernel coincide in a line, the two binary digits
agree on the line and on the quotient by it. -/
theorem incident_plane_binary_descent (rel : LinearRadix F T A B C)
    (bf : Function.Bijective F) (bt : Function.Bijective T)
    (hA : Module.finrank ℝ A.range = 1) (incident : A.ker = A.range) :
    (∀ x, T x - F x ∈ A.range) ∧ (∀ x ∈ A.range, T x = F x) := by
  obtain ⟨rB, rC, fw, tw⟩ := rel.common_image bf bt
  obtain ⟨_, fb, _, _, ta, _⟩ := rel.kernel_permutations bf bt
  have kB : B.ker = A.range := by rw [← ta, incident, tw]
  have kC : C.ker = A.range := by rw [← fb, kB, fw]
  obtain ⟨f, hf, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hA
    (ternaryRestrict A.range F fw.le)
  obtain ⟨t, ht, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hA
    (ternaryRestrict A.range T tw.le)
  have onF (y : V) (hy : y ∈ A.range) : F y = f • y :=
    congrArg Subtype.val (LinearMap.congr_fun hf ⟨y, hy⟩)
  have onT (y : V) (hy : y ∈ A.range) : T y = t • y :=
    congrArg Subtype.val (LinearMap.congr_fun ht ⟨y, hy⟩)
  have nonzero : ∃ x : V, A x ≠ 0 := by
    by_contra! hzero
    have h : A = 0 := LinearMap.ext hzero
    rw [LinearMap.range_eq_bot.mpr h, finrank_bot] at hA
    exact Nat.zero_ne_one hA
  obtain ⟨x₀, hx₀⟩ := nonzero
  have ht₀ : t ≠ 0 := by
    intro h
    apply hx₀
    apply bt.1
    rw [map_zero, onT _ (LinearMap.mem_range_self A x₀), h, zero_smul]
  have rightF (x : V) : A (F x) = f • A x := by
    change (A * F) x = _
    rw [← rel.f0]
    exact onF _ (LinearMap.mem_range_self A x)
  have shiftT (x : V) : T x - t • x ∈ A.range := by
    rw [← kC, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero]
    change (C * T) x = _
    rw [← rel.t2]
    exact onT _ (rC.le (LinearMap.mem_range_self C x))
  have rightT (D : Module.End ℝ V) (hD : D.ker = A.range) (x : V) :
      D (T x) = t • D x := by
    have h : T x - t • x ∈ D.ker := hD ▸ shiftT x
    simpa only [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] using h
  have ab (x : V) : A x = B x := by
    have h : T (A x) = B (T x) := LinearMap.congr_fun rel.t0 x
    rw [onT _ (LinearMap.mem_range_self A x), rightT B kB] at h
    exact smul_right_injective V ht₀ h
  have ft : f = t := by
    have h : F (B x₀) = A (T x₀) := LinearMap.congr_fun rel.f1 x₀
    rw [onF _ (rB.le (LinearMap.mem_range_self B x₀)), rightT A incident, ← ab] at h
    exact smul_left_injective ℝ hx₀ h
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · rw [← incident, LinearMap.mem_ker, map_sub, rightT A incident, rightF, ft, sub_self]
  · rw [onT y hy, onF y hy, ft]

/-- With the incident ternary line, a word containing two binary differences
vanishes. The first difference sends the input into the line and the second
annihilates it. -/
theorem incident_plane_two_differences_zero (rel : LinearRadix F T A B C)
    (bf : Function.Bijective F) (bt : Function.Bijective T)
    (hA : Module.finrank ℝ A.range = 1) (incident : A.ker = A.range)
    (w : List Bool) (hw : 2 ≤ w.count true) : DifferenceSpace.word F (T - F) w = 0 := by
  obtain ⟨enters, kills⟩ := incident_plane_binary_descent rel bf bt hA incident
  obtain ⟨_, _, fw, _⟩ := rel.common_image bf bt
  have lands (u : List Bool) (y : V) (hy : y ∈ A.range ∨ 1 ≤ u.count true) :
      DifferenceSpace.word F (T - F) u y ∈ A.range := by
    induction u with
    | nil => simpa using hy
    | cons b u ih =>
      cases b
      · simpa only [DifferenceSpace.word_cons, Bool.false_eq_true, if_false,
          Module.End.mul_apply] using fw.le (Submodule.mem_map_of_mem (ih (by simpa using hy)))
      · simpa only [DifferenceSpace.word_cons, if_true, Module.End.mul_apply,
          LinearMap.sub_apply] using enters (DifferenceSpace.word F (T - F) u y)
  apply LinearMap.ext
  intro x
  change DifferenceSpace.word F (T - F) w x = 0
  apply DifferenceSpace.word_mem_then_zero F (T - F) x A.range 1 1 _ _ w hw
  · exact fun u hu => lands u x (.inr hu)
  · intro y hy u hu
    induction u with
    | nil => simp at hu
    | cons b u ih =>
      cases b
      · simp [Module.End.mul_apply, ih (by simpa using hu)]
      · simpa only [DifferenceSpace.word_cons, if_true, Module.End.mul_apply,
          LinearMap.sub_apply] using sub_eq_zero.mpr (kills _ (lands u y (.inl hy)))

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.incident_plane_binary_descent
#print axioms LogicUnity.Lanes.AstraC4.incident_plane_two_differences_zero
