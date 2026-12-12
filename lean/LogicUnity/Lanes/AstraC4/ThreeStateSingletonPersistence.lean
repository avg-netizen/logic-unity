import LogicUnity.Lanes.AstraC4.SinkSingleton
import LogicUnity.Lanes.AstraC4.SourceThreeStatePersistence

/-! Locating binary persistence when one component consists of three states. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace
noncomputable section

private theorem inClass_change_origin (I : MatrixInterp 4) {o p : Fin 4}
    (hp : InClass I o p) (i : Fin 4) : InClass I p i ↔ InClass I o i :=
  ⟨fun hi => ⟨returns_trans I hi.1 hp.1, returns_trans I hp.2 hi.2⟩,
   fun hi => ⟨returns_trans I hi.1 hp.2, returns_trans I hp.1 hi.2⟩⟩

/-- Equal binary diagonals on the singleton force arbitrarily long surviving
difference words on the complementary three-state component. -/
theorem strict_three_state_persistent_of_matching_singleton (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (eq : leading I .t s s = leading I .f s s) :
    ∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0 := by
  obtain ⟨p, hp⟩ := strict_dim4_persistent_local_difference I hw h00 hs
  by_cases hps : p = s
  · subst p
    have alone (i : Fin 4) : InClass I s i ↔ i = s := by
      refine ⟨fun hi => ?_, fun e => by subst i; exact ⟨returns_refl I s, returns_refl I s⟩⟩
      by_contra ne
      have his : InClass I i s := ⟨hi.2, hi.1⟩
      exact (hc s).mp ((inClass_change_origin I ((hc i).mpr ne) s).mp his) rfl
    have same : localDigit I s .t = localDigit I s .f := by
      ext i j
      by_cases hi : i = s <;> by_cases hj : j = s <;>
        simp [localDigit, localBlock, alone, hi, hj, eq]
    obtain ⟨w, hwc, hne⟩ := hp 1
    exfalso
    apply hne
    rw [same, sub_self]
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨true, List.count_pos_iff.mp (by omega : 0 < w.count true), rfl⟩
  · have cls := inClass_change_origin I ((hc p).mpr hps)
    have same (a : Sym) : localDigit I p a = localDigit I o a := by
      ext i j
      have h := and_congr (cls i) (cls j)
      by_cases hi : InClass I p i ∧ InClass I p j
      · simp [localDigit, localBlock, hi, h.mp hi]
      · simp only [localDigit, localBlock, if_neg hi, if_neg (mt h.mpr hi)]
    simpa only [same] using hp

/-- A nonzero middle trit on a sink forces persistence on its three-state complement.
When the two binary digits there are regular, they disagree on a complementary ternary
kernel line and two differences annihilate the ternary image plane. -/
theorem strict_sink_three_state_component_structure (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (s o : Fin 4) (sink : SinkSingleton I s) (hc : ∀ i, InClass I o i ↔ i ≠ s)
    (hb : leading I .d1 s s ≠ 0)
    (hf : (localDigit I o .f).det ≠ 0) (ht : (localDigit I o .t).det ≠ 0) :
    let D := threeStateDigit I s
    let A := D .d0
    Module.finrank ℝ A.range = 2 ∧ IsCompl A.range A.ker ∧
      (∃ x ∈ A.ker, D .t x ≠ D .f x) ∧
      ∀ w : List Bool, 2 ≤ w.count true → ∀ x ∈ A.range,
        word (D .f) (D .t - D .f) w x = 0 :=
  strict_persistent_three_state_component_structure I hw h00 hs s o hc hf ht
    (strict_three_state_persistent_of_matching_singleton I hw h00 hs s o hc
      (sinkSingleton_binary_eq_of_d1_ne_zero I s sink hw hb))

end
end LogicUnity.Lanes.AstraC4
