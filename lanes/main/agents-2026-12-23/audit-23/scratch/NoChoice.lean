import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartExamples

/-! audit-23: the structure `linear` on the natural numbers has no definable choice (said on the page, no theorem of the library). -/
namespace LogicUnity.CrossRepo.MainCoitPart
open Set Filter
set_option autoImplicit false

theorem linear_no_choice : ¬ linear.Choice := by
  intro ch
  have ev (b : ℕ) : EventuallyAffine fun x => 2 * x + b := ⟨2, b, .inr (.inr le_rfl), .of_forall fun x => by push_cast; ring⟩
  have f0 : (fun t : Fin 2 → ℕ => t 0) ∈ linear.fn 2 := linear.coord 0
  have f1 (b : ℕ) : (fun t : Fin 2 → ℕ => 2 * t 1 + b) ∈ linear.fn 2 := .inr ⟨1, _, ev b, rfl⟩
  obtain ⟨f, hf, c⟩ := ch (n := 1) (linear.inter (linear.compl (linear.lt f0 (f1 0))) (linear.lt f0 (f1 2)))
  have key (x : ℕ) : 2 * f (fun _ => x) ≤ x ∧ x < 2 * f (fun _ => x) + 2 := by
    have s0 (y : ℕ) : sn (fun _ : Fin 1 => x) y 0 = x := by simp [sn, Fin.snoc]
    have s1 (y : ℕ) : sn (fun _ : Fin 1 => x) y 1 = y := by simp [sn, Fin.snoc]
    have := c (fun _ => x) (x / 2) (by
      simp only [mem_inter_iff, mem_compl_iff, mem_setOf_eq, s0, s1]; omega)
    simp only [mem_inter_iff, mem_compl_iff, mem_setOf_eq, s0, s1] at this
    omega
  have hf : f ∈ linFn 1 := hf
  rcases hf with ⟨d, rfl⟩ | ⟨i, φ, ⟨a, b, -, e⟩, rfl⟩
  · have := key (2 * d + 2); simp only at this; omega
  · obtain ⟨N, hN⟩ := eventually_atTop.mp e
    have h1 := hN N le_rfl
    have h2 := hN (N + 2) (by omega)
    have k1 := key N
    have k2 := key (N + 2)
    simp only at k1 k2
    push_cast at h2
    have : (φ (N + 2) : ℤ) = φ N + 2 * a := by rw [h1, h2]; ring
    omega
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.linear_no_choice
