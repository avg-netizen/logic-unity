import LogicUnity.CrossRepo.WilkenIntervalLeast

/-!
# The two constraints on a reflected pattern when μ is ω
-/

namespace LogicUnity.CrossRepo.WilkenInterval

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws Min1)
open DotWilkenHeight
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeAllEpsBelowGamma0Walls (all_eps_below_gamma0_bridge)
open WilkenLocation (ExactWall Agreement)

noncomputable section

open DotWilkenBridgeOmegaTerminal (native_nu_omega_exact terminal_wall_omega_bounds)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open RnSerialCalibration (rows2_rows1)

/-- With μ = ω the only strict row-two target out of a ν point
is the first full cell after b·ω. -/
theorem omega_target {R : Rows} (hR : presents (· ≤ 2) false R)
    {b u₀ v' ξ_b : O} (hbA : b < A) (hEb : IsEps b) (hkb : kappaVal R b = b)
    (hμb : muVal R b = ω) (hu₀_comp : u₀ ∈ RnCarlsonRecurrence.CompI R b)
    (hξ_bμ : ξ_b ≤ muVal R b) (hu₀_eq_nu : u₀ = nuVal R b ξ_b)
    (hu₀v' : u₀ < v') (h2' : R 2 u₀ v') : v' = b * (ω + 1) := by
  obtain ⟨b1,bi⟩ := admissible_epsilon hEb
  have hv'_le_lhb : v' ≤ lhVal b :=
    (kappaVal_spec hR hbA).2.1.2 ((laws hR).trans
      ((laws hR).between (kappaVal_spec hR hbA).2.1.1 hu₀_comp.1 hu₀_comp.2)
      (rows2_rows1 hR h2'))
  have hlhb_lt_next : lhVal b < b * (ω + 2) := by
    simpa only [hkb] using (terminal_wall_omega_bounds hR hbA hEb hμb).2
  have hξω : ξ_b = ω := by
    refine (hμb ▸ hξ_bμ).antisymm (le_of_not_gt fun hlt => ?_)
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hlt
    have hlh2_self : lh2 R (nuVal R b (n : O)) = nuVal R b (n : O) := by
      cases n with
      | zero => simpa only [Nat.cast_zero, nuVal_zero hR b1 hbA bi] using lh2_nuVal_zero hR b1 hbA bi
      | succ m =>
        simpa only [Nat.cast_succ] using
          lh2_nuVal_succ_eq_self hR b1 hbA bi (hμb.symm ▸ Ordinal.natCast_lt_omega0 m)
    have hlh2_spec := isLhK_two_lh2_of_mem_compI hR hbA (hu₀_eq_nu ▸ hu₀_comp)
    rw [hlh2_self, ← hu₀_eq_nu] at hlh2_spec
    exact hu₀v'.not_ge (hlh2_spec.2 v' h2')
  subst hξω
  have hu₀_val : u₀ = b * ω := by rw [hu₀_eq_nu, native_nu_omega_exact hR hbA hEb hμb, hkb]
  have hdvd_v' : b ∣ v' := by
    rw [← hkb]
    exact ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 hbA bi hμb.ge).1 (hu₀_eq_nu ▸ h2')).2
  obtain ⟨k', hk'⟩ := hdvd_v'
  have hk'_gt : ω < k' :=
    (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 (hu₀_val ▸ hk' ▸ hu₀v')
  have hk'_lt : k' < ω + 2 :=
    (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1
      (hk' ▸ hv'_le_lhb.trans_lt hlhb_lt_next)
  have hk'_eq : k' = ω + 1 := le_antisymm
    (Order.lt_add_one_iff.1 (by simpa only [add_assoc, one_add_one_eq_two] using hk'_lt))
    (Order.add_one_le_of_lt hk'_gt)
  rw [hk', hk'_eq]

/-- Translating the second pattern back to the origin bounds its rank. -/
theorem Ranks.tail {R : Rows} (hR : presents (· ≤ 2) false R)
    {b v' a t : O} {Y_tail : Finset O} {f_tail : O → O}
    (hbA : b < A) (hEb : IsEps b) (hkb : kappaVal R b = b)
    (hv'_val : v' = b * (ω + 1)) (hlhb_eq : lhVal b = b * (ω + 1) + t)
    (tb : t < b) (hY_tail_rank : Ranks R Y_tail a)
    (htailB' : ∀ p ∈ Y_tail, v' < f_tail p ∧ f_tail p ≤ lhVal b)
    (htailM' : SeedMap R Y_tail f_tail) : a ≤ t := by
  obtain ⟨b1,bi⟩ := admissible_epsilon hEb
  let g_tail : O → O := fun p => f_tail p - b * (ω + 1)
  have hg_tail_eq (p : O) (hp : p ∈ Y_tail) : b * (ω + 1) + g_tail p = f_tail p :=
    Ordinal.add_sub_cancel_of_le (hv'_val ▸ (htailB' p hp).1.le)
  have hg_tail_pos (p : O) (hp : p ∈ Y_tail) : 0 < g_tail p :=
    pos_iff_ne_zero.2 fun hz => by
      have heq := hg_tail_eq p hp; rw [hz, add_zero] at heq; exact (hv'_val ▸ (htailB' p hp).1).ne heq
  have hg_tail_le (p : O) (hp : p ∈ Y_tail) : g_tail p ≤ t := by
    have hle := (htailB' p hp).2
    rw [hlhb_eq, ← hg_tail_eq p hp] at hle
    exact (add_le_add_iff_left _).1 hle
  have hg_tail_seed : SeedMap R Y_tail g_tail := by
    refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy hr => ?_, fun x hx y hy hxy hr => ?_⟩
    · rw [← add_lt_add_iff_left (b * (ω + 1)), hg_tail_eq x hx, hg_tail_eq y hy]
      exact htailM'.1 x hx y hy hxy
    · have hlt : g_tail x < g_tail y := by
        rw [← add_lt_add_iff_left (b * (ω + 1)), hg_tail_eq x hx, hg_tail_eq y hy]
        exact htailM'.1 x hx y hy hxy
      have h := (smallInterval_recurrence hR b1 hbA bi (ω + 1) (g_tail x) (g_tail y)
        (hg_tail_pos x hx) hlt.le
        (((hg_tail_le y hy).trans_lt tb).le.trans_eq hkb.symm)).1.1
      rw [hkb, hg_tail_eq x hx, hg_tail_eq y hy] at h
      exact h (htailM'.2.1 x hx y hy hxy hr)
    · have hlt : g_tail x < g_tail y := by
        rw [← add_lt_add_iff_left (b * (ω + 1)), hg_tail_eq x hx, hg_tail_eq y hy]
        exact htailM'.1 x hx y hy hxy
      have h := (smallInterval_recurrence hR b1 hbA bi (ω + 1) (g_tail x) (g_tail y)
        (hg_tail_pos x hx) hlt.le
        (((hg_tail_le y hy).trans_lt tb).le.trans_eq hkb.symm)).2.1
      rw [hkb, hg_tail_eq x hx, hg_tail_eq y hy] at h
      exact h (htailM'.2.2 x hx y hy hxy hr)
  exact hY_tail_rank g_tail hg_tail_seed hg_tail_pos t hg_tail_le

#print axioms omega_target
#print axioms Ranks.tail

end
end LogicUnity.CrossRepo.WilkenInterval
