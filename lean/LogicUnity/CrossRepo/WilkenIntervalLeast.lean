import LogicUnity.CrossRepo.WilkenIntervalSeed

/-!
# Least sources of two reflected patterns

This isolates the minimal-source argument of A-R2189. Its input can
be any pair of finite patterns and its ceiling any a below Γ₀ with κ(a) = a.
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

open DotWilkenBridgeBlockFold DotWilkenBridgeCellFold
open DotWilkenBridgeNativeCellFold (in_bar_lower address_grid_dvd positive_residue_rows)
open DotWilkenBridgeNativePairFold (non_initial_row1_same_address_cell)
open DotWilkenBridgeSquareThreshold (lhVal_lt_kappa_mul_base_of_mu_le)
open RnSerialCalibration (rows2_rows1)
open private HasGapSeed seedMap_comp_local hasGapSeed_shift_down_min1
  from LogicUnity.CrossRepo.WilkenBridgePhiTwoOmegaExactWalls

set_option maxHeartbeats 1400000

/-- Normalize the least source of a reflected pair of seeds. -/
theorem least_pair {R : Rows} (hR : presents (· ≤ 2) false R)
    {a u₀ : O} (aΓ : a < Γ₀) (ka : kappaVal R a = a) (hu₀_lt_a : u₀ < a)
    {Y_pre Y_tail : Finset O} (hLeast : IsLeast {w | PairSeed R Y_pre Y_tail w} u₀) :
    ∃ b < a, IsEps b ∧ u₀ ∈ RnCarlsonRecurrence.CompI R b ∧
      ∃ ξ ≤ muVal R b, u₀ = nuVal R b ξ := by
  have aa := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  obtain ⟨v', f_pre, f_tail, hu₀v', h2', hpreB', hpreM', htailB', htailM'⟩ := hLeast.1
  let b : O := kIndex u₀
  have hb_lt_a : b < a := (lt_kappaVal_iff_kIndex_lt hR aa).1 (ka.symm ▸ hu₀_lt_a)
  have hbA : b < A := hb_lt_a.trans aa
  have hu₀_comp : u₀ ∈ RnCarlsonRecurrence.CompI R b :=
    (kIndex_eq_iff_mem_compI hR hbA).1 rfl
  have hR1_kb_u₀ : R 1 (kappaVal R b) u₀ :=
    (laws hR).between (kappaVal_spec hR hbA).2.1.1 hu₀_comp.1 hu₀_comp.2
  have hv'_le_lhb : v' ≤ lhVal b :=
    (kappaVal_spec hR hbA).2.1.2 ((laws hR).trans hR1_kb_u₀ (rows2_rows1 hR h2'))
  have htail_le_lhb (p : O) (hp : p ∈ Y_tail) : f_tail p ≤ lhVal b :=
    (kappaVal_spec hR hbA).2.1.2 ((laws hR).trans hR1_kb_u₀ (htailB' p hp).2)
  have hb_pos : 0 < b := by
    by_contra! hb0
    have hb0' : b = 0 := nonpos_iff_eq_zero.1 hb0
    rw [hb0', lhVal_zero] at hv'_le_lhb
    exact (zero_le.trans_lt hu₀v').not_ge hv'_le_lhb
  have hkb_lt_u₀ : kappaVal R b < u₀ := by
    refine hu₀_comp.1.lt_of_ne fun heq => ?_
    exact RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
      (kappaVal_spec hR hbA).1 (heq ▸ hu₀v') (heq ▸ h2')
  by_cases hEb : IsEps b
  swap
  · have hlhb_lt : lhVal b < kappaVal R b + kappaVal R b := by
      by_contra! hge
      have hRdouble : R 1 (kappaVal R b) (kappaVal R b + kappaVal R b) :=
        (laws hR).between (kappaVal_spec hR hbA).2.1.1 le_self_add hge
      exact hEb ((kappaVal_rowOne_double_iff_epsilon hR hb_pos hbA).1 hRdouble)
    have hu''_lt : u₀ - kappaVal R b < u₀ := by
      have hlt_kb : u₀ - kappaVal R b < kappaVal R b := by
        rw [← add_lt_add_iff_left (kappaVal R b), Ordinal.add_sub_cancel_of_le hkb_lt_u₀.le]
        exact hu₀_comp.2.trans_lt hlhb_lt
      exact hlt_kb.trans hkb_lt_u₀
    exact False.elim <| hu''_lt.not_ge (hLeast.2 (hasGapSeed_shift_down_min1 hR (kappaVal_spec hR hbA).1 hkb_lt_u₀ hLeast.1))
  have hbΓ : b < Γ₀ := hb_lt_a.trans aΓ
  have hkb : kappaVal R b = b :=
    (all_eps_below_gamma0_bridge hR hbΓ hEb).1.trans (all_eps_below_gamma0_bridge hR hbΓ hEb).2.1
  obtain ⟨b1, bi⟩ := admissible_epsilon hEb
  have hlhb_lt_bb : lhVal b < b * b := by
    have hsmall := (all_eps_below_gamma0_bridge hR hbΓ hEb).2.2.2.1
    have hwall := lhVal_lt_kappa_mul_base_of_mu_le hR hbA hEb hsmall.le
    rwa [hkb] at hwall
  obtain ⟨ξ_b, hξ_bμ, hu₀_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hu₀_comp
  let q := slot (nuVal R b ξ_b) (kappaVal R b) u₀
  let r := rem (nuVal R b ξ_b) (kappaVal R b) u₀
  have hr_lt : r < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
  have hu₀_addr : address R b ξ_b q r = u₀ := slot_split (in_bar_lower hu₀_bar)
  have hq_lt_b : q < b := by
    have hqb_le : b * q ≤ lhVal b := by
      have h1 : kappaVal R b * q ≤ address R b ξ_b q r := le_add_self.trans le_self_add
      rw [hkb, hu₀_addr] at h1
      exact h1.trans hu₀_comp.2
    exact (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 (hqb_le.trans_lt hlhb_lt_bb)
  -- `0 < r` → shift down by `grid`
  by_cases hr0 : r = 0
  swap
  · have hrp : 0 < r := pos_iff_ne_zero.2 hr0
    have hv'_comp : v' ∈ RnCarlsonRecurrence.CompI R b := ⟨hu₀_comp.1.trans hu₀v'.le, hv'_le_lhb⟩
    obtain ⟨ζv, hζvμ, hv'_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hv'_comp
    let sv := slot (nuVal R b ζv) (kappaVal R b) v'
    let tv := rem (nuVal R b ζv) (kappaVal R b) v'
    have htv_lt : tv < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
    have hv'_addr : address R b ζv sv tv = v' := slot_split (in_bar_lower hv'_bar)
    have hsame_v := non_initial_row1_same_address_cell hR hbA hEb hξ_bμ hζvμ hq_lt_b hr_lt htv_lt
      (Or.inr hrp) (hu₀_addr.symm ▸ hu₀_bar) (hv'_addr.symm ▸ hv'_bar)
      (hu₀_addr.symm ▸ hv'_addr.symm ▸ rows2_rows1 hR h2')
    let grid := nuVal R b ξ_b + kappaVal R b * q
    have hgrid_u : grid + r = u₀ := hu₀_addr
    have hgrid_v : grid + tv = v' := by
      have := hv'_addr; rw [← hsame_v.1, ← hsame_v.2] at this; exact this
    have hsame_tail (p : O) (hp : p ∈ Y_tail) :
        ∃ tp < kappaVal R b, grid + tp = f_tail p := by
      have hcomp : f_tail p ∈ RnCarlsonRecurrence.CompI R b :=
        ⟨hu₀_comp.1.trans (hu₀v'.trans (htailB' p hp).1).le, htail_le_lhb p hp⟩
      obtain ⟨ζp, hζpμ, hp_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hcomp
      let sp := slot (nuVal R b ζp) (kappaVal R b) (f_tail p)
      let tp := rem (nuVal R b ζp) (kappaVal R b) (f_tail p)
      have htp_lt : tp < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
      have hp_addr : address R b ζp sp tp = f_tail p := slot_split (in_bar_lower hp_bar)
      have hsame := non_initial_row1_same_address_cell hR hbA hEb hξ_bμ hζpμ hq_lt_b hr_lt htp_lt
        (Or.inr hrp) (hu₀_addr.symm ▸ hu₀_bar) (hp_addr.symm ▸ hp_bar)
        (hu₀_addr.symm ▸ hp_addr.symm ▸ (htailB' p hp).2)
      refine ⟨tp, htp_lt, ?_⟩
      rw [← hsame.1, ← hsame.2] at hp_addr; exact hp_addr
    have hsub_grid {x : O} (hx : grid < x) (hx_lt : x < grid + kappaVal R b) :
        grid + (x - grid) = x ∧ 0 < x - grid ∧ x - grid < kappaVal R b := by
      have heq := Ordinal.add_sub_cancel_of_le hx.le
      refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_, (add_lt_add_iff_left grid).1 (heq.trans_lt hx_lt)⟩
      rw [hz, add_zero] at heq; exact hx.ne heq
    have hgrid_lt_u₀ : grid < u₀ := hgrid_u ▸ lt_add_of_pos_right grid hrp
    have hv'_lt_cell : v' < grid + kappaVal R b := hgrid_v ▸ (add_lt_add_iff_left grid).2 htv_lt
    have htail_lt_cell (p : O) (hp : p ∈ Y_tail) : f_tail p < grid + kappaVal R b := by
      obtain ⟨tp, htp, heq⟩ := hsame_tail p hp; exact heq ▸ (add_lt_add_iff_left grid).2 htp
    have hlt_g {x y : O} (hx : grid < x) (hxy : x < y) : x - grid < y - grid := by
      rw [← add_lt_add_iff_left grid, Ordinal.add_sub_cancel_of_le hx.le,
        Ordinal.add_sub_cancel_of_le (hx.trans hxy).le]; exact hxy
    have hR1_g {x y : O} (hx : grid < x) (hy : y < grid + kappaVal R b) (hxy : x < y)
        (hr : R 1 x y) : R 1 (x - grid) (y - grid) := by
      have sx := hsub_grid hx (hxy.trans hy)
      have sy := hsub_grid (hx.trans hxy) hy
      have h := (positive_residue_rows (q := q) hR hbA hEb hξ_bμ sx.2.1 (hlt_g hx hxy).le
        sy.2.2.le).1.1
      change R 1 (grid + (x - grid)) (grid + (y - grid)) → R 1 (x - grid) (y - grid) at h
      rw [sx.1, sy.1] at h; exact h hr
    have hR2_g {x y : O} (hx : grid < x) (hy : y < grid + kappaVal R b) (hxy : x < y)
        (hr : R 2 x y) : R 2 (x - grid) (y - grid) := by
      have sx := hsub_grid hx (hxy.trans hy)
      have sy := hsub_grid (hx.trans hxy) hy
      have h := (positive_residue_rows (q := q) hR hbA hEb hξ_bμ sx.2.1 (hlt_g hx hxy).le
        sy.2.2.le).2.1
      change R 2 (grid + (x - grid)) (grid + (y - grid)) → R 2 (x - grid) (y - grid) at h
      rw [sx.1, sy.1] at h; exact h hr
    have hW_r : HasGapSeed R Y_pre Y_tail r := by
      have hr_eq : u₀ - grid = r := by rw [← hgrid_u, Ordinal.add_sub_cancel]
      rw [← hr_eq]
      refine ⟨v' - grid, fun q' => f_pre q' - grid, fun p => f_tail p - grid,
        hlt_g hgrid_lt_u₀ hu₀v', hR2_g hgrid_lt_u₀ hv'_lt_cell hu₀v' h2', ?_, ?_, ?_, ?_⟩
      · intro q' hq'
        exact ⟨hlt_g hgrid_lt_u₀ (hpreB' q' hq').1,
          hlt_g (hgrid_lt_u₀.trans (hpreB' q' hq').1) (hpreB' q' hq').2⟩
      · exact seedMap_comp_local (g := fun x => x - grid) hpreM'
          (fun x hx _ _ h => hlt_g (hgrid_lt_u₀.trans (hpreB' x hx).1) h)
          (fun x hx y hy h hr => hR1_g (hgrid_lt_u₀.trans (hpreB' x hx).1)
            ((hpreB' y hy).2.trans hv'_lt_cell) h hr)
          (fun x hx y hy h hr => hR2_g (hgrid_lt_u₀.trans (hpreB' x hx).1)
            ((hpreB' y hy).2.trans hv'_lt_cell) h hr)
      · intro p hp
        exact ⟨hlt_g (hgrid_lt_u₀.trans hu₀v') (htailB' p hp).1,
          hR1_g hgrid_lt_u₀ (htail_lt_cell p hp) (hu₀v'.trans (htailB' p hp).1) (htailB' p hp).2⟩
      · exact seedMap_comp_local (g := fun x => x - grid) htailM'
          (fun x hx _ _ h => hlt_g ((hgrid_lt_u₀.trans hu₀v').trans (htailB' x hx).1) h)
          (fun x hx y hy h hr => hR1_g ((hgrid_lt_u₀.trans hu₀v').trans (htailB' x hx).1)
            (htail_lt_cell y hy) h hr)
          (fun x hx y hy h hr => hR2_g ((hgrid_lt_u₀.trans hu₀v').trans (htailB' x hx).1)
            (htail_lt_cell y hy) h hr)
    exact False.elim <| (hr_lt.trans_le hu₀_comp.1).not_ge (hLeast.2 hW_r)
  -- `r = 0` and `0 < q` → impossible
  by_cases hq0 : q = 0
  swap
  · have hqp : 0 < q := pos_iff_ne_zero.2 hq0
    have hv'_comp : v' ∈ RnCarlsonRecurrence.CompI R b := ⟨hu₀_comp.1.trans hu₀v'.le, hv'_le_lhb⟩
    obtain ⟨ζv, hζvμ, hv'_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hv'_comp
    let sv := slot (nuVal R b ζv) (kappaVal R b) v'
    let tv := rem (nuVal R b ζv) (kappaVal R b) v'
    have htv_lt : tv < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
    have hv'_addr : address R b ζv sv tv = v' := slot_split (in_bar_lower hv'_bar)
    have hsame_v := non_initial_row1_same_address_cell hR hbA hEb hξ_bμ hζvμ hq_lt_b hr_lt htv_lt
      (Or.inl hqp) (hu₀_addr.symm ▸ hu₀_bar) (hv'_addr.symm ▸ hv'_bar)
      (hu₀_addr.symm ▸ hv'_addr.symm ▸ rows2_rows1 hR h2')
    have hdvd_u₀ : kappaVal R b ∣ u₀ := by
      rw [← hu₀_addr, address, hr0, add_zero]
      exact address_grid_dvd hR hbA hEb hξ_bμ q
    have hdvd_v' : kappaVal R b ∣ v' := dvd_of_rowTwo_dvd hR b1 hbA bi hdvd_u₀ h2'
    have htv0 : tv = 0 := by
      by_contra hnz
      have hgrid_dvd := address_grid_dvd hR hbA hEb hζvμ sv
      have hkp := zero_lt_one.trans (native_kappa_gt_one hR hbA hEb)
      exact no_dvd_in_cell hkp hgrid_dvd
        (hv'_addr ▸ lt_add_of_pos_right _ (pos_iff_ne_zero.2 hnz))
        (hv'_addr ▸ (add_lt_add_iff_left _).2 htv_lt) hdvd_v'
    exact False.elim <| hu₀v'.ne (by rw [← hu₀_addr, ← hv'_addr, hsame_v.1, hsame_v.2, hr0, htv0])
  -- `r = 0` and `q = 0` → `u₀ = nuVal R b ξ_b`
  have hu₀_eq_nu : u₀ = nuVal R b ξ_b := by
    simpa only [address, hq0, hr0, mul_zero, add_zero] using hu₀_addr.symm
  exact ⟨b,hb_lt_a,hEb,hu₀_comp,ξ_b,hξ_bμ,hu₀_eq_nu⟩

#print axioms least_pair

end
end LogicUnity.CrossRepo.WilkenInterval
