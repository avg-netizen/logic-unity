-- Origin: logic-unity, module LogicUnity.CrossRepo.RelativeMuFirstLevel; 763 of 2593 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.DotRelativeOrderReduction
import LogicUnity.CrossRepo.NativeMuFirstLevel
import LogicUnity.CrossRepo.RelativeWallWitnessWindow

/-! # RelativeMuFirstLevel

20 of the 46 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RelativeMuFirstLevel:
`relNuWidth`, `relNuWidth_endpoint`, `relNuWidth_strict_power_nonterminal`,
`bundle_of_bounded_smallIntervals`.
-/

namespace LogicUnity.CrossRepo.RelativeMuFirstLevel

open Classical Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O Cover Pull Cof Up rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le rel1_refl rel2_le_rel1 proper_rel1_dvd on_grid grid_mono)

open RnCarlson2016Part1Sec2 (AddIndec fOp fOp_zero fOp_zero_le fOp_zero_eq_self_iff_dvd IsRhoClosed IsRhoEmb IsRhoCovering lemma_2_2_3_f0 lemma_2_2_4_union lemma_2_4_2_imp_3 lemma_2_4_3_imp_1 lemma_2_9_1 lemma_2_9_3)

open RnKappaIndex (Min1 IsLh BoundedReach)

open LogicUnity.CrossRepo.DotWilkenHeight (rel2_refl relative_first_between relative_first_trans relative_second_trans strict_rel1_pos strict_rel2_target_dvd rel_strict_mult_cofinal relative_fOp_shift_grid relative_fOp_below_grid no_dvd_in_cell cover_pin_rem rhoPin rhoPin_mem rhoPin_split rhoPin_coords rhoPin_eq_of_dvd splitFin pin slot pin_le pin_dvd relRoot relRoot_reaches relRoot_le relRoot_minimal relativeIndex relativeIndex_monotone relativeIndex_strict)

open LogicUnity.CrossRepo.RelativeMinShift (rel1_zero_eq rel2_eq_of_min1 no_rel1_across_min1 no_rel2_across_min1)

open LogicUnity.CrossRepo.RelativeKappaWallRecurrence

open LogicUnity.CrossRepo.RelativeRowTwoLaws

open LogicUnity.CrossRepo.RelativeRowTwoSkeleton

open LogicUnity.CrossRepo.RelativeRowTwoReach

open LogicUnity.CrossRepo.RelativeOrderReductionChart

open LogicUnity.CrossRepo.RelativeOrderReductionExpand

open LogicUnity.CrossRepo.DotRelativeLocalCompletion

open LogicUnity.CrossRepo.DotRelativeProjectCover

open LogicUnity.CrossRepo.DotRelativeFirstProject

open LogicUnity.CrossRepo.DotRelativeOrderReduction

open LogicUnity.CrossRepo.RelativeWallWitness

open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)

open LogicUnity.CrossRepo.NativeMuFirstLevel (BelowNextRelative FirstRelativePair eps_principal eps_limit nextEps_pos mul_absorb le_opow_exp_iff opow_exp_lt_iff)

/-- Right-continuity of `rel1 ρ`: if `rel1 ρ x y` for every `y ∈ S` (`S` nonempty, bounded above),
then `rel1 ρ x (sSup S)`. -/
theorem rel1_sSup {ρ x : O} {S : Set O} (hS : S.Nonempty) (hb : BddAbove S)
    (h : ∀ y ∈ S, rel1 ρ x y) : rel1 ρ x (sSup S) := by
  have ⟨y₀, hy₀⟩ := hS
  refine rel1_spec.2 ⟨(rel1_le (h y₀ hy₀)).trans (le_csSup hb hy₀), ?_⟩
  intro X Y hx hy cl
  by_cases hY : Y.Nonempty
  · have hlt : Y.sup id < sSup S := by
      have hp : 0 < sSup S := by
        obtain ⟨y, hy'⟩ := hY
        exact bot_le.trans_lt (hy y hy').2
      exact (Finset.sup_lt_iff hp).2 fun y hy' => (hy y hy').2
    obtain ⟨y, hyS, hsup⟩ := exists_lt_of_lt_csSup hS hlt
    exact (rel1_spec.1 (h y hyS)).2 X Y hx
      (fun z hz => ⟨(hy z hz).1, (Finset.le_sup (f := id) hz).trans_lt hsup⟩) cl
  · rw [Finset.not_nonempty_iff_eq_empty.1 hY] at cl ⊢
    refine ⟨id, ⟨⟨by simpa using cl, ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ => Iff.rfl⟩,
      fun _ _ _ _ => ⟨id, id⟩⟩, fun _ _ => rfl⟩, by simp, by simp, by simp⟩

/-- `ρ * ω^α = α` for every epsilon number `α > ρ` above an additively indecomposable `ρ > 0`. -/
theorem mul_opow_eq_self_of_lt_eps {ρ α : O} (hρ : AddIndec ρ) (ρα : ρ < α)
    (ep : (ω : O) ^ α = α) : ρ * (ω : O) ^ α = α := by
  obtain ⟨g, hg⟩ := ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 hρ.2).resolve_left hρ.ne_zero
  have hg' : (ω : O) ^ g = ρ := hg
  have hgα : g < α := (Ordinal.right_le_opow g Ordinal.one_lt_omega0).trans_lt (hg'.trans_lt ρα)
  have hadd : g + α = α := by
    have ind : IsPrincipal (· + ·) α := (eps_principal ep).1
    refine le_antisymm (le_of_forall_lt fun z hz => ?_) le_add_self
    rcases lt_or_ge z g with zg | gz
    · exact zg.trans hgα
    · rw [← Ordinal.add_sub_cancel_of_le gz]
      exact ind hgα ((add_lt_add_iff_left g).1 ((Ordinal.add_sub_cancel_of_le gz).trans_lt hz))
  rw [← hg', ← Ordinal.opow_add, hadd, ep]

/-! ### 2. Full-block `BlockStart`, `chart_order_reduction_bar`, and `rel_common_offset_rows` -/

/-- Every `y ∈ relBlockJBar ρ κ L ξ` satisfies `BlockStart ρ κ L (relNuVal ρ κ L ξ) y`,
because `y < relLh2 ρ (relNuVal ρ κ L ξ) + κ` forces every multiple of `κ` below `y` into `J_ξ`. -/
theorem bar_block_start {ρ κ L ξ y : O} (p : 0 < ρ) (B : RelBlockLaws ρ κ L)
    (ξμ : ξ ≤ relMuVal ρ κ L) (hy : y ∈ relBlockJBar ρ κ L ξ) :
    BlockStart ρ κ L (relNuVal ρ κ L ξ) y := by
  have hν := nuVal_mem_nuSet p B ξμ
  have hR := B.reach hν.1.1 hν.1.2 hν.2.1 hν.2.2
  have hylt : y < relLh2 ρ (relNuVal ρ κ L ξ) + κ := by
    unfold relBlockJBar at hy
    split_ifs at hy with hξ
    · rw [relNuVal_succ_eq_lh2_add_kappa p B hξ] at hy; exact hy.2
    · exact hy.2.trans_lt (by
        have eq : ξ = relMuVal ρ κ L := le_antisymm ξμ (not_lt.1 hξ)
        rw [eq]; exact L_lt_lh2_muVal_add_kappa p B)
  have hνy : relNuVal ρ κ L ξ ≤ y := by
    unfold relBlockJBar at hy; split_ifs at hy <;> exact hy.1
  have hyL : y ≤ L := by
    unfold relBlockJBar at hy
    split_ifs at hy with hξ
    · exact hy.2.le.trans (nuVal_mem_nuSet p B (Order.add_one_le_of_lt hξ)).1.2
    · exact hy.2
  refine ⟨hν.2.1, hνy, hyL, fun z lo hi => relative_first_between lo hi hR.1, hν.2.2, ?_⟩
  intro δ hνδ hδy hκδ
  have hδlt : δ < relLh2 ρ (relNuVal ρ κ L ξ) + κ := hδy.trans_lt hylt
  obtain ⟨q, hq⟩ := (nuVal_le_lh2_le_L p B ξμ).2.2
  have hδle : δ ≤ relLh2 ρ (relNuVal ρ κ L ξ) := by
    rw [hq] at hδlt ⊢
    exact le_mul_of_dvd_lt_add hκδ hδlt
  exact (rel2_nuVal_iff_mem_blockJ_dvd p B ξμ).2 ⟨⟨hνδ, hδle⟩, hκδ⟩

/-- **Order reduction on the entire block `relBlockJBar ρ κ L ξ`** for every `ξ ≤ μ`. -/
theorem chart_order_reduction_bar {ρ α L ξ a b : O} (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L) (ξμ : ξ ≤ relMuVal ρ (relKappa ρ α) L)
    (a0 : 0 < a) (hb : rchart ρ α (relNuVal ρ (relKappa ρ α) L ξ) b ∈
      relBlockJBar ρ (relKappa ρ α) L ξ) :
    (rel1 α a b ↔ rel1 ρ (rchart ρ α (relNuVal ρ (relKappa ρ α) L ξ) a)
      (rchart ρ α (relNuVal ρ (relKappa ρ α) L ξ) b)) ∧
    (rel2 α a b ↔ rel2 ρ (rchart ρ α (relNuVal ρ (relKappa ρ α) L ξ) a)
      (rchart ρ α (relNuVal ρ (relKappa ρ α) L ξ) b)) :=
  chart_order_reduction C W (bar_block_start C.p B ξμ hb) a0 le_rfl

/-- Helper: `relBlockJBar` is downward closed above `ν_ξ`. -/
theorem bar_down {ρ κ L ξ x y : O} (hy : y ∈ relBlockJBar ρ κ L ξ)
    (hx : relNuVal ρ κ L ξ ≤ x) (hxy : x ≤ y) : x ∈ relBlockJBar ρ κ L ξ := by
  unfold relBlockJBar at hy ⊢
  split_ifs at hy ⊢
  · exact ⟨hx, hxy.trans_lt hy.2⟩
  · exact ⟨hx, hxy.trans hy.2⟩

/-- Helper: `κ ∣ ν + x ↔ κ ∣ x` when `κ ∣ ν`. -/
theorem dvd_add_iff_right {κ ν x : O} (hκ : 0 < κ) (hν : κ ∣ ν) : κ ∣ ν + x ↔ κ ∣ x := by
  obtain ⟨q, rfl⟩ := hν
  constructor
  · rintro ⟨q', hq'⟩
    have hqq : q ≤ q' := by
      by_contra h
      exact (mul_lt_mul_of_pos_left (lt_of_not_ge h) hκ).not_ge (hq' ▸ le_self_add)
    refine ⟨q' - q, ?_⟩
    have : κ * q + κ * (q' - q) = κ * q + x := by
      rw [← mul_add, Ordinal.add_sub_cancel_of_le hqq, hq']
    exact ((add_right_inj (κ * q)).1 this).symm
  · rintro ⟨q', rfl⟩
    exact ⟨q + q', (mul_add κ q q').symm⟩

/-- **Common-offset invariance across blocks**: for any `ξ, ζ ≤ μ` and `x < y` with
`ν_ξ + y ∈ J̄_ξ` and `ν_ζ + y ∈ J̄_ζ`, both rows agree at `(ν_ξ + x, ν_ξ + y)` and
`(ν_ζ + x, ν_ζ + y)`. -/
theorem rel_common_offset_rows {ρ α L ξ ζ x y : O} (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L)
    (ξμ : ξ ≤ relMuVal ρ (relKappa ρ α) L) (ζμ : ζ ≤ relMuVal ρ (relKappa ρ α) L)
    (xy : x < y)
    (hyξ : relNuVal ρ (relKappa ρ α) L ξ + y ∈ relBlockJBar ρ (relKappa ρ α) L ξ)
    (hyζ : relNuVal ρ (relKappa ρ α) L ζ + y ∈ relBlockJBar ρ (relKappa ρ α) L ζ) :
    (rel1 ρ (relNuVal ρ (relKappa ρ α) L ξ + x) (relNuVal ρ (relKappa ρ α) L ξ + y) ↔
      rel1 ρ (relNuVal ρ (relKappa ρ α) L ζ + x) (relNuVal ρ (relKappa ρ α) L ζ + y)) ∧
    (rel2 ρ (relNuVal ρ (relKappa ρ α) L ξ + x) (relNuVal ρ (relKappa ρ α) L ξ + y) ↔
      rel2 ρ (relNuVal ρ (relKappa ρ α) L ζ + x) (relNuVal ρ (relKappa ρ α) L ζ + y)) := by
  let κ := relKappa ρ α
  have p := C.p
  have kp : 0 < κ := kappa_pos C.hk C.ap
  let v := relNuVal ρ κ L ξ
  let w := relNuVal ρ κ L ζ
  have Sξ := bar_block_start p B ξμ hyξ
  have Sζ := bar_block_start p B ζμ hyζ
  rcases eq_zero_or_pos x with rfl | xp
  · rw [add_zero, add_zero]
    constructor
    · exact iff_of_true (Sξ.reach _ Sξ.le Sξ.top) (Sζ.reach _ Sζ.le Sζ.top)
    · constructor
      · intro r
        have d : κ ∣ y := (dvd_add_iff_right kp Sξ.dvd).1 (B.dvd2 Sξ.dvd r)
        exact Sζ.second _ Sζ.le le_rfl ((dvd_add_iff_right kp Sζ.dvd).2 d)
      · intro r
        have d : κ ∣ y := (dvd_add_iff_right kp Sζ.dvd).1 (B.dvd2 Sζ.dvd r)
        exact Sξ.second _ Sξ.le le_rfl ((dvd_add_iff_right kp Sξ.dvd).2 d)
  · let qx := x / κ
    let rx := x % κ
    let qy := y / κ
    let ry := y % κ
    have rxk : rx < κ := Ordinal.mod_lt x kp.ne'
    have ryk : ry < κ := Ordinal.mod_lt y kp.ne'
    have ex : κ * qx + rx = x := Ordinal.div_add_mod x κ
    have ey : κ * qy + ry = y := Ordinal.div_add_mod y κ
    have qle : qx ≤ qy := by
      by_contra h
      have := (lex_lt (v := 0) kp ryk rxk).2 (Or.inl (lt_of_not_ge h))
      rw [zero_add, zero_add, ex, ey] at this
      exact xy.not_gt this
    rcases eq_zero_or_pos rx with rx0 | rxp
    · -- `x = κ * qx` with `0 < qx`
      have qxp : 0 < qx := pos_iff_ne_zero.2 fun h => by
        rw [h, mul_zero, rx0, add_zero] at ex; exact xp.ne' ex.symm
      have eqx : x = κ * qx := by rw [← ex, rx0, add_zero]
      have axp : 0 < α * qx := mul_pos C.ap qxp
      have chx (u : O) : rchart ρ α u (α * qx) = u + κ * qx := by
        simpa [relKappa_zero] using rchart_mul_add (ρ := ρ) (ν := u) qx C.ap
      have chy (u : O) : rchart ρ α u (α * qy + ridx ρ ry) = u + κ * qy + relKappa ρ (ridx ρ ry) :=
        rchart_mul_add (ρ := ρ) (ν := u) qy (ridx_lt p C.hk ryk)
      have chy_le (u : O) : rchart ρ α u (α * qy + ridx ρ ry) ≤ u + y := by
        rw [chy, ← ey, ← add_assoc]
        exact (add_le_add_iff_left _).2 (relKappa_ridx_le p ry)
      have chy_bar_ξ : rchart ρ α v (α * qy + ridx ρ ry) ∈ relBlockJBar ρ κ L ξ :=
        bar_down hyξ (rchart_base_le _) (chy_le v)
      have chy_bar_ζ : rchart ρ α w (α * qy + ridx ρ ry) ∈ relBlockJBar ρ κ L ζ :=
        bar_down hyζ (rchart_base_le _) (chy_le w)
      have cell_iff (u : O) (du : κ ∣ u) :
          rel1 ρ (u + κ * qx) (u + y) ↔ rel1 ρ (u + κ * qx) (rchart ρ α u (α * qy + ridx ρ ry)) := by
        constructor
        · intro r
          have le1 : u + κ * qx ≤ rchart ρ α u (α * qy + ridx ρ ry) := by
            rw [chy]
            exact ((add_le_add_iff_left u).2 (mul_le_mul_right qle κ)).trans le_self_add
          exact relative_first_between le1 (chy_le u) r
        · intro r
          rw [chy] at r
          rw [← ey, ← add_assoc]
          exact relative_first_trans p r (cell_root C (mul_dvd_of du) ryk)
      constructor
      · rw [eqx, cell_iff v Sξ.dvd, cell_iff w Sζ.dvd, ← chx v, ← chx w]
        exact (chart_order_reduction_bar C W B ξμ axp chy_bar_ξ).1.symm.trans
          (chart_order_reduction_bar C W B ζμ axp chy_bar_ζ).1
      · rcases eq_zero_or_pos ry with ry0 | ryp
        · have eqy : y = κ * qy := by rw [← ey, ry0, add_zero]
          have ry0' : ridx ρ ry = 0 := by rw [ry0]; exact ridx_zero p
          rw [eqx, eqy]
          have bξ : rchart ρ α v (α * qy) ∈ relBlockJBar ρ κ L ξ := by
            simpa [ry0'] using chy_bar_ξ
          have bζ : rchart ρ α w (α * qy) ∈ relBlockJBar ρ κ L ζ := by
            simpa [ry0'] using chy_bar_ζ
          rw [← chx v, ← chx w, ← show rchart ρ α v (α * qy) = v + κ * qy from by
            simpa [relKappa_zero] using rchart_mul_add (ρ := ρ) (ν := v) qy C.ap,
            ← show rchart ρ α w (α * qy) = w + κ * qy from by
            simpa [relKappa_zero] using rchart_mul_add (ρ := ρ) (ν := w) qy C.ap]
          exact (chart_order_reduction_bar C W B ξμ axp bξ).2.symm.trans
            (chart_order_reduction_bar C W B ζμ axp bζ).2
        · -- `ry > 0` so neither `rel2` holds (by `C.T.noAcross`)
          have no2 (u : O) (du : κ ∣ u) : ¬ rel2 ρ (u + x) (u + y) := by
            intro r
            have := C.T.noAcross (u + κ * qy) (mul_dvd_of du) (u + x)
              (by rw [eqx]; exact (add_le_add_iff_left u).2 (mul_le_mul_right qle κ)) (u + y)
              (by rw [← ey, ← add_assoc]; exact lt_add_of_pos_right _ ryp)
              (by rw [← ey, ← add_assoc]; exact (add_lt_add_iff_left _).2 ryk) r
            exact this
          exact iff_of_false (no2 v Sξ.dvd) (no2 w Sζ.dvd)
    · -- `rx > 0`
      rcases qle.lt_or_eq with qlt | qeq
      · -- Different cells with `rx > 0`: neither `rel1` nor `rel2` holds (`C.dvd1`)
        have no1 (u : O) (du : κ ∣ u) : ¬ rel1 ρ (u + x) (u + y) := by
          intro r
          have lo : u + x ≤ u + κ * (qx + 1) := by
            rw [← ex, ← add_assoc, mul_add_one, ← add_assoc]
            exact (add_le_add_iff_left _).2 rxk.le
          have hi : u + κ * (qx + 1) ≤ u + y := by
            rw [← ey, ← add_assoc]
            exact ((add_le_add_iff_left u).2
              (mul_le_mul_right (Order.add_one_le_of_lt qlt) κ)).trans le_self_add
          have d := C.dvd1 (mul_dvd_of du) (relative_first_between lo hi r)
          exact no_dvd_in_cell kp (mul_dvd_of du)
            (by rw [← ex, ← add_assoc]; exact lt_add_of_pos_right _ rxp)
            (by rw [← ex, ← add_assoc]; exact (add_lt_add_iff_left _).2 rxk) d
        exact ⟨iff_of_false (no1 v Sξ.dvd) (no1 w Sζ.dvd),
          iff_of_false (fun r => no1 v Sξ.dvd (rel2_le_rel1 r))
            (fun r => no1 w Sζ.dvd (rel2_le_rel1 r))⟩
      · -- Same cell (`qx = qy`) with `0 < rx < ry < κ`: `C.T.shift`
        have rlt : rx < ry := by
          rw [← ex, ← ey, qeq] at xy
          exact (add_lt_add_iff_left _).1 xy
        have sξ := C.T.shift (v + κ * qx) (mul_dvd_of Sξ.dvd) rx ry rxp rlt.le ryk.le
        have sζ := C.T.shift (w + κ * qx) (mul_dvd_of Sζ.dvd) rx ry rxp rlt.le ryk.le
        have hxξ : v + x = v + κ * qx + rx := by rw [← ex, add_assoc]
        have hyξ' : v + y = v + κ * qx + ry := by rw [← ey, ← qeq, add_assoc]
        have hxζ : w + x = w + κ * qx + rx := by rw [← ex, add_assoc]
        have hyζ' : w + y = w + κ * qx + ry := by rw [← ey, ← qeq, add_assoc]
        rw [hxξ, hyξ', hxζ, hyζ']
        exact ⟨sξ.1.trans sζ.1.symm, sξ.2.trans sζ.2.symm⟩

/-- Width of the `ξ`-th block of `[κ, L]`: `ν_{ξ+1} - ν_ξ` for `ξ < μ`, and `(L + 1) - ν_μ`
at the terminal block `ξ = μ`. -/
noncomputable def relNuWidth (ρ κ L ξ : O) : O :=
  if ξ < relMuVal ρ κ L then
    relNuVal ρ κ L (ξ + 1) - relNuVal ρ κ L ξ
  else
    (L + 1) - relNuVal ρ κ L (relMuVal ρ κ L)

theorem relNuWidth_endpoint {ρ κ L ξ : O} (p : 0 < ρ) (B : RelBlockLaws ρ κ L)
    (hξ : ξ < relMuVal ρ κ L) :
    relNuVal ρ κ L ξ + relNuWidth ρ κ L ξ = relNuVal ρ κ L (ξ + 1) := by
  unfold relNuWidth
  rw [if_pos hξ]
  exact Ordinal.add_sub_cancel_of_le
    ((nuVal_le_nuVal_iff p B hξ.le (Order.add_one_le_of_lt hξ)).2 (le_self_add))

theorem relNuWidth_grid {ρ κ L ξ : O} (p : 0 < ρ) (B : RelBlockLaws ρ κ L)
    (hξ : ξ < relMuVal ρ κ L) :
    ∃ j : O, relNuWidth ρ κ L ξ = κ * (j + 1) := by
  have hν := nuVal_mem_nuSet p B hξ.le
  obtain ⟨hνM, _, hMdvd⟩ := nuVal_le_lh2_le_L p B hξ.le
  obtain ⟨q, hq⟩ := on_grid B.pos hν.2.1 hMdvd hνM
  refine ⟨q, ?_⟩
  have e : relNuVal ρ κ L ξ + relNuWidth ρ κ L ξ = relNuVal ρ κ L ξ + κ * (q + 1) := by
    rw [relNuWidth_endpoint p B hξ, relNuVal_succ_eq_lh2_add_kappa p B hξ, hq, mul_add_one,
      add_assoc]
  exact add_left_cancel e

theorem relNuWidth_limit {ρ κ L ξ : O} (p : 0 < ρ) (B : RelBlockLaws ρ κ L)
    (hκlim : Order.IsSuccLimit κ) (hξ : ξ < relMuVal ρ κ L) :
    Order.IsSuccLimit (relNuWidth ρ κ L ξ) := by
  obtain ⟨j, hj⟩ := relNuWidth_grid p B hξ
  rw [hj]
  exact Ordinal.isSuccLimit_mul_left hκlim (by positivity : (0 : O) < j + 1)

theorem relNuWidth_one {ρ κ L : O} (p : 0 < ρ) (B : RelBlockLaws ρ κ L)
    (h1 : (1 : O) < relMuVal ρ κ L) :
    relNuWidth ρ κ L 1 = κ := by
  have e : relNuVal ρ κ L 1 + relNuWidth ρ κ L 1 = relNuVal ρ κ L 1 + κ := by
    rw [relNuWidth_endpoint p B h1, relNuVal_succ_eq_lh2_add_kappa p B h1]
    have h0 : (0 : O) < relMuVal ρ κ L := zero_lt_one.trans h1
    have h1eq : (1 : O) = 0 + 1 := (zero_add 1).symm
    rw [h1eq, relLh2_nuVal_succ_eq_self p B h0]
  exact add_left_cancel e

/-- Width invariance under left-shifting a power of `ω`. -/
theorem relNuWidth_shift_power {ρ κ L σ γ : O} (p : 0 < ρ) (B : RelBlockLaws ρ κ L)
    (h : σ + (ω : O) ^ γ < relMuVal ρ κ L) :
    relNuWidth ρ κ L (σ + (ω : O) ^ γ) = relNuWidth ρ κ L ((ω : O) ^ γ) := by
  rcases eq_zero_or_pos γ with rfl | γp
  · rw [Ordinal.opow_zero] at h ⊢
    have h1 : (1 : O) < relMuVal ρ κ L :=
      (le_add_self : (1 : O) ≤ σ + 1).trans_lt h
    rw [relNuWidth_one p B h1]
    have hσ : σ < relMuVal ρ κ L := (lt_add_one σ).trans h
    have e : relNuVal ρ κ L (σ + 1) + relNuWidth ρ κ L (σ + 1) = relNuVal ρ κ L (σ + 1) + κ := by
      rw [relNuWidth_endpoint p B h, relNuVal_succ_eq_lh2_add_kappa p B h,
        relLh2_nuVal_succ_eq_self p B hσ]
    exact add_left_cancel e
  · have h1q : (1 : O) + (ω : O) ^ γ = (ω : O) ^ γ :=
      (Ordinal.isPrincipal_add_omega0_opow γ).add_eq_right
        ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 γp |>.trans_eq' (Ordinal.opow_zero _))
    have eq1 : σ + (ω : O) ^ γ = (σ + 1) + (ω : O) ^ γ := by rw [add_assoc, h1q]
    have hσ : σ < relMuVal ρ κ L :=
      (lt_add_of_pos_right σ (Ordinal.opow_pos γ Ordinal.omega0_pos)).trans h
    have hq : (ω : O) ^ γ < relMuVal ρ κ L := le_add_self.trans_lt h
    have e1 := relNuVal_add_succ p B hσ hq.le
    have e2 := relLh2_nuVal_add_succ p B hσ hq.le
    have e : relNuVal ρ κ L ((σ + 1) + (ω : O) ^ γ) + relNuWidth ρ κ L ((σ + 1) + (ω : O) ^ γ) =
        relNuVal ρ κ L ((σ + 1) + (ω : O) ^ γ) + relNuWidth ρ κ L ((ω : O) ^ γ) := by
      rw [relNuWidth_endpoint p B (eq1 ▸ h), relNuVal_succ_eq_lh2_add_kappa p B (eq1 ▸ h),
        e2, e1, add_assoc, ← relNuVal_succ_eq_lh2_add_kappa p B hq,
        ← relNuWidth_endpoint p B hq, add_assoc]
    rw [eq1]
    exact add_left_cancel e

/-- `ν_ξ` is cofinal below `ν_q` when `q` is a limit ordinal. -/
theorem relNu_earlier_above {ρ κ L q x : O} (p : 0 < ρ) (B : RelBlockLaws ρ κ L)
    (hq : q ≤ relMuVal ρ κ L) (lim : Order.IsSuccLimit q) (hx : x < relNuVal ρ κ L q) :
    ∃ σ < q, x < relNuVal ρ κ L σ := by
  by_contra no
  push Not at no
  have le : relNuVal ρ κ L q ≤ x := by
    rw [relNuVal_isLimit_eq_iSup p B lim hq]
    exact Ordinal.iSup_le fun σ => no σ.1 σ.2
  exact hx.not_ge le

/-- Shifted `rel1` to a limit cap `d`, by right-continuity `rel1_sSup` and `rel_common_offset_rows`. -/
private theorem rel_shifted_rowone_to_cap {ρ α L ξ ζ t d : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (B : RelBlockLaws ρ (relKappa ρ α) L)
    (ξμ : ξ ≤ relMuVal ρ (relKappa ρ α) L) (ζμ : ζ ≤ relMuVal ρ (relKappa ρ α) L)
    (td : t < d) (lim : Order.IsSuccLimit d)
    (hB : ∀ x < d, relNuVal ρ (relKappa ρ α) L ξ + x ∈ relBlockJBar ρ (relKappa ρ α) L ξ ∧
      relNuVal ρ (relKappa ρ α) L ζ + x ∈ relBlockJBar ρ (relKappa ρ α) L ζ)
    (r : rel1 ρ (relNuVal ρ (relKappa ρ α) L ξ + t) (relNuVal ρ (relKappa ρ α) L ξ + d)) :
    rel1 ρ (relNuVal ρ (relKappa ρ α) L ζ + t) (relNuVal ρ (relKappa ρ α) L ζ + d) := by
  let v := relNuVal ρ (relKappa ρ α) L ξ
  let w := relNuVal ρ (relKappa ρ α) L ζ
  let S : Set O := {y | ∃ x, t ≤ x ∧ x < d ∧ y = w + x}
  have hSne : S.Nonempty := ⟨w + t, t, le_rfl, td, rfl⟩
  have hup : ∀ y ∈ S, y ≤ w + d := by rintro _ ⟨x, _, xd, rfl⟩; exact (add_le_add_iff_left w).2 xd.le
  have hbd : BddAbove S := ⟨w + d, hup⟩
  have hsup : sSup S = w + d := by
    apply le_antisymm (csSup_le hSne hup)
    apply le_of_forall_lt
    intro z zd
    rcases lt_or_ge z w with zw | zw
    · exact (zw.trans_le le_self_add).trans_le (le_csSup hbd ⟨t, le_rfl, td, rfl⟩)
    · have l : z - w < d := (add_lt_add_iff_left w).1 ((Ordinal.add_sub_cancel_of_le zw).trans_lt zd)
      let x := max t (z - w + 1)
      have xd : x < d := max_lt td (lim.add_one_lt l)
      have zx : z < w + x := (Ordinal.add_sub_cancel_of_le zw).symm.trans_lt
        ((add_lt_add_iff_left w).2 ((lt_add_one _).trans_le (le_max_right _ _)))
      exact zx.trans_le (le_csSup hbd ⟨x, le_max_left _ _, xd, rfl⟩)
  rw [← hsup]
  refine rel1_sSup hSne hbd ?_
  rintro _ ⟨x, tx, xd, rfl⟩
  rcases tx.lt_or_eq with lt | rfl
  · exact (rel_common_offset_rows C W B ξμ ζμ lt (hB x xd).1 (hB x xd).2).1.1
      (relative_first_between ((add_le_add_iff_left v).2 tx) ((add_le_add_iff_left v).2 xd.le) r)
  · exact rel1_refl ρ _

/-- Helper: if `x < ν_q` and `y ∈ relBlockJBar ρ κ L q`, then `¬ rel2 ρ x y`. -/
theorem rel_no_external_second_bar {ρ κ L q x y : O} (p : 0 < ρ) (B : RelBlockLaws ρ κ L)
    (qμ : q ≤ relMuVal ρ κ L) (xq : x < relNuVal ρ κ L q) (hy : y ∈ relBlockJBar ρ κ L q) :
    ¬ rel2 ρ x y := by
  have hν := nuVal_mem_nuSet p B qμ
  have hR := B.reach hν.1.1 hν.1.2 hν.2.1 hν.2.2
  have ylo : relNuVal ρ κ L q ≤ y := by unfold relBlockJBar at hy; split_ifs at hy <;> exact hy.1
  have yhi : y ≤ L := by
    unfold relBlockJBar at hy
    split_ifs at hy with hq
    · exact hy.2.le.trans (nuVal_mem_nuSet p B (Order.add_one_le_of_lt hq)).1.2
    · exact hy.2
  exact no_rel2_into_reach_of_min2 p hν.2.2 xq (relative_first_between ylo yhi hR.1)

/-- **`Up` for a nonterminal block `(ν_q, ν_{q+1})` (`0 < q < μ`).** -/
theorem rel_nu_up {ρ κ L q : O} (p : 0 < ρ) (B : RelBlockLaws ρ κ L) (T : RelSmallIntervals ρ κ)
    (q0 : 0 < q) (qμ : q < relMuVal ρ κ L) :
    Up ρ (rel1 ρ) (rel2 ρ) (relNuVal ρ κ L q) (relNuVal ρ κ L (q + 1)) := by
  let v := relNuVal ρ κ L q
  let V := relNuVal ρ κ L (q + 1)
  have hν := nuVal_mem_nuSet p B qμ.le
  have hV := nuVal_mem_nuSet p B (Order.add_one_le_of_lt qμ)
  have κv : κ < v := by
    rw [← relNuVal_zero p B]
    exact (nuVal_lt_nuVal_iff p B bot_le qμ.le).2 q0
  have vV : v < V := (nuVal_lt_nuVal_iff p B qμ.le (Order.add_one_le_of_lt qμ)).2 (lt_add_one q)
  have hκv : rel1 ρ κ v := relative_first_between hν.1.1 hν.1.2 B.lh.1
  have hvL : IsLh (rel1 ρ) v L := B.reach hν.1.1 hν.1.2 hν.2.1 hν.2.2
  have kL : κ < L := κv.trans_le hν.1.2
  intro X Y Xv Yv Xcl Ycl XltY hCof u uV
  rcases lt_or_ge u v with uv | vu
  · obtain ⟨h, hC, hb⟩ := hCof u uv
    exact ⟨h, hC, fun y hy => ⟨(hb y hy).1, (hb y hy).2.trans vV⟩⟩
  · -- For each `x ∈ X`, either `rel1 ρ x v`, or there is a bound `b_x < v` above `{z < v | rel1 ρ x z}`.
    have ex_bnd : ∀ x ∈ X, ∃ b < v, rel1 ρ x v ∨ ∀ z, b < z → z < v → ¬ rel1 ρ x z := by
      intro x hx
      by_cases r : rel1 ρ x v
      · exact ⟨x, Xv x hx, Or.inl r⟩
      · let Sx : Set O := {z | z < v ∧ rel1 ρ x z}
        have hSne : Sx.Nonempty := ⟨x, Xv x hx, rel1_refl ρ x⟩
        have hSbd : BddAbove Sx := ⟨v, fun _ hz => hz.1.le⟩
        have hlt : sSup Sx < v := lt_of_le_of_ne (csSup_le hSne fun _ hz => hz.1.le) fun eq =>
          r (eq ▸ rel1_sSup hSne hSbd fun _ hz => hz.2)
        exact ⟨sSup Sx, hlt, Or.inr fun z bz zv rxz => bz.not_ge (le_csSup hSbd ⟨zv, rxz⟩)⟩
    choose b hb_lt hb_spec using ex_bnd
    -- No `rel2 ρ x y` can hold between `X` and `Y` when `Cof` holds below `v`.
    have no2XY : ∀ x ∈ X, ∀ y ∈ Y, ¬ rel2 ρ x y := by
      intro x hx y hy r2
      have rxv : rel1 ρ x v := by
        obtain ⟨h, hC, hb⟩ := hCof (b x hx) (hb_lt x hx)
        have r1' := (hC.1.2.2 x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy)).1
          (rel2_le_rel1 r2)
        rw [hC.2 x hx] at r1'
        exact (hb_spec x hx).resolve_right fun no => no (h y) (hb y hy).1 (hb y hy).2 r1'
      have kdx : κ ∣ x := B.dvd1 hν.2.1 rxv
      have xpos : 0 < x := strict_rel1_pos p (XltY x hx y hy) (rel2_le_rel1 r2)
      have κx : κ ≤ x := by
        obtain ⟨q', rfl⟩ := kdx
        have hq' : 0 < q' := by
          by_contra h0
          rw [nonpos_iff_eq_zero.1 (not_lt.1 h0), mul_zero] at xpos
          exact lt_irrefl 0 xpos
        exact Ordinal.le_mul_left κ hq'
      obtain ⟨ζ, ζμ, hxJ⟩ := (mem_comp_iff_exists_blockJBar p B).1 ⟨κx, (Xv x hx).le.trans hν.1.2⟩
      have ζq : ζ < q := (nuVal_lt_nuVal_iff p B ζμ qμ.le).1 <| by
        have : relNuVal ρ κ L ζ ≤ x := by unfold relBlockJBar at hxJ; split_ifs at hxJ <;> exact hxJ.1
        exact this.trans_lt (Xv x hx)
      have Mlt : relLh2 ρ (relNuVal ρ κ L ζ) < v :=
        (lh2_lt_nuVal_succ p B (ζq.trans qμ)).trans_le
          ((nuVal_le_nuVal_iff p B (Order.add_one_le_of_lt ζq |>.trans qμ.le) qμ.le).2
            (Order.add_one_le_of_lt ζq))
      have hxM : x ≤ relLh2 ρ (relNuVal ρ κ L ζ) := by
        by_contra hxgt
        have hxgt' := lt_of_not_ge hxgt
        have hxlt : x < relLh2 ρ (relNuVal ρ κ L ζ) + κ := by
          unfold relBlockJBar at hxJ; rw [if_pos (ζq.trans qμ)] at hxJ
          rw [relNuVal_succ_eq_lh2_add_kappa p B (ζq.trans qμ)] at hxJ
          exact hxJ.2
        exact no_dvd_in_cell B.pos (nuVal_le_lh2_le_L p B ζμ).2.2 hxgt' hxlt kdx
      obtain ⟨h, hC, hb⟩ := hCof (relLh2 ρ (relNuVal ρ κ L ζ)) Mlt
      have r2' := (hC.1.2.2 x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy)).2 r2
      rw [hC.2 x hx] at r2'
      exact noRel2Across_lh2 p B ζμ x hxM (h y) (hb y hy).1 r2'
    -- Wait: let's make `no2XY` even cleaner by pushing `h y` above `ν_{ζ+1}` directly!
    -- Build `u₀ < v` above `κ`, `X`, and all `b x`.
    let U₀ : Finset O := insert κ (X ∪ X.attach.image fun x => b x.1 x.2)
    have hU₀ : U₀.sup id < v := by
      refine (Finset.sup_lt_iff (B.pos.trans κv)).2 fun z hz => ?_
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact κv
      · rcases Finset.mem_union.1 hz with hz | hz
        · exact Xv z hz
        · obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.1 hz
          exact hb_lt x hx
    obtain ⟨s, hs_gt, sv, sd⟩ := dvd_cofinal_below p B.rdvd kL B.lh.1 hν.2.1 hU₀
    obtain ⟨h₀, h₀C, h₀b⟩ := hCof s sv
    let Y' := Y.image h₀
    have hY'cl : IsRhoClosed ρ (↑Y' : Set O) := by
      have eq : (↑Y' : Set O) = h₀ '' (↑Y : Set O) := by simp [Y']
      rw [eq]
      exact lemma_2_9_3 p (restrict_cover h₀C.1 (by rw [Finset.coe_union]; exact Set.subset_union_right) Ycl)
    have hY'in : ∀ y' ∈ Y', κ ≤ y' ∧ y' < v := by
      intro y' hy'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
      have κs : κ < s := (Finset.le_sup (f := id) (Finset.mem_insert_self κ _)).trans_lt hs_gt
      exact ⟨(κs.trans (h₀b y hy).1).le, (h₀b y hy).2⟩
    obtain ⟨g, gC, gb⟩ := cofinal_cover_below p B.rdvd T B.pos hV.2.1 hκv hY'cl hY'in uV
    let f : O → O := fun z => if z ∈ X then z else g (h₀ z)
    have fX (x : O) (hx : x ∈ X) : f x = x := if_pos hx
    have fY (y : O) (hy : y ∈ Y) : f y = g (h₀ y) :=
      if_neg fun h => (XltY y h y hy).false
    have Xs (x : O) (hx : x ∈ X) : x < s :=
      (Finset.le_sup (f := id) (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))).trans_lt hs_gt
    have above_s (z : O) (sz : s ≤ z) (i : O) : s ≤ fOp ρ i z := by
      rw [← Ordinal.add_sub_cancel_of_le sz, relative_fOp_shift_grid p sd]
      exact le_self_add
    have hg_ge_s (y : O) (hy : y ∈ Y) : s ≤ g (h₀ y) :=
      sv.le.trans (vu.trans (gb (h₀ y) (Finset.mem_image_of_mem _ hy)).1.le)
    have ghC : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y : Set O) (g ∘ h₀) :=
      lemma_2_9_1 (restrict_cover h₀C.1 (by rw [Finset.coe_union]; exact Set.subset_union_right) Ycl)
        (by simp [Y']) gC
    refine ⟨f, ⟨⟨by rw [Finset.coe_union]; exact lemma_2_2_4_union Xcl Ycl, ⟨?_, ?_⟩, ?_⟩, fX⟩, ?_⟩
    · intro x hx y hy xy
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx <;>
        rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
      · rwa [fX x hx, fX y hy]
      · rw [fX x hx, fY y hy]; exact (Xs x hx).trans_le (hg_ge_s y hy)
      · exact absurd xy (not_lt.2 (XltY y hy x hx).le)
      · rw [fY x hx, fY y hy]; exact ghC.2.1.1 (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) xy
    · intro x hx y hy i ip
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx <;>
        rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
      · rw [fX x hx, fX y hy]
      · rw [fX x hx, fY y hy]
        have Lx := relative_fOp_below_grid p sd ip (Xs x hx)
        have hne : fOp ρ i x ≠ y := by
          intro e
          have e' := (h₀C.1.2.1.2 x (Finset.mem_coe.2 (Finset.mem_union_left _ hx))
            y (Finset.mem_coe.2 (Finset.mem_union_right _ hy)) i ip).1 e
          rw [h₀C.2 x hx] at e'
          exact (Lx.trans (h₀b y hy).1).ne e'
        exact iff_of_false hne (Lx.trans_le (hg_ge_s y hy)).ne
      · rw [fY x hx, fX y hy]
        have hne : fOp ρ i x ≠ y := by
          intro e
          have e' := (h₀C.1.2.1.2 x (Finset.mem_coe.2 (Finset.mem_union_right _ hx))
            y (Finset.mem_coe.2 (Finset.mem_union_left _ hy)) i ip).1 e
          rw [h₀C.2 y hy] at e'
          exact ((Xs y hy).trans_le (above_s _ (h₀b x hx).1.le i)).ne' e'
        exact iff_of_false hne ((Xs y hy).trans_le (above_s _ (hg_ge_s x hx) i)).ne'
      · rw [fY x hx, fY y hy]; exact ghC.2.1.2 x (Finset.mem_coe.2 hx) y (Finset.mem_coe.2 hy) i ip
    · intro x hx y hy
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx <;>
        rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
      · rw [fX x hx, fX y hy]; exact ⟨id, id⟩
      · rw [fX x hx, fY y hy]
        refine ⟨fun r1 => ?_, fun r2 => (no2XY x hx y hy r2).elim⟩
        have r1' := (h₀C.1.2.2 x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy)).1 r1
        rw [h₀C.2 x hx] at r1'
        have bx_lt : b x hx < h₀ y := by
          have hm : b x hx ∈ U₀ := Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))
          exact ((Finset.le_sup (f := id) hm).trans_lt hs_gt).trans (h₀b y hy).1
        have rxv : rel1 ρ x v := (hb_spec x hx).resolve_right fun no => no (h₀ y) bx_lt (h₀b y hy).2 r1'
        have vg : rel1 ρ v (g (h₀ y)) :=
          relative_first_between (vu.trans (gb (h₀ y) (Finset.mem_image_of_mem _ hy)).1.le)
            ((gb (h₀ y) (Finset.mem_image_of_mem _ hy)).2.le.trans hV.1.2) hvL.1
        exact relative_first_trans p rxv vg
      · exact ⟨fun r => absurd (rel1_le r) (not_le.2 (XltY y hy x hx)),
          fun r => absurd (rel2_le r) (not_le.2 (XltY y hy x hx))⟩
      · rw [fY x hx, fY y hy]; exact ghC.2.2 x (Finset.mem_coe.2 hx) y (Finset.mem_coe.2 hy)
    · intro y hy
      rw [fY y hy]
      exact gb (h₀ y) (Finset.mem_image_of_mem _ hy)

/-- **Strict power-width growth (nonterminal)**: for `η₁ < η₂` with `ω^{η₂} < μ`,
`relNuWidth (ω^{η₁}) < relNuWidth (ω^{η₂})`. -/
theorem relNuWidth_strict_power_nonterminal {ρ α L η₁ η₂ : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (B : RelBlockLaws ρ (relKappa ρ α) L)
    (hκlim : Order.IsSuccLimit (relKappa ρ α))
    (ee : η₁ < η₂) (top : (ω : O) ^ η₂ < relMuVal ρ (relKappa ρ α) L) :
    relNuWidth ρ (relKappa ρ α) L ((ω : O) ^ η₁) <
      relNuWidth ρ (relKappa ρ α) L ((ω : O) ^ η₂) := by
  let κ := relKappa ρ α
  have p := C.p
  have kp : 0 < κ := kappa_pos C.hk C.ap
  let pw := (ω : O) ^ η₁
  let q := (ω : O) ^ η₂
  let v := relNuVal ρ κ L q
  let V := relNuVal ρ κ L (q + 1)
  let d := relNuWidth ρ κ L q
  have qp : pw < q := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 ee
  have q0 : 0 < q := Ordinal.opow_pos _ Ordinal.omega0_pos
  have qlim : Order.IsSuccLimit q :=
    Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (bot_le.trans_lt ee).ne'
  have VEq : v + d = V := relNuWidth_endpoint p B top
  have Dlim : Order.IsSuccLimit d := relNuWidth_limit p B hκlim top
  obtain ⟨j, Dgrid⟩ := relNuWidth_grid p B top
  have hν := nuVal_mem_nuSet p B top.le
  have hV := nuVal_mem_nuSet p B (Order.add_one_le_of_lt top)
  have vV : v < V := (nuVal_lt_nuVal_iff p B top.le (Order.add_one_le_of_lt top)).2 (lt_add_one q)
  have v0 : 0 < v := kp.trans_le hν.1.1
  by_contra! bad
  have hPull : Pull ρ (rel1 ρ) (rel2 ρ) v V (fun y z => rel1 ρ y V → rel1 ρ z v) := by
    intro X Y xv yv cl
    have xs : X.sup id < v := (Finset.sup_lt_iff v0).2 xv
    obtain ⟨σ, σq, xσ⟩ := relNu_earlier_above p B top.le qlim xs
    let τ := σ + pw
    have τq : τ < q := Ordinal.isPrincipal_add_omega0_opow η₂ σq qp
    have τμ : τ < relMuVal ρ κ L := τq.trans top
    let u := relNuVal ρ κ L τ
    let U := relNuVal ρ κ L (τ + 1)
    have hτ := nuVal_mem_nuSet p B τμ.le
    have hU := nuVal_mem_nuSet p B (Order.add_one_le_of_lt τμ)
    have uU : u < U := (nuVal_lt_nuVal_iff p B τμ.le (Order.add_one_le_of_lt τμ)).2 (lt_add_one τ)
    have Uv : U ≤ v := (nuVal_le_nuVal_iff p B (Order.add_one_le_of_lt τq |>.trans top.le) top.le).2
      (Order.add_one_le_of_lt τq)
    have uV : u + d ≤ U := by
      have le : d ≤ relNuWidth ρ κ L τ := bad.trans_eq (relNuWidth_shift_power p B τμ).symm
      exact ((add_le_add_iff_left u).2 le).trans_eq (relNuWidth_endpoint p B τμ)
    have xu (x : O) (hx : x ∈ X) : x < u := ((Finset.le_sup (f := id) hx).trans_lt xσ).trans_le
      ((nuVal_le_nuVal_iff p B (σq.le.trans top.le) τμ.le).2 le_self_add)
    have hB (z : O) (zd : z < d) :
        v + z ∈ relBlockJBar ρ κ L q ∧ u + z ∈ relBlockJBar ρ κ L τ := by
      unfold relBlockJBar
      rw [if_pos top, if_pos τμ]
      exact ⟨⟨le_self_add, ((add_lt_add_iff_left v).2 zd).trans_eq VEq⟩,
        ⟨le_self_add, ((add_lt_add_iff_left u).2 zd).trans_le uV⟩⟩
    have Xcl : IsRhoClosed ρ (↑X : Set O) := by
      apply (lemma_2_2_3_f0 p).2
      intro x hx
      have hx' : x ∈ X := hx
      have mem := (lemma_2_2_3_f0 p).1 cl x (Finset.mem_coe.2 (Finset.mem_union_left _ hx'))
      rcases Finset.mem_union.1 (Finset.mem_coe.1 mem) with mx | my
      · exact mx
      · exact absurd ((fOp_zero_le ρ x).trans_lt (xv x hx')) (not_lt.2 (yv _ my).1)
    have Ycl : IsRhoClosed ρ (↑Y : Set O) :=
      closed_upper p (dvd_trans C.rk hν.2.1) xv (fun y hy => (yv y hy).1) cl
    let s : O → O := fun y => u + (y - v)
    have diff (y : O) (hy : y ∈ Y) : y - v < d := (add_lt_add_iff_left v).1
      ((Ordinal.add_sub_cancel_of_le (yv y hy).1).trans_lt ((yv y hy).2.trans_eq VEq.symm))
    have diff_eq (y : O) (hy : y ∈ Y) : v + (y - v) = y := Ordinal.add_sub_cancel_of_le (yv y hy).1
    have xm (x : O) (hx : x ∈ Y) (y : O) (hy : y ∈ Y) (xy : x < y) : x - v < y - v :=
      (add_lt_add_iff_left v).1 ((diff_eq x hx).trans_lt (xy.trans_eq (diff_eq y hy).symm))
    have sC : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y : Set O) s := by
      refine ⟨Ycl, ⟨fun x hx y hy lt => (add_lt_add_iff_left u).2 (xm x hx y hy lt), ?_⟩, ?_⟩
      · intro x hx y hy i ip
        have ρv : ρ ∣ v := dvd_trans C.rk hν.2.1
        have ρu : ρ ∣ u := dvd_trans C.rk hτ.2.1
        have fx : fOp ρ i x = v + fOp ρ i (x - v) := by
          conv_lhs => rw [← diff_eq x hx]
          exact relative_fOp_shift_grid p ρv i (x - v)
        have fsx : fOp ρ i (s x) = u + fOp ρ i (x - v) :=
          relative_fOp_shift_grid p ρu i (x - v)
        rw [fx, fsx]
        constructor
        · intro e
          have : fOp ρ i (x - v) = y - v := add_left_cancel (e.trans (diff_eq y hy).symm)
          rw [this]
        · intro e
          have : fOp ρ i (x - v) = y - v := add_left_cancel e
          rw [this, diff_eq y hy]
      · intro x hx y hy
        constructor
        · intro rr
          rcases (rel1_le rr).lt_or_eq with lt | rfl
          · have src := (rel_common_offset_rows C W B top.le τμ.le (xm x hx y hy lt)
              (hB _ (diff y hy)).1 (hB _ (diff y hy)).2).1
            rw [diff_eq x hx, diff_eq y hy] at src
            exact src.1 rr
          · exact rel1_refl ρ _
        · intro rr
          rcases (rel2_le rr).lt_or_eq with lt | rfl
          · have src := (rel_common_offset_rows C W B top.le τμ.le (xm x hx y hy lt)
              (hB _ (diff y hy)).1 (hB _ (diff y hy)).2).2
            rw [diff_eq x hx, diff_eq y hy] at src
            exact src.1 rr
          · exact rel2_refl ρ _
    have sr (y : O) (hy : y ∈ Y) (r : rel1 ρ y V) : rel1 ρ (s y) (u + d) := by
      rw [← diff_eq y hy, ← VEq] at r
      exact rel_shifted_rowone_to_cap C W B top.le τμ.le (diff y hy) Dlim hB r
    have slt (y : O) (hy : y ∈ Y) : s y < u + d := (add_lt_add_iff_left u).2 (diff y hy)
    have no2 : ∀ x ∈ (↑X : Set O), ∀ y ∈ (↑Y : Set O), ¬ rel2 ρ x y := by
      intro x hx y hy
      exact rel_no_external_second_bar p B top.le (xv x hx) (by unfold relBlockJBar; rw [if_pos top]; exact yv y hy)
    rcases uV.lt_or_eq with lt | eq
    · have Zbar : u + d ∈ relBlockJBar ρ κ L τ := by unfold relBlockJBar; rw [if_pos τμ]; exact ⟨le_self_add, lt⟩
      have dk : κ ∣ d := ⟨j + 1, Dgrid⟩
      have div : κ ∣ u + d := dvd_add hτ.2.1 dk
      have t2 : rel2 ρ u (u + d) := (bar_block_start p B τμ.le Zbar).second _ le_self_add le_rfl div
      have sYcl : IsRhoClosed ρ (↑(Y.image s) : Set O) := by
        have eqI : (↑(Y.image s) : Set O) = s '' (↑Y : Set O) := by simp
        rw [eqI]; exact lemma_2_9_3 p sC
      obtain ⟨g, gC, gt, glt, linked⟩ := (rel2_spec.1 t2).2.2 X (Y.image s) xu
        (fun z hz => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz; exact ⟨le_self_add, slt y hy⟩)
        (by rw [Finset.coe_union]; exact lemma_2_2_4_union Xcl sYcl)
      have gCovY : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y : Set O) (g ∘ s) :=
        lemma_2_9_1 sC (by rw [Finset.coe_union, Finset.coe_image]; exact Set.subset_union_right) gC.1
      -- Pad `g ∘ s` with `id` on `X`: pick separator `u`? Wait: `g (s y) < u`, so pick `ρ`-multiple `sep` in `(X.sup, min g(sY))`?
      -- Even simpler: `gC` ALREADY covers `X ∪ Y.image s` fixing `X`! We just need `pad_cover`?
      -- Wait: `g (s y)` is BELOW `u`, and `X < u`! We can just define `f z := if z < v then z else g (s z)`
      -- and check `f` directly using `gC`! Wait: `g` maps `Y.image s` into `(X.sup, u)` and fixes `X`!
      -- Use `s₀ = u`? No, `g (s y) < u`, so `s` in `pad_cover` needs `X < sep ≤ g (s y)`.
      -- Since `X ∪ Y` has `X < v` and `Y ≥ v`, just check `Cover ρ (rel1 ρ) (rel2 ρ) X Y (fun z => if z < v then z else g (s z))` directly!
      let F : O → O := fun z => if z < v then z else g (s z)
      have FX (x : O) (hx : x ∈ X) : F x = x := if_pos (xv x hx)
      have FY (y : O) (hy : y ∈ Y) : F y = g (s y) := if_neg (not_lt.2 (yv y hy).1)
      have ρv : ρ ∣ v := dvd_trans C.rk hν.2.1
      have Fcov : Cover ρ (rel1 ρ) (rel2 ρ) X Y F := by
        refine ⟨⟨cl, ⟨?_, ?_⟩, ?_⟩, FX⟩
        · intro a ha b hb ab
          rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with ha | ha <;>
            rcases Finset.mem_union.1 (Finset.mem_coe.1 hb) with hb | hb
          · rwa [FX a ha, FX b hb]
          · rw [FX a ha, FY b hb]; exact gt a ha (s b) (Finset.mem_image_of_mem s hb)
          · exact absurd ab (not_lt.2 ((xv b hb).le.trans (yv a ha).1))
          · rw [FY a ha, FY b hb]; exact gCovY.2.1.1 (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) ab
        · intro a ha b hb i ip
          rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with ha | ha <;>
            rcases Finset.mem_union.1 (Finset.mem_coe.1 hb) with hb | hb
          · rw [FX a ha, FX b hb]
          · rw [FX a ha, FY b hb]
            have La := relative_fOp_below_grid p ρv ip (xv a ha)
            have gfa := gC.1.2.1.2 a (Finset.mem_coe.2 (Finset.mem_union_left _ ha))
              (s b) (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem s hb))) i ip
            rw [gC.2 a ha] at gfa
            have Lua := relative_fOp_below_grid p (dvd_trans C.rk hτ.2.1) ip (xu a ha)
            exact iff_of_false (La.trans_le (yv b hb).1).ne
              (fun e => (Lua.trans_le le_self_add).ne (gfa.2 e))
          · rw [FY a ha, FX b hb]
            have above_v : v ≤ fOp ρ i a := by
              rw [← Ordinal.add_sub_cancel_of_le (yv a ha).1, relative_fOp_shift_grid p ρv]
              exact le_self_add
            have above_u : u ≤ fOp ρ i (s a) := by
              change u ≤ fOp ρ i (u + (a - v))
              rw [relative_fOp_shift_grid p (dvd_trans C.rk hτ.2.1)]
              exact le_self_add
            have gfa := gC.1.2.1.2 (s a) (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem s ha)))
              b (Finset.mem_coe.2 (Finset.mem_union_left _ hb)) i ip
            rw [gC.2 b hb] at gfa
            exact iff_of_false ((xv b hb).trans_le above_v).ne'
              (fun e => ((xu b hb).trans_le above_u).ne' (gfa.2 e))
          · rw [FY a ha, FY b hb]; exact gCovY.2.1.2 a (Finset.mem_coe.2 ha) b (Finset.mem_coe.2 hb) i ip
        · intro a ha b hb
          rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with ha | ha <;>
            rcases Finset.mem_union.1 (Finset.mem_coe.1 hb) with hb | hb
          · rw [FX a ha, FX b hb]; exact ⟨id, id⟩
          · rw [FX a ha, FY b hb]
            exact ⟨fun r => relative_first_between (gt a ha _ (Finset.mem_image_of_mem s hb)).le
                (((glt _ (Finset.mem_image_of_mem s hb)).trans (uU.trans_le Uv)).le.trans (yv b hb).1) r,
              fun r => (no2 a ha b hb r).elim⟩
          · exact ⟨fun r => absurd (rel1_le r) (not_le.2 ((xv b hb).trans_le (yv a ha).1)),
              fun r => absurd (rel2_le r) (not_le.2 ((xv b hb).trans_le (yv a ha).1))⟩
          · rw [FY a ha, FY b hb]; exact gCovY.2.2 a (Finset.mem_coe.2 ha) b (Finset.mem_coe.2 hb)
      refine ⟨F, Fcov, fun x hx y hy => by rw [FY y hy]; exact gt x hx _ (Finset.mem_image_of_mem s hy),
        fun y hy => by rw [FY y hy]; exact (glt _ (Finset.mem_image_of_mem s hy)).trans (uU.trans_le Uv), ?_⟩
      intro y hy rr
      rw [FY y hy]
      have r1 := linked _ (Finset.mem_image_of_mem s hy) (sr y hy rr)
      have reach := (B.reach hτ.1.1 hτ.1.2 hτ.2.1 hτ.2.2).1
      exact relative_first_trans p r1 (relative_first_between (uU.le.trans Uv) hν.1.2 reach)
    · -- `u + d = U`: pad `s` directly with `id` on `X` using `pad_cover` with separator `u`!
      have P := RelativeRowTwoReach.pad_cover p (dvd_trans C.rk hτ.2.1) (X := ↑X) (Y := ↑Y)
        xu (fun y hy => (yv y hy).1) (uU.le.trans Uv) Xcl sC
        (fun y _ => le_self_add) (fun y hy => ((slt y hy).trans_eq eq).trans_le Uv) no2
      refine ⟨fun z => if z < v then z else s z,
        ⟨by rw [Finset.coe_union]; exact P, fun x hx => if_pos (xv x hx)⟩,
        fun x hx y hy => by dsimp only; rw [if_neg (not_lt.2 (yv y hy).1)]; exact (xu x hx).trans_le le_self_add,
        fun y hy => by dsimp only; rw [if_neg (not_lt.2 (yv y hy).1)]; exact ((slt y hy).trans_eq eq).trans_le Uv, ?_⟩
      intro y hy rr
      dsimp only; rw [if_neg (not_lt.2 (yv y hy).1)]
      have r1 := eq ▸ sr y hy rr
      have reach := (B.reach hU.1.1 hU.1.2 hU.2.1 hU.2.2).1
      exact relative_first_trans p r1 (relative_first_between Uv hν.1.2 reach)
  have r2 : rel2 ρ v V := rel2_spec.2 ⟨vV.le, rel_nu_up p B C.T q0 top, hPull⟩
  exact hV.2.2 v vV r2

/-- Helper: `relKappa ρ β` is a limit ordinal when `β > ρ` is an epsilon number. -/
theorem relKappa_isLimit_of_eps {ρ β : O} (hρ : AddIndec ρ) (ρβ : ρ < β) (ep : (ω : O) ^ β = β)
    (hb : BoundedExceptions ρ β) : Order.IsSuccLimit (relKappa ρ β) := by
  have rd := recData_of_bounded hρ β hb
  have H := rd.1
  have lim : Order.IsSuccLimit β := eps_limit ep (hρ.pos.trans ρβ)
  have hbelow : ∀ η < β, HasRelKappa ρ η := fun η h => hasRelKappa_of_lt H h
  rw [relKappa_limit lim hbelow]
  have hmono : ∀ η₁ < β, ∀ η₂ < β, η₁ < η₂ → relKappa ρ η₁ < relKappa ρ η₂ :=
    fun _ _ _ h2 h12 => relKappa_strictMono (hbelow _ h2) h12
  refine Order.isSuccLimit_iff_of_orderBot.2 ⟨?_, ?_⟩
  · have hpos : 0 < relKappa ρ β := (hρ.pos.trans ρβ).trans_le (le_relKappa H)
    rw [relKappa_limit lim hbelow] at hpos; exact hpos.ne'
  · intro a hcov
    haveI : Nonempty (Set.Iio β) := ⟨⟨0, lim.bot_lt⟩⟩
    obtain ⟨η, hηlt⟩ := exists_lt_of_lt_ciSup hcov.1
    have hη1 : η.1 + 1 < β := lim.add_one_lt η.2
    have hη2 : η.1 + 1 + 1 < β := lim.add_one_lt hη1
    have hstep : a < relKappa ρ (η.1 + 1) := hηlt.trans (hmono η.1 η.2 (η.1 + 1) hη1 (lt_add_one _))
    have hlt : relKappa ρ (η.1 + 1) < ⨆ x : Set.Iio β, relKappa ρ x.1 :=
      (hmono (η.1 + 1) hη1 (η.1 + 1 + 1) hη2 (lt_add_one _)).trans_le
        (Ordinal.le_iSup (fun x : Set.Iio β => relKappa ρ x.1) ⟨η.1 + 1 + 1, hη2⟩)
    exact hcov.2 hstep hlt

/-- From `BoundedExceptions ρ β` and `RelSmallIntervals ρ (relKappa ρ β)` at an epsilon `β > ρ`,
all inputs `(C, W, B, hκlim, hdouble)` are discharged automatically. -/
theorem bundle_of_bounded_smallIntervals {ρ β : O} (hρ : AddIndec ρ) (ρβ : ρ < β)
    (ep : (ω : O) ^ β = β) (hb : BoundedExceptions ρ β)
    (T : RelSmallIntervals ρ (relKappa ρ β)) :
    let κ := relKappa ρ β
    let L := relLh ρ κ
    ChartHyp ρ β ∧ WallSupply ρ β ∧ RelBlockLaws ρ κ L ∧
      Order.IsSuccLimit κ ∧ κ + κ ≤ L := by
  have p := hρ.pos
  have βp : 0 < β := p.trans ρβ
  have rd := recData_of_bounded hρ β hb
  have H := rd.1
  have bdd := rd.2.1
  have fix := mul_opow_eq_self_of_lt_eps hρ ρβ ep
  have rk : ρ ∣ relKappa ρ β := (relKappa_dvd_iff hρ β H).2 ⟨(ω : O) ^ β, fix.symm⟩
  have M := relKappa_min1 H
  have R := relLh_spec p bdd
  have absorb : relLh ρ (relKappa ρ β) = relKappa ρ β + relLh ρ (relKappa ρ β) := rd.2.2.2.2 β fix.symm
  have hdouble : relKappa ρ β + relKappa ρ β ≤ relLh ρ (relKappa ρ β) := by
    conv_rhs => rw [absorb]
    exact (add_le_add_iff_left _).2 (rel1_le R.1)
  have kp : 0 < relKappa ρ β := βp.trans_le (le_relKappa H)
  have kL : relKappa ρ β < relLh ρ (relKappa ρ β) := (lt_add_of_pos_right _ kp).trans_le hdouble
  have B := blockLaws_of_smallIntervals p rk M R kL T
  have C : ChartHyp ρ β := ⟨p, H, βp, rk, T, B.dvd1⟩
  have W : WallSupply ρ β := wallSupply_of_bounded hρ fun i hi => fun j ji => hb j (ji.trans hi.le)
  exact ⟨C, W, B, relKappa_isLimit_of_eps hρ ρβ ep hb, hdouble⟩

end LogicUnity.CrossRepo.RelativeMuFirstLevel
