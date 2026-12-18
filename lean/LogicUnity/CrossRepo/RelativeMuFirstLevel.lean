import LogicUnity.CrossRepo.DotRelativeOrderReduction
import LogicUnity.CrossRepo.RelativeWallWitnessWindow
import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import LogicUnity.CrossRepo.DotWilkenHeightRelativeComponents
import LogicUnity.CrossRepo.DotWilkenHeightLocal
import R1Calculator.Carlson

/-!
# The relative first level of A = C (Item 2 of `A-EQUALS-C-PLAN.md`)

Lifts `NativeMuFirstLevel` (`A-R1578`) from pure `R₂` to Carlson's relative rows `rel1 ρ`, `rel2 ρ`
at every additively indecomposable base `ρ > 0`.

## Inputs
At an additively indecomposable base `ρ > 0` (`hρ : AddIndec ρ`) and an epsilon index `α > ρ`
(`ep : (ω : O) ^ α = α`, `ρα : ρ < α`), the results are parameterized by:
1. `hb : BoundedExceptions ρ α` — every exceptional index `i ≤ α` (`ρ * ω^i = i`) has bounded
   `rel1 ρ`-reach (definition of the relative core domain; gives `RecData ρ i` and `WallSupply ρ α`
   via `RelativeWallWitness.recData_of_bounded` and `wallSupply_of_bounded`);
2. `T : RelSmallIntervals ρ (relKappa ρ α)` — Carlson's Theorem 8.1 at `κ := relKappa ρ α`
   (gives `RelBlockLaws ρ κ L` via `blockLaws_of_smallIntervals` and `ChartHyp ρ α`).

The relative rows at the source epsilon `α` up to `α⁺ · (ω + 1)` are already unconditional in the
repo (`NativeMuFirstLevel.belowNextRelative` and `NativeMuFirstLevel.firstRelativePair_eps`).

## Main results
1. `chart_order_reduction_bar`: Carlson's order reduction extends from `relBlockJ` to the full
   block `relBlockJBar ρ κ L ξ` for every `ξ ≤ μ`.
2. `relNuWidth_strict_power_nonterminal` and `relNuWidth_strict_power_terminal`: strict growth of
   `relNuWidth` at powers of `ω`.
3. `relTerminal_chart_bounds_relative_component`: `rlow ρ α ν_μ L` is closed under `rel1 α`.
4. `relTerminal_host_of_next_le_mu` (Direction A): if `nextEps α ≤ μ`, then the terminal block
   `[ν_μ, relLh2 ρ ν_μ]` hosts the chart image of `α⁺ · ω <₂ α⁺ · (ω + 1)`, yielding a proper
   relative 3-chain `ν_μ <₂ x <₂ y` inside `[κ, L]`.
5. `relTerminalCap_lt_next_of_mu_lt`, `next_le_mu_of_relTerminal_host`, `relLh_lt_next_of_mu_lt`
   (Direction B): if `μ < nextEps α`, then `rlow ρ α ν_μ L < nextEps α` (so no relative pair fits
   in the terminal chart) and, when `κ < nextEps α`, `relLh ρ κ < nextEps α`.
6. `relKappa_fixed_of_mu_lt_below`: if every epsilon `β` with `ρ < β < α` satisfies
   `RelSmallIntervals ρ (relKappa ρ β)` and `μ^ρ_β < nextEps β`, then every `x < α` has
   `relLh ρ (relKappa ρ x) < α` and `relKappa ρ α = α`.
-/

namespace LogicUnity.CrossRepo.RelativeMuFirstLevel

open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O Cover Pull Cof Up rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le
  rel1_refl rel2_le_rel1 proper_rel1_dvd on_grid grid_mono)
open RnCarlson2016Part1Sec2 (AddIndec fOp fOp_zero fOp_zero_le fOp_zero_eq_self_iff_dvd
  IsRhoClosed IsRhoEmb IsRhoCovering lemma_2_2_3_f0 lemma_2_2_4_union lemma_2_4_2_imp_3
  lemma_2_4_3_imp_1 lemma_2_9_1 lemma_2_9_3)
open RnKappaIndex (Min1 IsLh BoundedReach)
open LogicUnity.CrossRepo.DotWilkenHeight (rel2_refl relative_first_between relative_first_trans
  relative_second_trans strict_rel1_pos strict_rel2_target_dvd rel_strict_mult_cofinal
  relative_fOp_shift_grid relative_fOp_below_grid no_dvd_in_cell cover_pin_rem rhoPin rhoPin_mem
  rhoPin_split rhoPin_coords rhoPin_eq_of_dvd splitFin
  pin slot pin_le pin_dvd relRoot relRoot_reaches relRoot_le relRoot_minimal
  relativeIndex relativeIndex_monotone relativeIndex_strict)
open LogicUnity.CrossRepo.RelativeMinShift (rel1_zero_eq rel2_eq_of_min1 no_rel1_across_min1
  no_rel2_across_min1)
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
open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps
  nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.NativeMuFirstLevel (BelowNextRelative FirstRelativePair
  belowNextRelative firstRelativePair_eps eps_principal eps_limit nextEps_pos
  opow_lt_eps mul_absorb le_opow_exp_iff opow_exp_lt_iff)
open LogicUnity.CrossRepo.RelativeBelowEpsilonCaps (addIndec_of_eps)

/-! ### 1. Basic ordinal, `rel1` continuity, and `ridx` helpers -/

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

/-- Every index `i < nextEps α` has `BoundedExceptions α i` vacuously. -/
theorem boundedExceptions_below_nextEps {α i : O} (ep : (ω : O) ^ α = α) (hi : i < nextEps α) :
    BoundedExceptions α i := by
  intro j ji fix _
  obtain ⟨αj, jep⟩ :=
    DotRelativeSecondEpsilon.fixed_index_is_later_epsilon (addIndec_of_eps ep) fix
  exact absurd (nextEps_le_of_lt_eps αj jep) (not_le.2 (ji.trans_lt hi))

/-- Every `j < nextEps α` has `HasRelKappa α j`, `relKappa α j < nextEps α`, and
`relLh α (relKappa α j) < nextEps α`. -/
theorem below_nextEps_data {α j : O} (ep : (ω : O) ^ α = α) (hj : j < nextEps α) :
    HasRelKappa α j ∧ relKappa α j < nextEps α ∧
      BoundedReach (rel1 α) (relKappa α j) ∧ relLh α (relKappa α j) < nextEps α ∧
      RelWitnessed α (relLh α (relKappa α j)) := by
  have hα := addIndec_of_eps ep
  have p := hα.pos
  have B := belowNextRelative ep
  have rd := recData_of_bounded hα j (boundedExceptions_below_nextEps ep hj)
  have hk : HasRelKappa α j := rd.1
  have hb : BoundedReach (rel1 α) (relKappa α j) := rd.2.1
  have wit : RelWitnessed α (relLh α (relKappa α j)) := rd.2.2.1
  have rk_lt : relKappa α j < nextEps α := by
    by_contra h
    push Not at h
    have m := relativeIndex_monotone α h
    rw [B.index_next, (isKappaIndex_iff_relativeIndex.1 (relKappa_spec hk)).2] at m
    exact (Ordinal.lift_lt.2 hj).not_ge m
  have lh_lt : relLh α (relKappa α j) < nextEps α :=
    B.short _ rk_lt _ (relLh_spec p hb).1
  exact ⟨hk, rk_lt, hb, lh_lt, wit⟩

/-- If `ridx α x < nextEps α`, then `x < nextEps α`, `relLh α (relRoot α x) < nextEps α`,
and `RelWitnessed α (relLh α (relRoot α x))`. -/
theorem lt_next_of_ridx_lt {α x : O} (ep : (ω : O) ^ α = α) (hx : ridx α x < nextEps α) :
    x < nextEps α ∧ relLh α (relRoot α x) < nextEps α ∧
      RelWitnessed α (relLh α (relRoot α x)) := by
  have p := (addIndec_of_eps ep).pos
  have D := below_nextEps_data ep hx
  have hroot : relRoot α x = relKappa α (ridx α x) := (relKappa_ridx p x).symm
  have xle : x ≤ relLh α (relRoot α x) := by
    rw [hroot]
    exact (relLh_spec p D.2.2.1).2 (rel1_relKappa_ridx p x)
  rw [hroot]
  exact ⟨xle.trans_lt (hroot ▸ D.2.2.2.1), D.2.2.2.1, D.2.2.2.2⟩

/-- For any `x < α` (with `0 < α`), `relKappa α x = x` and `ridx α x = x`; also `ridx α α = α`. -/
theorem relKappa_eq_self_le_base {α : O} (hα : AddIndec α) (ep : (ω : O) ^ α = α) :
    ∀ x ≤ α, relKappa α x = x := by
  have p := hα.pos
  have min_lt : ∀ y < α, Min1 (rel1 α) y := by
    intro y hy z zy r
    rcases eq_zero_or_pos z with rfl | zp
    · exact (zy.ne' (rel1_zero_eq p r)).elim
    · obtain ⟨q, hq⟩ := proper_rel1_dvd p zy r
      have qp : 0 < q := pos_iff_ne_zero.2 fun h => by rw [h, mul_zero] at hq; exact zp.ne' hq
      exact (zy.trans hy).not_ge (hq ▸ Ordinal.le_mul_left α qp)
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro xα
    have Hx : HasRelKappa α x := (below_nextEps_data ep (xα.trans_lt (lt_nextEps α))).1
    refine le_antisymm ?_ (le_relKappa Hx)
    induction x using Ordinal.limitRecOn with
    | zero => rw [relKappa_zero]
    | add_one y _ =>
      have yα : y < α := (lt_add_one y).trans_le xα
      have Hy : HasRelKappa α y := (below_nextEps_data ep (yα.trans (lt_nextEps α))).1
      have Hby : BoundedReach (rel1 α) (relKappa α y) :=
        (below_nextEps_data ep (yα.trans (lt_nextEps α))).2.2.1
      have ky : relKappa α y = y := ih y (lt_add_one y) yα.le
      have lhy : relLh α (relKappa α y) = y := by
        rw [ky]
        have sp := relLh_spec p (ky ▸ Hby)
        refine le_antisymm ?_ (rel1_le sp.1)
        by_contra h
        have yl : y < relLh α y := lt_of_not_ge h
        rcases eq_zero_or_pos y with rfl | yp
        · exact yl.ne' (rel1_zero_eq p sp.1)
        · obtain ⟨q, hq⟩ := proper_rel1_dvd p yl sp.1
          have qp : 0 < q := pos_iff_ne_zero.2 fun h => by rw [h, mul_zero] at hq; exact yp.ne' hq
          exact yα.not_ge (hq ▸ Ordinal.le_mul_left α qp)
      rw [relKappa_succ p Hy Hby, lhy]
    | limit y lim _ =>
      rw [relKappa_limit lim fun z zy => (below_nextEps_data ep ((zy.trans_le xα).trans (lt_nextEps α))).1]
      exact Ordinal.iSup_le fun z => (ih z.1 z.2 (z.2.le.trans xα)).le.trans z.2.le

theorem ridx_base {α : O} (ep : (ω : O) ^ α = α) : ridx α α = α := by
  have hα := addIndec_of_eps ep
  have Hα := (below_nextEps_data ep (lt_nextEps α)).1
  have eq := relKappa_eq_self_le_base hα ep α le_rfl
  simpa [eq] using ridx_relKappa hα.pos Hα

/-- **5-line `ridx` additivity bound**: adding `d` increases `ridx α` by at most `d`. -/
theorem le_relKappa_ridx_add {α x d : O} (p : 0 < α)
    (h : HasRelKappa α (ridx α x + d)) (dp : 0 < d) :
    x + d ≤ relKappa α (ridx α x + d) := by
  revert h dp
  induction d using Ordinal.limitRecOn with
  | zero => intro _ dp; exact (lt_irrefl _ dp).elim
  | add_one y ih =>
    intro h _
    rcases eq_zero_or_pos y with rfl | yp
    · rw [zero_add] at h ⊢
      have lt := lt_relKappa_of_ridx_lt p h (lt_add_one (ridx α x))
      exact Order.add_one_le_of_lt lt
    · have hy : HasRelKappa α (ridx α x + y) :=
        hasRelKappa_of_lt h (by rw [← add_assoc]; exact lt_add_one _)
      have step := ih hy yp
      have lt := relKappa_strictMono h (by rw [← add_assoc]; exact lt_add_one _)
      rw [← add_assoc]
      exact Order.add_one_le_of_lt (step.trans_lt lt)
  | limit y lim ih =>
    intro h _
    have eq : x + y = ⨆ z : Set.Iio y, (x + z.1) := by
      apply le_antisymm
      · apply le_of_forall_lt
        intro w hw
        rcases lt_or_ge w x with wx | xw
        · exact (wx.trans_le le_self_add).trans_le
            (Ordinal.le_iSup (fun z : Set.Iio y => x + z.1) ⟨0, lim.bot_lt⟩)
        · have wy : w - x < y :=
            (add_lt_add_iff_left x).1 ((Ordinal.add_sub_cancel_of_le xw).trans_lt hw)
          have w1 : w - x + 1 < y := lim.add_one_lt wy
          have lt : w < x + (w - x + 1) :=
            (Ordinal.add_sub_cancel_of_le xw).symm.trans_lt
              ((add_lt_add_iff_left x).2 (lt_add_one _))
          exact lt.trans_le (Ordinal.le_iSup (fun z : Set.Iio y => x + z.1) ⟨w - x + 1, w1⟩)
      · exact Ordinal.iSup_le fun z => (add_le_add_iff_left x).2 z.2.le
    rw [eq]
    refine Ordinal.iSup_le fun z => ?_
    rcases eq_zero_or_pos z.1 with hz | zp
    · rw [hz, add_zero]
      have lt := lt_relKappa_of_ridx_lt p h ((lt_add_iff_pos_right _).2 lim.bot_lt)
      exact lt.le
    · have hz : HasRelKappa α (ridx α x + z.1) :=
        hasRelKappa_of_lt h ((add_lt_add_iff_left _).2 z.2)
      exact (ih z.1 z.2 hz zp).trans (relKappa_mono h ((add_le_add_iff_left _).2 z.2.le))

theorem ridx_add_le {α x d : O} (p : 0 < α) (h : HasRelKappa α (ridx α x + d)) :
    ridx α (x + d) ≤ ridx α x + d := by
  rcases eq_zero_or_pos d with rfl | dp
  · simp
  · exact (ridx_mono p (le_relKappa_ridx_add p h dp)).trans_eq (ridx_relKappa p h)

theorem ridx_relLh_eq {α x : O} (ep : (ω : O) ^ α = α) (hx : ridx α x < nextEps α) :
    ridx α (relLh α (relRoot α x)) = ridx α x := by
  have p := (addIndec_of_eps ep).pos
  have D := below_nextEps_data ep hx
  have hroot : relRoot α x = relKappa α (ridx α x) := (relKappa_ridx p x).symm
  have reach : rel1 α (relRoot α x) (relLh α (relRoot α x)) := by
    rw [hroot]; exact (relLh_spec p D.2.2.1).1
  have hx_le : x ≤ relLh α (relRoot α x) := by
    rw [hroot]
    exact (relLh_spec p D.2.2.1).2 (by rw [← hroot]; exact relRoot_reaches α x)
  have eqroot : relRoot α (relLh α (relRoot α x)) = relRoot α x := by
    have hle1 : relRoot α (relLh α (relRoot α x)) ≤ relRoot α x :=
      relRoot_le reach
    have hle2 : relRoot α x ≤ relRoot α (relLh α (relRoot α x)) :=
      relRoot_le (relative_first_between
        (hle1.trans (relRoot_le (rel1_refl α x))) hx_le (relRoot_reaches α _))
    exact le_antisymm hle1 hle2
  have h1 : relKappa α (ridx α (relLh α (relRoot α x))) = relKappa α (ridx α x) := by
    rw [relKappa_ridx p _, eqroot, ← relKappa_ridx p x]
  exact relKappa_strictMono.injective_of_has (ridx_has p _) (ridx_has p _) h1
where
  relKappa_strictMono.injective_of_has {ρ a b : O} (ha : HasRelKappa ρ a) (hb : HasRelKappa ρ b)
      (h : relKappa ρ a = relKappa ρ b) : a = b := by
    rcases lt_trichotomy a b with lt | eq | gt
    · exact absurd h (relKappa_strictMono hb lt).ne
    · exact eq
    · exact absurd h.symm (relKappa_strictMono ha gt).ne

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

/-! ### 3. Block widths and strict power-width growth -/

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

/-- **Strict power-width growth (terminal)**: for `ω^{η₁} < μ`, `ν_μ + relNuWidth (ω^{η₁}) ≤ L`. -/
theorem relNuWidth_strict_power_terminal {ρ α L η₁ : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (B : RelBlockLaws ρ (relKappa ρ α) L)
    (hdouble : relKappa ρ α + relKappa ρ α ≤ L)
    (h1 : (ω : O) ^ η₁ < relMuVal ρ (relKappa ρ α) L) :
    relNuVal ρ (relKappa ρ α) L (relMuVal ρ (relKappa ρ α) L) +
      relNuWidth ρ (relKappa ρ α) L ((ω : O) ^ η₁) ≤ L := by
  let κ := relKappa ρ α
  have p := C.p
  have kp : 0 < κ := kappa_pos C.hk C.ap
  let μ := relMuVal ρ κ L
  let v := relNuVal ρ κ L μ
  let pw := (ω : O) ^ η₁
  have hμ := relMuVal_addIndecomp p B hdouble
  have hν := nuVal_mem_nuSet p B le_rfl
  have v0 : 0 < v := kp.trans_le hν.1.1
  have μlim : Order.IsSuccLimit μ := by
    have h1μ : (1 : O) < μ := by
      rcases eq_zero_or_pos η₁ with rfl | hη
      · rw [Ordinal.opow_zero] at h1; exact h1
      · exact (one_lt_omega0.trans_le (Ordinal.left_le_opow ω hη)).trans h1
    refine Order.isSuccLimit_iff_of_orderBot.2 ⟨hμ.1.ne', fun a hcov => ?_⟩
    exact hcov.2 (lt_add_one a) (((add_lt_add_iff_left a).2 h1μ).trans_eq (hμ.2 a hcov.1))
  by_contra! bad
  have h1' : rel1 ρ v (L + 1) := by
    refine rel1_spec.2 ⟨hν.1.2.trans le_self_add, fun X Y xv yv cl => ?_⟩
    have xs : X.sup id < v := (Finset.sup_lt_iff v0).2 xv
    obtain ⟨σ, σμ, xσ⟩ := relNu_earlier_above p B le_rfl μlim xs
    let τ := σ + pw
    have τμ : τ < μ := ((add_lt_add_iff_left σ).2 h1).trans_eq (hμ.2 σ σμ)
    let u := relNuVal ρ κ L τ
    let U := relNuVal ρ κ L (τ + 1)
    have hτ := nuVal_mem_nuSet p B τμ.le
    have Uv : U ≤ v := (nuVal_le_nuVal_iff p B (Order.add_one_le_of_lt τμ) le_rfl).2
      (Order.add_one_le_of_lt τμ)
    have d_eq : relNuWidth ρ κ L τ = relNuWidth ρ κ L pw := relNuWidth_shift_power p B τμ
    have uU_eq : u + relNuWidth ρ κ L pw = U := d_eq ▸ relNuWidth_endpoint p B τμ
    have xu (x : O) (hx : x ∈ X) : x < u := ((Finset.le_sup (f := id) hx).trans_lt xσ).trans_le
      ((nuVal_le_nuVal_iff p B σμ.le τμ.le).2 le_self_add)
    have Xcl : IsRhoClosed ρ (↑X : Set O) := by
      apply (lemma_2_2_3_f0 p).2
      intro x hx
      have mem := (lemma_2_2_3_f0 p).1 cl x (Finset.mem_coe.2 (Finset.mem_union_left _ hx))
      rcases Finset.mem_union.1 (Finset.mem_coe.1 mem) with mx | my
      · exact mx
      · exact absurd ((fOp_zero_le ρ x).trans_lt (xv x hx)) (not_lt.2 (yv _ my).1)
    have Ycl : IsRhoClosed ρ (↑Y : Set O) :=
      closed_upper p (dvd_trans C.rk hν.2.1) xv (fun y hy => (yv y hy).1) cl
    let s : O → O := fun y => u + (y - v)
    have diff_eq (y : O) (hy : y ∈ Y) : v + (y - v) = y := Ordinal.add_sub_cancel_of_le (yv y hy).1
    have diff_lt (y : O) (hy : y ∈ Y) : y - v < relNuWidth ρ κ L pw := (add_lt_add_iff_left v).1 <| by
      rw [diff_eq y hy]
      exact (Order.lt_add_one_iff.1 (yv y hy).2).trans_lt bad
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
        · intro e; rw [add_left_cancel (e.trans (diff_eq y hy).symm)]
        · intro e; rw [add_left_cancel e, diff_eq y hy]
      · intro x hx y hy
        have hy_bar_v : v + (y - v) ∈ relBlockJBar ρ κ L μ := by
          unfold relBlockJBar; rw [if_neg (lt_irrefl _), diff_eq y hy]
          exact ⟨(yv y hy).1, Order.lt_add_one_iff.1 (yv y hy).2⟩
        have hy_bar_u : u + (y - v) ∈ relBlockJBar ρ κ L τ := by
          unfold relBlockJBar; rw [if_pos τμ]
          exact ⟨le_self_add, ((add_lt_add_iff_left u).2 (diff_lt y hy)).trans_eq uU_eq⟩
        constructor
        · intro rr
          rcases (rel1_le rr).lt_or_eq with lt | rfl
          · have src := (rel_common_offset_rows C W B le_rfl τμ.le (xm x hx y hy lt) hy_bar_v hy_bar_u).1
            rw [diff_eq x hx, diff_eq y hy] at src; exact src.1 rr
          · exact rel1_refl ρ _
        · intro rr
          rcases (rel2_le rr).lt_or_eq with lt | rfl
          · have src := (rel_common_offset_rows C W B le_rfl τμ.le (xm x hx y hy lt) hy_bar_v hy_bar_u).2
            rw [diff_eq x hx, diff_eq y hy] at src; exact src.1 rr
          · exact rel2_refl ρ _
    have no2 : ∀ x ∈ (↑X : Set O), ∀ y ∈ (↑Y : Set O), ¬ rel2 ρ x y := by
      intro x hx y hy
      exact rel_no_external_second_bar p B le_rfl (xv x hx)
        (by unfold relBlockJBar; rw [if_neg (lt_irrefl _)]; exact ⟨(yv y hy).1, Order.lt_add_one_iff.1 (yv y hy).2⟩)
    have P := RelativeRowTwoReach.pad_cover p (dvd_trans C.rk hτ.2.1) (X := ↑X) (Y := ↑Y)
      xu (fun y hy => (yv y hy).1) ((nuVal_le_nuVal_iff p B τμ.le le_rfl).2 τμ.le) Xcl sC
      (fun y _ => le_self_add)
      (fun y hy => (((add_lt_add_iff_left u).2 (diff_lt y hy)).trans_eq uU_eq).trans_le Uv) no2
    exact ⟨fun z => if z < v then z else s z,
      ⟨by rw [Finset.coe_union]; exact P, fun x hx => if_pos (xv x hx)⟩,
      fun x hx y hy => by dsimp only; rw [if_neg (not_lt.2 (yv y hy).1)]; exact (xu x hx).trans_le le_self_add,
      fun y hy => by
        dsimp only; rw [if_neg (not_lt.2 (yv y hy).1)]
        exact (((add_lt_add_iff_left u).2 (diff_lt y hy)).trans_eq uU_eq).trans_le Uv,
      fun _ _ => trivial⟩
  exact (lt_add_one L).not_ge ((B.reach hν.1.1 hν.1.2 hν.2.1 hν.2.2).2 h1')

/-! ### 4. Terminal chart closure and Direction A (`α⁺ ≤ μ` ⇒ terminal 3-chain) -/

/-- **Terminal chart closure under `rel1 α`** (adaptation of `chart_first_expand` at `b = c + 1`
where `c = rlow ρ α ν_μ L`). -/
theorem relTerminal_chart_no_row_one_exit {ρ α L a : O} (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L) (a0 : 0 < a)
    (ha : a ≤ rlow ρ α (relNuVal ρ (relKappa ρ α) L (relMuVal ρ (relKappa ρ α) L)) L) :
    ¬ rel1 α a (rlow ρ α (relNuVal ρ (relKappa ρ α) L (relMuVal ρ (relKappa ρ α) L)) L + 1) := by
  classical
  let κ := relKappa ρ α
  have p := C.p
  have hk := C.hk
  have ap := C.ap
  have kp : 0 < κ := kappa_pos hk ap
  let μ := relMuVal ρ κ L
  let ν := relNuVal ρ κ L μ
  let c := rlow ρ α ν L
  let b := c + 1
  let l := rchart ρ α ν
  have lm : StrictMono l := rchart_strictMono hk ap
  have hν := nuVal_mem_nuSet p B le_rfl
  have νL : ν ≤ L := hν.1.2
  have aL : l a ≤ L := (rchart_le_iff p hk ap νL).2 ha
  have Llt : L < l b := by
    by_contra h
    exact (lt_add_one c).not_ge ((rchart_le_iff p hk ap νL).1 (not_lt.1 h))
  have ab : a < b := ha.trans_lt (lt_add_one c)
  have S : BlockStart ρ κ L ν L :=
    bar_block_start p B le_rfl (by unfold relBlockJBar; rw [if_neg (lt_irrefl _)]; exact ⟨νL, le_rfl⟩)
  have H : RelBelowAgreement ρ α ν b := by
    intro x y x0 _ yb
    have yL : l y ≤ L := (rchart_le_iff p hk ap νL).2 (Order.le_of_lt_succ yb)
    exact chart_order_reduction_bar C W B le_rfl x0
      (by unfold relBlockJBar; rw [if_neg (lt_irrefl _)]; exact ⟨rchart_base_le y, yL⟩)
  intro r
  have rρ : rel1 ρ (l a) (l b) := by
    have ρν : ρ ∣ ν := dvd_trans C.rk S.dvd
    refine rel1_spec.2 ⟨lm.monotone ab.le, ?_⟩
    intro XT YT xa yb cl
    let F := XT ∪ YT
    have Flb : ∀ z ∈ F, z < l b := fun z hz =>
      (Finset.mem_union.mp hz).elim (fun h => (xa z h).trans (lm ab)) (fun h => (yb z h).2)
    let q (z : O) : O := (z - ν) / κ
    let t (z : O) : O := (z - ν) % κ
    have tk (z : O) : t z < κ := Ordinal.mod_lt _ kp.ne'
    have split (z : O) (νz : ν ≤ z) : ν + κ * q z + t z = z := cell_split νz
    let low (z : O) : O := rlow ρ α ν z
    let fl (z : O) : O := α * q z
    have lowlt (z : O) (νz : ν ≤ z) (zb : z < l b) : low z < b := by
      by_contra hc; exact zb.not_ge ((rchart_le_iff p hk ap νz).2 (not_lt.1 hc))
    have lowa (z : O) (νz : ν ≤ z) (za : z < l a) : low z < a := by
      by_contra hc; exact za.not_ge ((rchart_le_iff p hk ap νz).2 (not_lt.1 hc))
    have alow (z : O) (νz : ν ≤ z) (az : l a ≤ z) : a ≤ low z := (rchart_le_iff p hk ap νz).1 az
    have fl_le (z : O) : fl z ≤ low z := le_self_add
    let Fb := F.filter (ν ≤ ·)
    let Sset := Fb.image low ∪ Fb.image fl
    have Smem (s : O) (hs : s ∈ Sset) : ∃ z ∈ Fb, s = low z ∨ s = fl z := by
      rcases Finset.mem_union.mp hs with h | h
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h; exact ⟨z, hz, Or.inl rfl⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h; exact ⟨z, hz, Or.inr rfl⟩
    have lowS (z : O) (hz : z ∈ Fb) : low z ∈ Sset := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
    have flS (z : O) (hz : z ∈ Fb) : fl z ∈ Sset := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
    have Fbm (z : O) (hz : z ∈ F) (νz : ν ≤ z) : z ∈ Fb := Finset.mem_filter.mpr ⟨hz, νz⟩
    have Fbν (z : O) (hz : z ∈ Fb) : ν ≤ z := (Finset.mem_filter.mp hz).2
    have FbF (z : O) (hz : z ∈ Fb) : z ∈ F := (Finset.mem_filter.mp hz).1
    have Sb (s : O) (hs : s ∈ Sset) : s < b := by
      obtain ⟨z, hz, e | e⟩ := Smem s hs <;> rw [e]
      · exact lowlt z (Fbν z hz) (Flb z (FbF z hz))
      · exact (fl_le z).trans_lt (lowlt z (Fbν z hz) (Flb z (FbF z hz)))
    have flcoords (z : O) : (fl z) / α = q z ∧ fl z % α = 0 := by
      simpa only [add_zero] using mul_add_coords (α := α) (q z) ap
    have lowcoords (z : O) : low z / α = q z ∧ low z % α = ridx ρ (t z) :=
      mul_add_coords (q z) (ridx_lt p hk (tk z))
    have Scl : IsRhoClosed α (↑Sset : Set O) := by
      apply (lemma_2_2_3_f0 ap).2
      intro s hs
      obtain ⟨z, hz, e | e⟩ := Smem s hs <;> rw [e, fOp_zero]
      · rw [(lowcoords z).1]; exact flS z hz
      · rw [(flcoords z).1]; exact flS z hz
    let X := Sset.filter (· < a)
    let Y := Sset.filter (a ≤ ·)
    have XY : X ∪ Y = Sset := splitFin Sset a
    obtain ⟨h, hC, hxy, hya, -⟩ := (rel1_spec.1 r).2 X Y
      (fun s hs => (Finset.mem_filter.mp hs).2)
      (fun s hs => ⟨(Finset.mem_filter.mp hs).2, Sb s (Finset.mem_filter.mp hs).1⟩)
      (by rw [XY]; exact Scl)
    have inXY (s : O) (hs : s ∈ Sset) : s ∈ X ∪ Y := XY ▸ hs
    have hfix (s : O) (hs : s ∈ Sset) (sa : s < a) : h s = s := hC.2 s (Finset.mem_filter.mpr ⟨hs, sa⟩)
    have hY (s : O) (hs : s ∈ Sset) (as : a ≤ s) : h s < a := hya s (Finset.mem_filter.mpr ⟨hs, as⟩)
    have hle (s : O) (hs : s ∈ Sset) : h s ≤ s := by
      rcases lt_or_ge s a with sa | as
      · rw [hfix s hs sa]
      · exact (hY s hs as).le.trans as
    have hb (s : O) (hs : s ∈ Sset) : h s < b := (hle s hs).trans_lt (Sb s hs)
    have hmono : StrictMonoOn h (↑Sset : Set O) := by have := hC.1.2.1.1; rwa [XY] at this
    have hrel (s : O) (hs : s ∈ Sset) (s' : O) (hs' : s' ∈ Sset) :
        (rel1 α s s' → rel1 α (h s) (h s')) ∧ (rel2 α s s' → rel2 α (h s) (h s')) :=
      hC.1.2.2 s (inXY s hs) s' (inXY s' hs')
    let c' (z : O) : O := h (fl z) / α
    have hfl (z : O) (hz : z ∈ Fb) : h (fl z) = α * c' z := by
      have P := (cover_pin_rem ap hC (inXY _ (flS z hz))).1
      have e : rhoPin α (fl z) = fl z := by change α * (fl z / α) = fl z; rw [(flcoords z).1]
      rw [e] at P; exact P.symm
    have hlow (z : O) (hz : z ∈ Fb) : h (low z) = α * c' z + ridx ρ (t z) := by
      have P := cover_pin_rem ap hC (inXY _ (lowS z hz))
      have e : rhoPin α (low z) = fl z := by change α * (low z / α) = fl z; rw [(lowcoords z).1]
      rw [e, hfl z hz] at P
      rw [← (lowcoords z).2, ← P.2]
      exact (Ordinal.div_add_mod (h (low z)) α).symm.trans (by rw [← P.1]; rfl)
    let Hm (z : O) : O := if z < ν then z else ν + κ * c' z + t z
    have Hlow (z : O) (zν : z < ν) : Hm z = z := if_pos zν
    have Hhigh (z : O) (νz : ν ≤ z) : Hm z = ν + κ * c' z + t z := if_neg (not_lt.2 νz)
    have HνS (z : O) (νz : ν ≤ z) : ν ≤ Hm z := by rw [Hhigh z νz]; exact le_self_add.trans le_self_add
    have c_le (z : O) (hz : z ∈ Fb) : c' z ≤ q z := by
      have := hle _ (flS z hz); rw [hfl z hz] at this; exact (mul_le_mul_iff_right₀ ap).1 this
    have Hle (z : O) (hz : z ∈ F) : Hm z ≤ z := by
      rcases lt_or_ge z ν with zν | νz
      · rw [Hlow z zν]
      · rw [Hhigh z νz]; conv_rhs => rw [← split z νz]
        exact add_le_add ((add_le_add_iff_left _).2 (mul_le_mul_right (c_le z (Fbm z hz νz)) κ)) le_rfl
    have c_mono (z w : O) (hz : z ∈ Fb) (hw : w ∈ Fb) (qq : q z < q w) : c' z < c' w := by
      have := hmono (flS z hz) (flS w hw) ((mul_lt_mul_iff_right₀ ap).2 qq)
      rw [hfl z hz, hfl w hw] at this; exact (mul_lt_mul_iff_right₀ ap).1 this
    have c_eq_iff (z w : O) (hz : z ∈ Fb) (hw : w ∈ Fb) : c' z = c' w ↔ q z = q w := by
      constructor
      · intro e
        rcases lt_trichotomy (q z) (q w) with lt | e' | gt
        · exact ((c_mono z w hz hw lt).ne e).elim
        · exact e'
        · exact ((c_mono w z hw hz gt).ne e.symm).elim
      · intro e; change h (fl z) / α = h (fl w) / α; rw [show fl z = fl w by change α * q z = α * q w; rw [e]]
    have lflow (z : O) (hz : z ∈ Fb) :
        rchart ρ α ν (h (low z)) = ν + κ * c' z + relKappa ρ (ridx ρ (t z)) := by
      rw [hlow z hz]; exact rchart_mul_add _ (ridx_lt p hk (tk z))
    have lfl (z : O) (hz : z ∈ Fb) : rchart ρ α ν (h (fl z)) = ν + κ * c' z := by
      rw [hfl z hz, ← add_zero (α * c' z), rchart_mul_add _ ap, relKappa_zero, add_zero]
    have lowl (z : O) : rchart ρ α ν (low z) = ν + κ * q z + relKappa ρ (ridx ρ (t z)) :=
      rchart_mul_add _ (ridx_lt p hk (tk z))
    have fll (z : O) : rchart ρ α ν (fl z) = ν + κ * q z := by
      show rchart ρ α ν (α * q z) = _
      rw [← add_zero (α * q z), rchart_mul_add _ ap, relKappa_zero, add_zero]
    have czero (z : O) (hz : z ∈ Fb) (q0 : q z = 0) : c' z = 0 := by
      have e : fl z = 0 := by change α * q z = 0; rw [q0, mul_zero]
      have := hfix _ (flS z hz) (e ▸ a0)
      change h (fl z) / α = 0; rw [this, e, Ordinal.zero_div]
    -- Every `Hm w` is `< l a ≤ L`!
    have Hm_lt_la (w : O) (hw : w ∈ F) : Hm w < l a := by
      rcases Finset.mem_union.mp hw with hx | hy
      · exact (Hle w hw).trans_lt (xa w hx)
      · have νw : ν ≤ w := (rchart_base_le a).trans (yb w hy).1
        rw [Hhigh w νw]
        apply lt_rchart C (tk w)
        rw [← hlow w (Fbm w hw νw)]
        exact hY _ (lowS w (Fbm w hw νw)) (alow w νw (yb w hy).1)
    have HL (w : O) (hw : w ∈ Fb) : ν + κ * c' w + t w ≤ L := by
      rw [← Hhigh w (Fbν w hw)]; exact (Hm_lt_la w (FbF w hw)).le.trans aL
    have cpos_q (z : O) (hz : z ∈ Fb) (cp : c' z ≠ 0) : 0 < q z := by
      by_contra hq; exact cp (czero z hz (le_antisymm (not_lt.1 hq) bot_le))
    have flpos (z : O) (qp : 0 < q z) : 0 < fl z := by simpa using (mul_lt_mul_iff_right₀ ap).2 qp
    have hflpos (z : O) (hz : z ∈ Fb) (cp : c' z ≠ 0) : 0 < h (fl z) := by
      rw [hfl z hz]; simpa using (mul_lt_mul_iff_right₀ ap).2 (pos_iff_ne_zero.2 cp)
    have κdvd (x : O) : κ ∣ ν + κ * x := mul_dvd_of S.dvd
    have baseRel : ∀ z ∈ Fb, ∀ w ∈ Fb, t z = 0 → (q z < q w ∨ (q z = q w ∧ 0 < t w)) →
        (rel1 ρ z w → rel1 ρ (ν + κ * c' z + t z) (ν + κ * c' w + t w)) ∧
        (rel2 ρ z w → rel2 ρ (ν + κ * c' z + t z) (ν + κ * c' w + t w)) := by
      intro z hz w hw t0 order
      have νz := Fbν z hz; have νw := Fbν w hw
      have ez' : z = ν + κ * q z := (split z νz).symm.trans (by rw [t0, add_zero])
      have qle : q z ≤ q w := order.elim le_of_lt (fun h => h.1.le)
      rw [t0, add_zero]
      constructor
      · intro R
        by_cases c0 : c' z = 0
        · rw [c0, mul_zero, add_zero]; exact S.reach _ (le_self_add.trans le_self_add) (HL w hw)
        · have qp := cpos_q z hz c0
          have zl : z ≤ rchart ρ α ν (low w) := by
            rw [ez', lowl w]; exact ((add_le_add_iff_left ν).2 (mul_le_mul_right qle κ)).trans le_self_add
          have Rw' : rel1 ρ z (rchart ρ α ν (low w)) :=
            relative_first_between zl (rchart_rlow_le p hk ap νw) R
          have IH1 := (H (fl z) (low w) (flpos z qp) (Sb _ (flS z hz)) (Sb _ (lowS w hw))).1.2
            (by rw [fll z, ← ez']; exact Rw')
          have hR := (hrel _ (flS z hz) _ (lowS w hw)).1 IH1
          have IH2 := (H (h (fl z)) (h (low w)) (hflpos z hz c0) (hb _ (flS z hz)) (hb _ (lowS w hw))).1.1 hR
          rw [lfl z hz, lflow w hw] at IH2
          exact relative_first_trans p IH2 (cell_root C (κdvd (c' w)) (tk w))
      · intro R
        have tw0 : t w = 0 := by
          by_contra tw
          apply C.T.noAcross (ν + κ * q w) (κdvd _) z
            (by rw [ez']; exact (add_le_add_iff_left ν).2 (mul_le_mul_right qle κ)) w
            (by
              conv_rhs => rw [← split w νw]
              exact lt_add_of_pos_right _ (pos_iff_ne_zero.2 tw))
            (by
              conv_lhs => rw [← split w νw]
              exact (add_lt_add_iff_left _).2 (tk w)) R
        rw [tw0, add_zero]
        have ew' : w = ν + κ * q w := (split w νw).symm.trans (by rw [tw0, add_zero])
        by_cases c0 : c' z = 0
        · rw [c0, mul_zero, add_zero]
          have hm := HL w hw; rw [tw0, add_zero] at hm
          exact S.second _ le_self_add hm (κdvd _)
        · have qp := cpos_q z hz c0
          have IH1 := (H (fl z) (fl w) (flpos z qp) (Sb _ (flS z hz)) (Sb _ (flS w hw))).2.2
            (by rw [fll z, fll w, ← ez', ← ew']; exact R)
          have hR := (hrel _ (flS z hz) _ (flS w hw)).2 IH1
          have IH2 := (H _ _ (hflpos z hz c0) (hb _ (flS z hz)) (hb _ (flS w hw))).2.1 hR
          rw [lfl z hz, lfl w hw] at IH2; exact IH2
    have blockrel : ∀ z ∈ Fb, ∀ w ∈ Fb,
        (rel1 ρ z w → rel1 ρ (ν + κ * c' z + t z) (ν + κ * c' w + t w)) ∧
        (rel2 ρ z w → rel2 ρ (ν + κ * c' z + t z) (ν + κ * c' w + t w)) := by
      intro z hz w hw
      have νz := Fbν z hz; have νw := Fbν w hw
      have ez := split z νz; have ew := split w νw
      suffices key : z ≤ w →
          (rel1 ρ z w → rel1 ρ (ν + κ * c' z + t z) (ν + κ * c' w + t w)) ∧
          (rel2 ρ z w → rel2 ρ (ν + κ * c' z + t z) (ν + κ * c' w + t w)) from
        ⟨fun R => (key (rel1_le R)).1 R, fun R => (key (rel2_le R)).2 R⟩
      intro zw
      have qle : q z ≤ q w := by
        by_contra hc
        have := (lex_lt (v := ν) kp (tk w) (tk z)).2 (Or.inl (lt_of_not_ge hc))
        rw [ez, ew] at this; exact this.not_ge zw
      rcases qle.lt_or_eq with qlt | qeq
      · rcases eq_zero_or_pos (t z) with t0 | tp
        · exact baseRel z hz w hw t0 (Or.inl qlt)
        · have nd : ¬ κ ∣ z := by
            rw [← ez]
            exact no_dvd_in_cell kp (κdvd _) (lt_add_of_pos_right _ tp) ((add_lt_add_iff_left _).2 (tk z))
          have up1 : z ≤ ν + κ * (q z + 1) :=
            calc z = ν + κ * q z + t z := ez.symm
              _ ≤ ν + κ * q z + κ := (add_le_add_iff_left _).2 (tk z).le
              _ = ν + κ * (q z + 1) := by rw [mul_add_one, add_assoc]
          have up2 : ν + κ * (q z + 1) ≤ w := by
            rw [← ew]
            exact ((add_le_add_iff_left ν).2 (mul_le_mul_right (Order.add_one_le_of_lt qlt) κ)).trans le_self_add
          exact ⟨fun R => (nd (C.dvd1 (κdvd _) (relative_first_between up1 up2 R))).elim,
            fun R => (nd (C.dvd1 (κdvd _) (relative_first_between up1 up2 (rel2_le_rel1 R)))).elim⟩
      · have cc : c' z = c' w := (c_eq_iff z w hz hw).2 qeq
        have tle : t z ≤ t w := by
          have zw' := zw; rw [← ez, ← ew, qeq] at zw'; exact (add_le_add_iff_left _).1 zw'
        rcases tle.lt_or_eq with tlt | teq
        · rcases eq_zero_or_pos (t z) with t0 | tp
          · exact baseRel z hz w hw t0 (Or.inr ⟨qeq, t0 ▸ tlt⟩)
          · have sh := C.T.shift (ν + κ * q z) (κdvd _) (t z) (t w) tp tlt.le (tk w).le
            have sh' := C.T.shift (ν + κ * c' z) (κdvd _) (t z) (t w) tp tlt.le (tk w).le
            have hw' : ν + κ * q z + t w = w := by rw [qeq]; exact ew
            rw [← cc]
            refine ⟨fun R => ?_, fun R => ?_⟩
            · rw [← ez, ← hw'] at R; exact sh'.1.2 (sh.1.1 R)
            · rw [← ez, ← hw'] at R; exact sh'.2.2 (sh.2.1 R)
        · rw [cc, teq]; exact ⟨fun _ => rel1_refl _ _, fun _ => rel2_refl _ _⟩
    have mono : StrictMonoOn Hm (↑(XT ∪ YT) : Set O) := by
      intro z hz w hw zw
      have hz' : z ∈ F := hz; have hw' : w ∈ F := hw
      rcases lt_or_ge w ν with wν | νw
      · rw [Hlow z (zw.trans wν), Hlow w wν]; exact zw
      rcases lt_or_ge z ν with zν | νz
      · rw [Hlow z zν]; exact zν.trans_le (HνS w νw)
      have hzb := Fbm z hz' νz; have hwb := Fbm w hw' νw
      rw [Hhigh z νz, Hhigh w νw]
      rcases (rlow_mono p hk ap νz zw.le).lt_or_eq with llt | leq
      · have := hmono (lowS z hzb) (lowS w hwb) llt
        rw [hlow z hzb, hlow w hwb] at this; exact lex_chart_lt C (tk z) (tk w) this
      · have qq : q z = q w := (lowcoords z).1.symm.trans (by rw [show low z = low w from leq]; exact (lowcoords w).1)
        have cc : c' z = c' w := (c_eq_iff z w hzb hwb).2 qq
        have tt : t z < t w := by
          have zw' := zw; rw [← split z νz, ← split w νw, qq] at zw'; exact (add_lt_add_iff_left _).1 zw'
        rw [cc]; exact (add_lt_add_iff_left _).2 tt
    have fop : ∀ z ∈ (↑(XT ∪ YT) : Set O), ∀ w ∈ (↑(XT ∪ YT) : Set O), ∀ i < ρ,
        fOp ρ i z = w ↔ fOp ρ i (Hm z) = Hm w := by
      intro z hz w hw i ip
      have hz' : z ∈ F := hz; have hw' : w ∈ F := hw
      have above (x : O) (νx : ν ≤ x) : ν ≤ fOp ρ i x := by
        rw [← Ordinal.add_sub_cancel_of_le νx, relative_fOp_shift_grid p ρν]; exact le_self_add
      rcases lt_or_ge z ν with zν | νz <;> rcases lt_or_ge w ν with wν | νw
      · rw [Hlow z zν, Hlow w wν]
      · rw [Hlow z zν]
        have Lz := relative_fOp_below_grid p ρν ip zν
        exact iff_of_false (Lz.trans_le νw).ne (Lz.trans_le (HνS w νw)).ne
      · rw [Hlow w wν]
        exact iff_of_false (wν.trans_le (above z νz)).ne' (wν.trans_le (above _ (HνS z νz))).ne'
      · have hzb := Fbm z hz' νz; have hwb := Fbm w hw' νw
        rw [Hhigh z νz, Hhigh w νw]
        have ρκq (x : O) : ρ ∣ ν + κ * x := dvd_trans C.rk (κdvd x)
        have fz : fOp ρ i z = ν + κ * q z + fOp ρ i (t z) := by
          conv_lhs => rw [← split z νz]; exact relative_fOp_shift_grid p (ρκq _) i _
        have fH : fOp ρ i (ν + κ * c' z + t z) = ν + κ * c' z + fOp ρ i (t z) :=
          relative_fOp_shift_grid p (ρκq _) i _
        have ftk : fOp ρ i (t z) < κ := relative_fOp_below_grid p C.rk ip (tk z)
        rw [fz, fH]
        constructor
        · intro e; obtain ⟨qq, tt⟩ := lex_eq ftk (tk w) (e.trans (split w νw).symm)
          rw [(c_eq_iff z w hzb hwb).2 qq, tt]
        · intro e; obtain ⟨cc, tt⟩ := lex_eq ftk (tk w) e
          rw [(c_eq_iff z w hzb hwb).1 cc, tt]; exact split w νw
    have rels : ∀ z ∈ (↑(XT ∪ YT) : Set O), ∀ w ∈ (↑(XT ∪ YT) : Set O),
        (rel1 ρ z w → rel1 ρ (Hm z) (Hm w)) ∧ (rel2 ρ z w → rel2 ρ (Hm z) (Hm w)) := by
      intro z hz w hw
      have hz' : z ∈ F := hz; have hw' : w ∈ F := hw
      rcases lt_or_ge z ν with zν | νz
      · rw [Hlow z zν]
        rcases lt_or_ge w ν with wν | νw
        · rw [Hlow w wν]; exact ⟨id, id⟩
        · refine ⟨fun R => relative_first_between (zν.le.trans (HνS w νw)) (Hle w hw') R, fun R => ?_⟩
          rcases le_or_gt w (relLh2 ρ ν) with wM | Mw
          · exact (no_rel2_into_reach_of_min2 p S.min2 zν
              (S.reach w νw (wM.trans (nuVal_le_lh2_le_L p B le_rfl).2.1)) R).elim
          · exact (noRel2Across_lh2 p B le_rfl z (zν.le.trans (nuVal_le_lh2_le_L p B le_rfl).1) w Mw R).elim
      · rcases lt_or_ge w ν with wν | νw
        · exact ⟨fun R => absurd ((rel1_le R).trans_lt wν) (not_lt.2 νz),
            fun R => absurd ((rel2_le R).trans_lt wν) (not_lt.2 νz)⟩
        · rw [Hhigh z νz, Hhigh w νw]; exact blockrel z (Fbm z hz' νz) w (Fbm w hw' νw)
    have fixX : ∀ x ∈ XT, Hm x = x := by
      intro x hx
      rcases lt_or_ge x ν with xν | νx
      · exact Hlow x xν
      have hz : x ∈ Fb := Fbm x (Finset.mem_union_left _ hx) νx
      have flx : h (fl x) = fl x := hfix _ (flS x hz) ((fl_le x).trans_lt (lowa x νx (xa x hx)))
      have cq : c' x = q x := by change h (fl x) / α = q x; rw [flx]; exact (flcoords x).1
      rw [Hhigh x νx, cq, split x νx]
    refine ⟨Hm, ⟨⟨cl, ⟨mono, fop⟩, rels⟩, fixX⟩, ?_, fun y hy => Hm_lt_la y (Finset.mem_union_right _ hy),
      fun _ _ => trivial⟩
    intro x hx y hy
    have νy : ν ≤ y := (rchart_base_le a).trans (yb y hy).1
    have hzy := Fbm y (Finset.mem_union_right _ hy) νy
    rcases lt_or_ge x ν with xν | νx
    · exact xν.trans_le (HνS y νy)
    · have hzx := Fbm x (Finset.mem_union_left _ hx) νx
      have s1 : low x < h (low y) :=
        hxy (low x) (Finset.mem_filter.mpr ⟨lowS x hzx, lowa x νx (xa x hx)⟩) (low y)
          (Finset.mem_filter.mpr ⟨lowS y hzy, alow y νy (yb y hy).1⟩)
      rw [hlow y hzy] at s1; rw [Hhigh y νy]; conv_lhs => rw [← split x νx]
      exact lex_chart_lt C (tk x) (tk y) s1
  have rκ : rel1 ρ κ (l a) := relative_first_between (hν.1.1.trans (rchart_base_le a)) aL B.lh.1
  exact Llt.not_ge (B.lh.2 (relative_first_trans p rκ rρ))

theorem relTerminal_chart_bounds_relative_component {ρ α L a b : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (B : RelBlockLaws ρ (relKappa ρ α) L) (a0 : 0 < a)
    (ha : a ≤ rlow ρ α (relNuVal ρ (relKappa ρ α) L (relMuVal ρ (relKappa ρ α) L)) L)
    (r : rel1 α a b) :
    b ≤ rlow ρ α (relNuVal ρ (relKappa ρ α) L (relMuVal ρ (relKappa ρ α) L)) L := by
  by_contra! big
  exact relTerminal_chart_no_row_one_exit C W B a0 ha
    (relative_first_between (ha.trans le_self_add) (Order.add_one_le_of_lt big) r)

/-- **Direction A**: if `nextEps α ≤ μ`, then the terminal block `[ν_μ, relLh2 ρ ν_μ]` hosts
the chart image of `α⁺ · ω <₂ α⁺ · (ω + 1)`, giving a proper relative 3-chain
`ν_μ <₂ rchart (α⁺ · ω) <₂ rchart (α⁺ · (ω + 1))` inside `[κ, L]`. -/
theorem relTerminal_host_of_next_le_mu {ρ α L : O} (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L) (ep : (ω : O) ^ α = α)
    (hκlim : Order.IsSuccLimit (relKappa ρ α))
    (hdouble : relKappa ρ α + relKappa ρ α ≤ L)
    (big : nextEps α ≤ relMuVal ρ (relKappa ρ α) L) :
    let κ := relKappa ρ α
    let μ := relMuVal ρ κ L
    let ν := relNuVal ρ κ L μ
    let t₁ := rchart ρ α ν (nextEps α * ω)
    let t₂ := rchart ρ α ν (nextEps α * (ω + 1))
    ν < t₁ ∧ t₁ < t₂ ∧ t₂ ≤ relLh2 ρ ν ∧ rel2 ρ ν t₁ ∧ rel2 ρ t₁ t₂ := by
  let κ := relKappa ρ α
  have p := C.p
  have kp : 0 < κ := kappa_pos C.hk C.ap
  let μ := relMuVal ρ κ L
  let ν := relNuVal ρ κ L μ
  have E := nextEps_isEps α
  have Lp := nextEps_pos α
  have hμ := relMuVal_addIndecomp p B hdouble
  have ind : IsPrincipal (· + ·) μ := fun x y xμ yμ =>
    ((add_lt_add_iff_left x).2 yμ).trans_eq (hμ.2 x xμ)
  obtain ⟨η, hη⟩ := ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 ind).resolve_left hμ.1.ne'
  have hη' : (ω : O) ^ η = μ := hη
  have Lη : nextEps α ≤ η := (le_opow_exp_iff E).1 (hη'.symm ▸ big)
  -- `q γ := relNuWidth (ω^γ) / κ` is strictly increasing on `γ < η`, so `γ ≤ q γ`
  let q (γ : O) : O := relNuWidth ρ κ L ((ω : O) ^ γ) / κ
  have q_mul (γ : O) (g : γ < η) : κ * q γ = relNuWidth ρ κ L ((ω : O) ^ γ) := by
    have nt : (ω : O) ^ γ < μ := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 g).trans_eq hη
    obtain ⟨j, hj⟩ := relNuWidth_grid p B nt
    show κ * (relNuWidth ρ κ L ((ω : O) ^ γ) / κ) = _
    rw [hj, Ordinal.mul_div_cancel _ kp.ne']
  have q_strict (γ₁ γ₂ : O) (h12 : γ₁ < γ₂) (h2 : γ₂ < η) : q γ₁ < q γ₂ := by
    have nt2 : (ω : O) ^ γ₂ < μ := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h2).trans_eq hη
    have lt := relNuWidth_strict_power_nonterminal C W B hκlim h12 nt2
    rw [← q_mul γ₁ (h12.trans h2), ← q_mul γ₂ h2] at lt
    exact (mul_lt_mul_iff_right₀ kp).1 lt
  have le_q : ∀ γ < η, γ ≤ q γ := by
    intro γ
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro g
      apply le_of_forall_lt
      intro δ δγ
      exact (ih δ δγ (δγ.trans g)).trans_lt (q_strict δ γ δγ g)
  have hν_add_le : ν + κ * nextEps α ≤ L := by
    have lim := eps_limit E Lp
    have eq : ν + κ * nextEps α = ⨆ γ : Set.Iio (nextEps α), (ν + κ * γ.1) := by
      apply le_antisymm
      · apply le_of_forall_lt
        intro z hz
        rcases lt_or_ge z ν with zν | νz
        · exact (zν.trans_le le_self_add).trans_le
            (Ordinal.le_iSup (fun γ : Set.Iio (nextEps α) => ν + κ * γ.1) ⟨0, Lp⟩)
        · have h1 : z - ν < κ * nextEps α :=
            (add_lt_add_iff_left ν).1 ((Ordinal.add_sub_cancel_of_le νz).trans_lt hz)
          have hq : (z - ν) / κ < nextEps α := by
            by_contra h
            have := (mul_le_mul_right (not_lt.1 h) κ).trans (Ordinal.mul_div_le (z - ν) κ)
            exact h1.not_ge this
          have hq1 : (z - ν) / κ + 1 < nextEps α := lim.add_one_lt hq
          have hz' : z < ν + κ * ((z - ν) / κ + 1) := by
            rw [mul_add_one]
            calc z = ν + (z - ν) := (Ordinal.add_sub_cancel_of_le νz).symm
              _ = ν + (κ * ((z - ν) / κ) + (z - ν) % κ) := by rw [Ordinal.div_add_mod]
              _ < ν + (κ * ((z - ν) / κ) + κ) :=
                (add_lt_add_iff_left ν).2 ((add_lt_add_iff_left _).2 (Ordinal.mod_lt _ kp.ne'))
          exact hz'.trans_le (Ordinal.le_iSup (fun γ : Set.Iio (nextEps α) => ν + κ * γ.1) ⟨_, hq1⟩)
      · exact Ordinal.iSup_le fun γ => (add_le_add_iff_left ν).2 (mul_le_mul_right γ.2.le κ)
    rw [eq]
    refine Ordinal.iSup_le fun γ => ?_
    have gη : γ.1 < η := γ.2.trans_le Lη
    have nt : (ω : O) ^ γ.1 < μ := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 gη).trans_eq hη
    calc ν + κ * γ.1 ≤ ν + κ * q γ.1 := (add_le_add_iff_left ν).2 (mul_le_mul_right (le_q γ.1 gη) κ)
      _ = ν + relNuWidth ρ κ L ((ω : O) ^ γ.1) := by rw [q_mul γ.1 gη]
      _ ≤ L := relNuWidth_strict_power_terminal C W B hdouble nt
  -- Convert `ν + κ * nextEps α ≤ L` into `nextEps α ≤ rlow ρ α ν L`
  have hL_eq : nextEps α = α * nextEps α := (mul_absorb ep E (lt_nextEps α)).symm
  have hνL := (nuVal_mem_nuSet p B le_rfl).1.2
  have hch_L : rchart ρ α ν (nextEps α) = ν + κ * nextEps α := by
    conv_lhs => rw [hL_eq, ← add_zero (α * nextEps α)]
    rw [rchart_mul_add _ C.ap, relKappa_zero, add_zero]
  have L_le_c : nextEps α ≤ rlow ρ α ν L :=
    (rchart_le_iff p C.hk C.ap hνL).1 (hch_L.trans_le hν_add_le)
  have FP := firstRelativePair_eps ep
  have top_le_c : nextEps α * (ω + 1) ≤ rlow ρ α ν L :=
    relTerminal_chart_bounds_relative_component C W B Lp L_le_c FP.reach_top
  have top_le_L : rchart ρ α ν (nextEps α * (ω + 1)) ≤ L :=
    (rchart_le_iff p C.hk C.ap hνL).2 top_le_c
  -- `rchart (α⁺ * (ω + 1))` is a multiple of `κ` in `[ν, L]`, hence `≤ relLh2 ρ ν`
  have htop_eq : nextEps α * (ω + 1) = α * (nextEps α * (ω + 1)) := by
    rw [← mul_assoc, mul_absorb ep E (lt_nextEps α)]
  have hch_top : rchart ρ α ν (nextEps α * (ω + 1)) = ν + κ * (nextEps α * (ω + 1)) := by
    conv_lhs => rw [htop_eq, ← add_zero (α * (nextEps α * (ω + 1)))]
    rw [rchart_mul_add _ C.ap, relKappa_zero, add_zero]
  have hdvd_top : κ ∣ rchart ρ α ν (nextEps α * (ω + 1)) := by
    rw [hch_top]; exact mul_dvd_of (nuVal_mem_nuSet p B le_rfl).2.1
  have htop_lh2 : rchart ρ α ν (nextEps α * (ω + 1)) ≤ relLh2 ρ ν := by
    obtain ⟨qM, hqM⟩ := (nuVal_le_lh2_le_L p B le_rfl).2.2
    have hlt := top_le_L.trans_lt (L_lt_lh2_muVal_add_kappa p B)
    rw [hqM] at hlt ⊢
    exact le_mul_of_dvd_lt_add hdvd_top hlt
  -- Same for `t₁ = rchart (α⁺ * ω)`
  have hmid_eq : nextEps α * ω = α * (nextEps α * ω) := by
    rw [← mul_assoc, mul_absorb ep E (lt_nextEps α)]
  have hch_mid : rchart ρ α ν (nextEps α * ω) = ν + κ * (nextEps α * ω) := by
    conv_lhs => rw [hmid_eq, ← add_zero (α * (nextEps α * ω))]
    rw [rchart_mul_add _ C.ap, relKappa_zero, add_zero]
  have hdvd_mid : κ ∣ rchart ρ α ν (nextEps α * ω) := by
    rw [hch_mid]; exact mul_dvd_of (nuVal_mem_nuSet p B le_rfl).2.1
  have lm := rchart_strictMono (ν := ν) C.hk C.ap
  have h01 : (0 : O) < nextEps α * ω := mul_pos Lp Ordinal.omega0_pos
  have h12 : nextEps α * ω < nextEps α * (ω + 1) := by
    rw [mul_add_one]; exact lt_add_of_pos_right _ Lp
  have ht1_lt : ν < rchart ρ α ν (nextEps α * ω) := by
    calc ν = rchart ρ α ν 0 := (rchart_zero' C.ap).symm
      _ < rchart ρ α ν (nextEps α * ω) := lm h01
  have ht12 : rchart ρ α ν (nextEps α * ω) < rchart ρ α ν (nextEps α * (ω + 1)) := lm h12
  have h2_ν_t1 : rel2 ρ ν (rchart ρ α ν (nextEps α * ω)) :=
    (rel2_nuVal_iff_mem_blockJ_dvd p B le_rfl).2
      ⟨⟨ht1_lt.le, ht12.le.trans htop_lh2⟩, hdvd_mid⟩
  have h2_t1_t2 : rel2 ρ (rchart ρ α ν (nextEps α * ω)) (rchart ρ α ν (nextEps α * (ω + 1))) :=
    (chart_order_reduction C W (skeleton_block_start p B le_rfl) h01 htop_lh2).2.1 FP.pair
  exact ⟨ht1_lt, ht12, htop_lh2, h2_ν_t1, h2_t1_t2⟩

/-! ### 5. Unified power-wall stopper and Direction B (`μ < α⁺` ⇒ terminal chart `< α⁺`, `L < α⁺`) -/

noncomputable def relPowerWidthIdx (ρ κ L γ : O) : O :=
  relNuWidth ρ κ L ((ω : O) ^ γ) / κ

noncomputable def relPowerCap (ρ α L γ : O) : O :=
  α * relPowerWidthIdx ρ (relKappa ρ α) L γ

theorem relPowerWidthIdx_mul {ρ κ L γ : O} (p : 0 < ρ) (B : RelBlockLaws ρ κ L)
    (h : (ω : O) ^ γ < relMuVal ρ κ L) :
    κ * relPowerWidthIdx ρ κ L γ = relNuWidth ρ κ L ((ω : O) ^ γ) := by
  obtain ⟨j, hj⟩ := relNuWidth_grid p B h
  unfold relPowerWidthIdx
  rw [hj, Ordinal.mul_div_cancel _ B.pos.ne']

theorem relPowerCap_zero {ρ α L : O} (C : ChartHyp ρ α) (B : RelBlockLaws ρ (relKappa ρ α) L)
    (h1 : (1 : O) < relMuVal ρ (relKappa ρ α) L) :
    relPowerCap ρ α L 0 = α := by
  unfold relPowerCap relPowerWidthIdx
  rw [Ordinal.opow_zero, relNuWidth_one C.p B h1,
    Ordinal.div_self (kappa_pos C.hk C.ap).ne', mul_one]

/-- Last power of `ω` in any positive ordinal `ξ > 0`: `∃ σ γ, ξ = σ + ω^γ ∧ ω^γ ≤ ξ`. -/
private theorem exists_last_power (ξ : O) (hξ : 0 < ξ) :
    ∃ σ γ : O, ξ = σ + (ω : O) ^ γ ∧ (ω : O) ^ γ ≤ ξ := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    let e := Ordinal.log ω ξ
    have he_le : (ω : O) ^ e ≤ ξ := Ordinal.opow_log_le_self ω hξ.ne'
    let r := ξ - (ω : O) ^ e
    have eq : (ω : O) ^ e + r = ξ := Ordinal.add_sub_cancel_of_le he_le
    rcases eq_zero_or_pos r with hr0 | hrp
    · exact ⟨0, e, by rw [zero_add, ← eq, hr0, add_zero], he_le⟩
    · have r_lt : r < ξ := by
        by_contra hge
        have hle : ξ ≤ r := not_lt.1 hge
        have h1 : (ω : O) ^ e + ξ ≤ ξ := ((add_le_add_iff_left _).2 hle).trans_eq eq
        have h2 : ξ < (ω : O) ^ (e + 1) := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 ξ
        -- Actually `r < ξ` directly because `ξ = ω^e + r` and `r < ξ` iff `ω^e + r`... wait:
        -- since `e = log ω ξ`, `ξ = ω^e * c + r'` with `0 < c < ω` and `r' < ω^e`.
        -- If `r = ξ`, then `ω^e + ξ = ξ`, so `ω^(e+1) ≤ ξ`, contradicting `lt_opow_succ_log_self`!
        have h3 : (ω : O) ^ e * ω ≤ ξ := by
          have hstep : ∀ n : ℕ, (ω : O) ^ e * (n : O) ≤ ξ := by
            intro n
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [Nat.cast_succ, mul_add_one]
              -- Wait: `ω^e + ξ = ξ`, so `ω^e * n + ω^e`? Use `ω^e + (ω^e * n) = ω^e * (n + 1)`!
              calc (ω : O) ^ e * (n : O) + (ω : O) ^ e
                  = (ω : O) ^ e + (ω : O) ^ e * (n : O) := by
                    rw [← mul_one_add, ← mul_add_one]
                    congr 1
                    rw [← Nat.cast_one, ← Nat.cast_add, add_comm, Nat.cast_add, Nat.cast_one]
                _ ≤ (ω : O) ^ e + ξ := (add_le_add_iff_left _).2 ihn
                _ ≤ ξ := h1
          have eq_sup : (ω : O) ^ e * ω = ⨆ n : ℕ, (ω : O) ^ e * (n : O) := by
            apply le_antisymm
            · apply le_of_forall_lt
              intro z hz
              have hq : z / (ω : O) ^ e < ω := by
                by_contra h
                exact hz.not_ge ((mul_le_mul_right (not_lt.1 h) _).trans (Ordinal.mul_div_le z _))
              obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hq
              have hz' : z < (ω : O) ^ e * ((n + 1 : ℕ) : O) := by
                rw [Nat.cast_succ, mul_add_one]
                calc z = (ω : O) ^ e * (z / (ω : O) ^ e) + z % (ω : O) ^ e := (Ordinal.div_add_mod _ _).symm
                  _ = (ω : O) ^ e * (n : O) + z % (ω : O) ^ e := by rw [hn]
                  _ < (ω : O) ^ e * (n : O) + (ω : O) ^ e :=
                    (add_lt_add_iff_left _).2 (Ordinal.mod_lt _ (Ordinal.opow_pos _ Ordinal.omega0_pos).ne')
              exact hz'.trans_le (Ordinal.le_iSup (fun n : ℕ => (ω : O) ^ e * (n : O)) (n + 1))
            · exact Ordinal.iSup_le fun n => mul_le_mul_right (Ordinal.natCast_lt_omega0 n).le _
          rw [eq_sup]; exact Ordinal.iSup_le hstep
        rw [← Ordinal.opow_add_one] at h3
        exact h2.not_ge h3
      obtain ⟨σ, γ, hσ, hγ⟩ := ih r r_lt hrp
      exact ⟨(ω : O) ^ e + σ, γ, by rw [← eq, hσ, add_assoc], hγ.trans r_lt.le⟩
where
  Ordinal.add_nat_comm (n m : ℕ) : (n : O) + (m : O) = (m : O) + (n : O) := by
    norm_cast; exact Nat.add_comm n m

/-- Cross-block projection: a `ρ`-covering `g` of a `RelLocalRigid` set `Z` (on block `q`) into
an earlier block `relBlockJBar ρ κ L ζ` projects to an `α`-covering `h` of `S` with
`rchart ρ α (ν_ζ) (h x) ≤ g (rchart ρ α (ν_q) x)`. -/
private theorem project_relative_cover_cross_block {ρ α L q ζ : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (B : RelBlockLaws ρ (relKappa ρ α) L)
    (qμ : q ≤ relMuVal ρ (relKappa ρ α) L) (ζμ : ζ ≤ relMuVal ρ (relKappa ρ α) L)
    {S Z : Finset O} (Scl : IsRhoClosed α (↑S : Set O))
    (F : RelLocalRigid ρ (relNuVal ρ (relKappa ρ α) L q) (relKappa ρ α) Z
      (S.image (rchart ρ α (relNuVal ρ (relKappa ρ α) L q))))
    (ZZ : ∀ z ∈ Z, z ∈ relBlockJBar ρ (relKappa ρ α) L q)
    {g : O → O} (G : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Z : Set O) g)
    (gv_dvd : relKappa ρ α ∣ g (relNuVal ρ (relKappa ρ α) L q))
    (gIn : ∀ z ∈ Z, g z ∈ relBlockJBar ρ (relKappa ρ α) L ζ) :
    let v := relNuVal ρ (relKappa ρ α) L q
    let u := relNuVal ρ (relKappa ρ α) L ζ
    let h : O → O := fun x => α * slot u (relKappa ρ α) (g (rchart ρ α v (rhoPin α x))) + x % α
    IsRhoCovering α (rel1 α) (rel2 α) (↑S : Set O) h ∧
      ∀ x ∈ S, rchart ρ α u (h x) ≤ g (rchart ρ α v x) := by
  let κ := relKappa ρ α
  have p := C.p
  have ap := C.ap
  have kp : 0 < κ := kappa_pos C.hk ap
  let v := relNuVal ρ κ L q
  let u := relNuVal ρ κ L ζ
  let lv := rchart ρ α v
  let lu := rchart ρ α u
  have lvm : StrictMono lv := rchart_strictMono C.hk ap
  have lum : StrictMono lu := rchart_strictMono C.hk ap
  have hv := nuVal_mem_nuSet p B qμ
  have hu := nuVal_mem_nuSet p B ζμ
  let s : O → O := fun x => slot u κ (g (lv (rhoPin α x)))
  let h : O → O := fun x => α * s x + x % α
  have put (x : O) (xm : x ∈ S) : lv x ∈ Z := F.contain (Finset.mem_image_of_mem _ xm)
  have pp (x : O) (xm : x ∈ S) : lv (rhoPin α x) ∈ Z := put _ (rhoPin_mem ap Scl xm)
  have bar_lo {ξ z : O} (hz : z ∈ relBlockJBar ρ κ L ξ) : relNuVal ρ κ L ξ ≤ z := by
    unfold relBlockJBar at hz; split_ifs at hz <;> exact hz.1
  have dZ (z : O) (zm : z ∈ Z) (dz : κ ∣ z) : κ ∣ g z := by
    have R := (bar_block_start p B qμ (ZZ z zm)).second z (bar_lo (ZZ z zm)) le_rfl dz
    have out := (G.2.2 _ F.base _ zm).2 R
    exact dvd2_of_noAcross kp C.T gv_dvd out
  have dv (x : O) (xm : x ∈ S) : κ ∣ g (lv (rhoPin α x)) := by
    apply dZ _ (pp x xm)
    change κ ∣ rchart ρ α v (rhoPin α x)
    rw [rchart_pin C]; exact pin_dvd hv.2.1
  have recov (x : O) (xm : x ∈ S) : u + κ * s x = g (lv (rhoPin α x)) := by
    obtain ⟨j, eq⟩ := on_grid kp hu.2.1 (dv x xm) (bar_lo (gIn _ (pp x xm)))
    have e : s x = j := by simpa only [s, eq, slot, add_zero] using (cell_coords (v := u) (q := j) kp).1
    rw [e, ← eq]
  have chart (x : O) (xm : x ∈ S) : lu (h x) = g (lv (rhoPin α x)) + relKappa ρ (x % α) := by
    change rchart ρ α u (α * s x + x % α) = _
    rw [rchart_mul_add _ (mod_lt' ap x), recov x xm]
  have bound (x : O) (xm : x ∈ S) : lu (h x) ≤ g (lv x) := by
    have D : ∀ z ∈ S.image lv, κ ∣ g (pin v κ z) :=
      fun z zm => dZ _ (F.pin_in _ zm) (pin_dvd hv.2.1)
    have e := F.fixedIndex g G D _ (Finset.mem_image_of_mem lv xm)
    have m := (cell_coords (v := v) (q := x / α) (small_kappa C.hk (mod_lt' ap x))).2
    have er : DotWilkenHeight.rem v κ (lv x) = relKappa ρ (x % α) := m
    rw [er, ridx_relKappa p (hasRelKappa_of_lt C.hk (mod_lt' ap x)), ← rchart_pin C] at e
    rw [chart x xm]
    exact e
  have mono : StrictMonoOn h (↑S : Set O) := by
    intro x xm y ym xy
    have E : x / α < y / α ∨ (x / α = y / α ∧ x % α < y % α) :=
      (lex_lt (v := 0) (q := x / α) (q' := y / α) ap (mod_lt' ap x) (mod_lt' ap y)).1
        (by simpa only [zero_add, Ordinal.div_add_mod] using xy)
    have O : s x < s y ∨ (s x = s y ∧ x % α < y % α) := by
      rcases E with lt | ⟨eq, lt⟩
      · have P : rhoPin α x < rhoPin α y := (mul_lt_mul_iff_right₀ ap).2 lt
        have e := G.2.1.1 (pp x xm) (pp y ym) (lvm P)
        rw [← recov x xm, ← recov y ym] at e
        exact .inl ((grid_mono kp u).lt_iff_lt.1 e)
      · exact .inr ⟨by simp only [s, rhoPin, eq], lt⟩
    change α * s x + x % α < α * s y + y % α
    simpa only [zero_add] using (lex_lt (v := 0) ap (mod_lt' ap x) (mod_lt' ap y)).2 O
  have Hemb : IsRhoEmb α (↑S : Set O) h := by
    apply lemma_2_4_3_imp_1 ap Scl mono
    apply lemma_2_4_2_imp_3 ap Scl
    intro x r d ra hr
    obtain ⟨j, rfl⟩ := d
    have c := rhoPin_coords (q := j) ra
    have c0 := rhoPin_coords (q := j) ap
    simp only [add_zero] at c0
    dsimp only [h, s]
    simp only [c.1, c.2, c0.1, c0.2, add_zero, dvd_mul_right, and_self]
  have rootAct (x : O) (xm : x ∈ S) (d : α ∣ x) : lu (h x) = g (lv x) := by
    rw [chart x xm, rhoPin_eq_of_dvd ap d, Ordinal.mod_eq_zero_of_dvd d, relKappa_zero, add_zero]
  have hp (x : O) (xm : x ∈ S) (xp : 0 < x) (d : α ∣ x) : 0 < h x := by
    have m0 : v < lv x := (rchart_zero' ap).symm.trans_lt (lvm xp)
    have bnd : g v < g (lv x) := G.2.1.1 F.base (put x xm) m0
    have u_lt : u < lu (h x) := (bar_lo (gIn v F.base)).trans_lt (bnd.trans_eq (rootAct x xm d).symm)
    exact lum.lt_iff_lt.1 ((rchart_zero' ap).trans_lt u_lt)
  refine ⟨⟨Scl, Hemb, ?_⟩, bound⟩
  intro x xm y ym
  constructor
  · intro r
    rcases (rel1_le r).lt_or_eq with xy | rfl
    · have xd := proper_rel1_dvd ap xy r
      have xp := strict_rel1_pos ap xy r
      have r_v := (chart_order_reduction_bar C W B qμ xp (ZZ _ (put y ym))).1.1 r
      have r_g := (G.2.2 _ (put x xm) _ (put y ym)).1 r_v
      rw [← rootAct x xm xd] at r_g
      have r_u := relative_first_between (lum.monotone (mono xm ym xy).le) (bound y ym) r_g
      exact (chart_order_reduction_bar C W B ζμ (hp x xm xp xd)
        (bar_down (gIn _ (put y ym)) (rchart_base_le _) (bound y ym))).1.2 r_u
    · exact rel1_refl α _
  · intro r
    rcases (rel2_le r).lt_or_eq with xy | rfl
    · have xd := proper_rel1_dvd ap xy (rel2_le_rel1 r)
      have yd := strict_rel2_target_dvd ap xy r
      have xp := strict_rel1_pos ap xy (rel2_le_rel1 r)
      have r_v := (chart_order_reduction_bar C W B qμ xp (ZZ _ (put y ym))).2.1 r
      have r_g := (G.2.2 _ (put x xm) _ (put y ym)).2 r_v
      rw [← rootAct x xm xd, ← rootAct y ym yd] at r_g
      exact (chart_order_reduction_bar C W B ζμ (hp x xm xp xd)
        (by change lu (h y) ∈ _; rw [rootAct y ym yd]; exact gIn _ (put y ym))).2.2 r_g
    · exact rel2_refl α _

/-- **Unified power-wall stopper**: for `η > 0` with `ω^η ≤ μ`, if `c` is a witnessed `rel1 α`-wall
with `relPowerCap δ ≤ c` for all `δ < η`, then `¬ rel2 ρ ν_{ω^η} (ν_{ω^η} + κ * (c / α + 1))`. -/
theorem rel_power_wall_stops_block {ρ α L η c : O} (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L) (ηp : 0 < η)
    (hη : (ω : O) ^ η ≤ relMuVal ρ (relKappa ρ α) L)
    (wit : RelWitnessed α c)
    (dom : ∀ δ < η, relPowerCap ρ α L δ ≤ c) :
    ¬ rel2 ρ (relNuVal ρ (relKappa ρ α) L ((ω : O) ^ η))
      (relNuVal ρ (relKappa ρ α) L ((ω : O) ^ η) + relKappa ρ α * (c / α + 1)) := by
  let κ := relKappa ρ α
  have p := C.p
  have ap := C.ap
  have kp : 0 < κ := kappa_pos C.hk ap
  let q := (ω : O) ^ η
  let v := relNuVal ρ κ L q
  let lv := rchart ρ α v
  have lvm : StrictMono lv := rchart_strictMono C.hk ap
  have hv := nuVal_mem_nuSet p B hη
  have h1q : (1 : O) < q :=
    (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 ηp |>.trans_eq' (Ordinal.opow_zero _)
  have h1μ : (1 : O) < relMuVal ρ κ L := h1q.trans_le hη
  have h1v : relNuVal ρ κ L 1 < v := (nuVal_lt_nuVal_iff p B h1μ.le hη).2 h1q
  intro r2
  obtain ⟨S, Scl, cS, Sle, Shard⟩ := wit
  let b := α * (c / α + 1)
  have cb : c < b := by
    calc c = α * (c / α) + c % α := (Ordinal.div_add_mod c α).symm
      _ < α * (c / α) + α := (add_lt_add_iff_left _).2 (Ordinal.mod_lt c ap.ne')
      _ = b := (mul_add_one α (c / α)).symm
  have lb_eq : lv b = v + κ * (c / α + 1) := by
    change rchart ρ α v (α * (c / α + 1)) = _
    rw [← add_zero (α * (c / α + 1)), rchart_mul_add _ ap, relKappa_zero, add_zero]
  have v_lt_lb : v < lv b := by
    calc v = lv 0 := (rchart_zero' ap).symm
      _ < lv b := lvm (bot_le.trans_lt cb)
  obtain ⟨Z, F, ZB⟩ := relative_finite_local_completion C W hv.2.1 (X := S.image lv)
    (fun z zm => by
      obtain ⟨x, xm, rfl⟩ := Finset.mem_image.1 zm
      exact ⟨rchart_base_le x, lvm ((Sle x xm).trans_lt cb)⟩) v_lt_lb
  -- Pull `Z` below `v` with `rel2_spec.1 r2` and `X₀ = {ν_1}`
  have hν1 := nuVal_mem_nuSet p B h1μ.le
  have clX0 : IsRhoClosed ρ (↑({relNuVal ρ κ L 1} : Finset O) : Set O) := by
    simpa using single_closed p (dvd_trans C.rk hν1.2.1)
  obtain ⟨f, fC, fsep, fhi, flnk⟩ := (rel2_spec.1 r2).2.2 {relNuVal ρ κ L 1} Z
    (by simpa using h1v)
    (fun z zm => ⟨(ZB z zm).1, (ZB z zm).2.trans_eq lb_eq⟩)
    (by rw [Finset.coe_union]; exact lemma_2_2_4_union clX0 F.closed)
  have fCovZ : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Z : Set O) f :=
    restrict_cover fC.1 (by rw [Finset.coe_union]; exact Set.subset_union_right) F.closed
  have f1v : relNuVal ρ κ L 1 < f v := fsep _ (Finset.mem_singleton_self _) v F.base
  have fvv : f v < v := fhi v F.base
  have fv_dvd : κ ∣ f v := C.dvd1 hv.2.1 (flnk v F.base (rel2_le_rel1 r2))
  have fv_comp : f v ∈ Set.Icc κ L := ⟨hν1.1.1.trans f1v.le, fvv.le.trans hv.1.2⟩
  obtain ⟨ζ, ζμ, hfvJ⟩ := (mem_comp_iff_exists_blockJBar p B).1 fv_comp
  have bar_lo {ξ z : O} (hz : z ∈ relBlockJBar ρ κ L ξ) : relNuVal ρ κ L ξ ≤ z := by
    unfold relBlockJBar at hz; split_ifs at hz <;> exact hz.1
  have ζq : ζ < q := (nuVal_lt_nuVal_iff p B ζμ hη).1 ((bar_lo hfvJ).trans_lt fvv)
  have ζ0 : 0 < ζ := pos_iff_ne_zero.2 fun h => by
    subst h
    unfold relBlockJBar at hfvJ; rw [if_pos (zero_lt_one.trans h1μ)] at hfvJ
    exact f1v.not_ge (by simpa using hfvJ.2.le)
  have ζsμ : ζ + 1 ≤ relMuVal ρ κ L := (Order.add_one_le_of_lt ζq).trans hη
  let U := relNuVal ρ κ L (ζ + 1)
  have Uv : U ≤ v := (nuVal_le_nuVal_iff p B ζsμ hη).2 (Order.add_one_le_of_lt ζq)
  have hU := nuVal_mem_nuSet p B ζsμ
  have rUv : rel1 ρ U v := relative_first_between Uv hv.1.2 (B.reach hU.1.1 hU.1.2 hU.2.1 hU.2.2).1
  -- Pull `Z.image f` below `U` fixing everything `< U` (in particular `f v`)
  let Zf := Z.image f
  have Zf_cl : IsRhoClosed ρ (↑Zf : Set O) := by
    have eq : (↑Zf : Set O) = f '' (↑Z : Set O) := by simp [Zf]
    rw [eq]; exact lemma_2_9_3 p fCovZ
  let I := Zf.filter (· < U)
  let J := Zf.filter (U ≤ ·)
  have IJ : I ∪ J = Zf := splitFin Zf U
  obtain ⟨j, jC, _, jlt, -⟩ := (rel1_spec.1 rUv).2 I J
    (fun z hz => (Finset.mem_filter.1 hz).2)
    (fun z hz => by
      obtain ⟨zm, zu⟩ := Finset.mem_filter.1 hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 zm
      exact ⟨zu, fhi y hy⟩)
    (by rw [IJ]; exact Zf_cl)
  have jCov : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Zf : Set O) j := by rw [← IJ]; exact jC.1
  let g : O → O := j ∘ f
  have gCov : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Z : Set O) g :=
    lemma_2_9_1 fCovZ (by simp [Zf]) jCov
  have fv_lt_U : f v < U := by unfold relBlockJBar at hfvJ; rw [if_pos (ζq.trans_le hη)] at hfvJ; exact hfvJ.2
  have jfv : j (f v) = f v := jC.2 (f v) (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f F.base, fv_lt_U⟩)
  have gIn : ∀ z ∈ Z, g z ∈ relBlockJBar ρ κ L ζ := by
    intro z zm
    unfold relBlockJBar; rw [if_pos (ζq.trans_le hη)]
    have lo : relNuVal ρ κ L ζ ≤ g z := by
      have h1 : f v ≤ f z := fCovZ.2.1.1.monotoneOn F.base zm (ZB z zm).1
      have h2 : j (f v) ≤ j (f z) :=
        jCov.2.1.1.monotoneOn (Finset.mem_image_of_mem f F.base) (Finset.mem_image_of_mem f zm) h1
      rw [jfv] at h2
      exact (bar_lo hfvJ).trans h2
    have hi : g z < U := by
      rcases lt_or_ge (f z) U with l | ge
      · change j (f z) < U
        rwa [jC.2 (f z) (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f zm, l⟩)]
      · exact jlt (f z) (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f zm, ge⟩)
    exact ⟨lo, hi⟩
  have ZZ_bar : ∀ z ∈ Z, z ∈ relBlockJBar ρ κ L q := by
    intro z zm
    have top_in : v + κ * (c / α + 1) ∈ relBlockJBar ρ κ L q :=
      blockJ_subset_blockJBar p B hη ((rel2_nuVal_iff_mem_blockJ_dvd p B hη).1 r2).1
    exact bar_down top_in (ZB z zm).1 ((ZB z zm).2.trans_eq lb_eq).le
  obtain ⟨Hcov, Hle⟩ := project_relative_cover_cross_block C W B hη ζμ Scl F ZZ_bar gCov
    (by change κ ∣ j (f v); rwa [jfv]) gIn
  -- Write `ζ = σ + ω^δ` with `δ < η`, so `U = ν_ζ + κ * relPowerWidthIdx δ = rchart ν_ζ (relPowerCap δ)`
  obtain ⟨σ, δ, hζ_eq, hδ_le⟩ := exists_last_power ζ ζ0
  have δη : δ < η := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 (hδ_le.trans_lt ζq)
  have hζ_lt_μ : ζ < relMuVal ρ κ L := ζq.trans_le hη
  have hδ_lt_μ : (ω : O) ^ δ < relMuVal ρ κ L := (hδ_le.trans_lt ζq).trans_le hη
  have U_eq : U = rchart ρ α (relNuVal ρ κ L ζ) (relPowerCap ρ α L δ) := by
    unfold relPowerCap
    rw [← add_zero (α * relPowerWidthIdx ρ κ L δ), rchart_mul_add _ ap, relKappa_zero, add_zero,
      relPowerWidthIdx_mul p B hδ_lt_μ, ← relNuWidth_shift_power p B (hζ_eq ▸ hζ_lt_μ),
      ← hζ_eq, relNuWidth_endpoint p B hζ_lt_μ]
  have hc_lt_U : rchart ρ α (relNuVal ρ κ L ζ)
      (α * slot (relNuVal ρ κ L ζ) κ (g (lv (rhoPin α c))) + c % α) < U := by
    have h1 := Hle c cS
    have h2 := gIn (lv c) (F.contain (Finset.mem_image_of_mem lv cS))
    unfold relBlockJBar at h2; rw [if_pos hζ_lt_μ] at h2
    exact h1.trans_lt h2.2
  rw [U_eq] at hc_lt_U
  have h_lt_c : α * slot (relNuVal ρ κ L ζ) κ (g (lv (rhoPin α c))) + c % α < c :=
    ((rchart_strictMono C.hk ap).lt_iff_lt.1 hc_lt_U).trans_le (dom δ δη)
  exact h_lt_c.not_ge (Shard _ Hcov)

/-- Helper: `c + α = α * (c / α + 1)` when `α` is an epsilon number (hence additively principal). -/
private theorem add_eps_eq_mul_div_succ {α c : O} (ep : (ω : O) ^ α = α) :
    c + α = α * (c / α + 1) := by
  have ap := (addIndec_of_eps ep).pos
  calc c + α = (α * (c / α) + c % α) + α := congrArg (· + α) (Ordinal.div_add_mod c α).symm
    _ = α * (c / α) + (c % α + α) := add_assoc _ _ _
    _ = α * (c / α) + α := by rw [(eps_principal ep).1.add_eq_right (Ordinal.mod_lt c ap.ne')]
    _ = α * (c / α + 1) := (mul_add_one α (c / α)).symm

/-- **Direction B (power cap index bound and terminal chart bound)**:
if `μ = ω^η < nextEps α`, then:
1. for every `γ < η`, `ridx α (relPowerCap ρ α L γ) ≤ α * (γ + 1)`, and
2. `rlow ρ α ν_μ L < nextEps α`. -/
theorem relPowerCap_ridx_and_terminal_lt_next {ρ α L η : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (B : RelBlockLaws ρ (relKappa ρ α) L) (ep : (ω : O) ^ α = α)
    (hκlim : Order.IsSuccLimit (relKappa ρ α))
    (hη : (ω : O) ^ η = relMuVal ρ (relKappa ρ α) L) (small : η < nextEps α) :
    (∀ γ < η, ridx α (relPowerCap ρ α L γ) ≤ α * (γ + 1)) ∧
      rlow ρ α (relNuVal ρ (relKappa ρ α) L (relMuVal ρ (relKappa ρ α) L)) L < nextEps α := by
  let κ := relKappa ρ α
  have p := C.p
  have ap := C.ap
  have kp : 0 < κ := kappa_pos C.hk ap
  have E := nextEps_isEps α
  have Lp := nextEps_pos α
  have Elim := eps_limit E Lp
  have hνL := (nuVal_mem_nuSet p B le_rfl).1.2
  -- First prove the uniform `ridx` bound on `γ < η` by well-founded induction
  have hcap : ∀ γ < η, ridx α (relPowerCap ρ α L γ) ≤ α * (γ + 1) := by
    intro γ
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro gη
      have g_lt_next : γ < nextEps α := gη.trans small
      have hq_lt_μ : (ω : O) ^ γ < relMuVal ρ κ L :=
        ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 gη).trans_eq hη
      induction γ using Ordinal.limitRecOn with
      | zero =>
        rw [zero_add, mul_one, relPowerCap_zero C B (by simpa using hq_lt_μ), ridx_base ep]
      | add_one δ _ =>
        have δη : δ < η := (lt_add_one δ).trans gη
        have ihδ : ridx α (relPowerCap ρ α L δ) ≤ α * (δ + 1) := ih δ (lt_add_one δ) δη
        have hδ_next : α * (δ + 1) < nextEps α :=
          (eps_principal E).2 (lt_nextEps α) (Elim.add_one_lt (δη.trans small))
        have hr_lt : ridx α (relPowerCap ρ α L δ) < nextEps α := ihδ.trans_lt hδ_next
        let c := relLh α (relRoot α (relPowerCap ρ α L δ))
        have hD := lt_next_of_ridx_lt ep hr_lt
        have hr_c : ridx α c = ridx α (relPowerCap ρ α L δ) := ridx_relLh_eq ep hr_lt
        have hdom : ∀ δ' < δ + 1, relPowerCap ρ α L δ' ≤ c := by
          intro δ' hδ'
          have hle_δ : δ' ≤ δ := Order.le_of_lt_succ hδ'
          have hle_cap : relPowerCap ρ α L δ' ≤ relPowerCap ρ α L δ := by
            rcases hle_δ.lt_or_eq with lt | rfl
            · have ntδ : (ω : O) ^ δ < relMuVal ρ κ L :=
                ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 δη).trans_eq hη
              have wlt := relNuWidth_strict_power_nonterminal C W B hκlim lt ntδ
              have ntδ' := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt.trans δη)).trans_eq hη
              rw [← relPowerWidthIdx_mul p B ntδ', ← relPowerWidthIdx_mul p B ntδ] at wlt
              exact ((mul_lt_mul_iff_right₀ ap).2 ((mul_lt_mul_iff_right₀ kp).1 wlt)).le
            · exact le_rfl
          have hcap_le_c : relPowerCap ρ α L δ ≤ c := by
            have hroot : relRoot α (relPowerCap ρ α L δ) = relKappa α (ridx α (relPowerCap ρ α L δ)) :=
              (relKappa_ridx ap _).symm
            have D0 := below_nextEps_data ep hr_lt
            exact (relLh_spec ap (hroot ▸ D0.2.2.1)).2 (relRoot_reaches α _)
          exact hle_cap.trans hcap_le_c
        have hstop := rel_power_wall_stops_block C W B (by positivity : (0 : O) < δ + 1)
          hq_lt_μ.le hD.2.2 hdom
        have hlh2_lt : relLh2 ρ (relNuVal ρ κ L ((ω : O) ^ (δ + 1))) <
            relNuVal ρ κ L ((ω : O) ^ (δ + 1)) + κ * (c / α + 1) := by
          by_contra hge
          exact hstop ((rel2_nuVal_iff_mem_blockJ_dvd p B hq_lt_μ.le).2
            ⟨⟨le_self_add, not_lt.1 hge⟩, mul_dvd_of (nuVal_mem_nuSet p B hq_lt_μ.le).2.1⟩)
        have hnext_le : relNuVal ρ κ L ((ω : O) ^ (δ + 1) + 1) ≤
            relNuVal ρ κ L ((ω : O) ^ (δ + 1)) + κ * (c / α + 1) := by
          rw [relNuVal_succ_eq_lh2_add_kappa p B hq_lt_μ]
          obtain ⟨qM, hqM⟩ := (nuVal_le_lh2_le_L p B hq_lt_μ.le).2.2
          obtain ⟨qV, hqV⟩ := (nuVal_mem_nuSet p B hq_lt_μ.le).2.1
          rw [hqM, hqV, ← mul_add] at hlh2_lt ⊢
          rw [← mul_add_one]
          exact mul_le_mul_right (Order.add_one_le_of_lt ((mul_lt_mul_iff_right₀ kp).1 hlh2_lt)) κ
        have hcap_le : relPowerCap ρ α L (δ + 1) ≤ c + α := by
          rw [add_eps_eq_mul_div_succ ep]
          apply (mul_le_mul_iff_right₀ ap).2
          apply (mul_le_mul_iff_right₀ kp).1
          rw [relPowerWidthIdx_mul p B hq_lt_μ]
          apply (add_le_add_iff_left (relNuVal ρ κ L ((ω : O) ^ (δ + 1)))).1
          rwa [relNuWidth_endpoint p B hq_lt_μ]
        have hhas : HasRelKappa α (ridx α c + α) :=
          (below_nextEps_data ep ((eps_principal E).1 (hr_c.symm ▸ hr_lt) (lt_nextEps α))).1
        calc ridx α (relPowerCap ρ α L (δ + 1)) ≤ ridx α (c + α) := ridx_mono ap hcap_le
          _ ≤ ridx α c + α := ridx_add_le ap hhas
          _ = ridx α (relPowerCap ρ α L δ) + α := by rw [hr_c]
          _ ≤ α * (δ + 1) + α := add_le_add_left ihδ α
          _ = α * (δ + 1 + 1) := (mul_add_one α (δ + 1)).symm
      | limit γ lim _ =>
        let c₀ : O := ⨆ δ : Set.Iio γ, relPowerCap ρ α L δ.1
        have hαγ_next : α * γ < nextEps α := (eps_principal E).2 (lt_nextEps α) g_lt_next
        have hHαγ : HasRelKappa α (α * γ) := (below_nextEps_data ep hαγ_next).1
        have hc₀_le : c₀ ≤ relKappa α (α * γ) := by
          refine Ordinal.iSup_le fun δ => ?_
          have ihδ := ih δ.1 δ.2 (δ.2.trans gη)
          have hlt : α * (δ.1 + 1) < α * γ := (mul_lt_mul_iff_right₀ ap).2 (lim.add_one_lt δ.2)
          exact (lt_relKappa_of_ridx_lt ap hHαγ (ihδ.trans_lt hlt)).le
        have hr_c₀ : ridx α c₀ ≤ α * γ := (ridx_mono ap hc₀_le).trans_eq (ridx_relKappa ap hHαγ)
        have hr_lt : ridx α c₀ < nextEps α := hr_c₀.trans_lt hαγ_next
        let c := relLh α (relRoot α c₀)
        have hD := lt_next_of_ridx_lt ep hr_lt
        have hr_c : ridx α c = ridx α c₀ := ridx_relLh_eq ep hr_lt
        have hdom : ∀ δ < γ, relPowerCap ρ α L δ ≤ c := by
          intro δ hδ
          have h1 : relPowerCap ρ α L δ ≤ c₀ := Ordinal.le_iSup (fun x : Set.Iio γ => relPowerCap ρ α L x.1) ⟨δ, hδ⟩
          have hroot : relRoot α c₀ = relKappa α (ridx α c₀) := (relKappa_ridx ap c₀).symm
          have h2 : c₀ ≤ c := (relLh_spec ap (hroot ▸ (below_nextEps_data ep hr_lt).2.2.1)).2 (relRoot_reaches α c₀)
          exact h1.trans h2
        have hstop := rel_power_wall_stops_block C W B lim.bot_lt hq_lt_μ.le hD.2.2 hdom
        have hlh2_lt : relLh2 ρ (relNuVal ρ κ L ((ω : O) ^ γ)) <
            relNuVal ρ κ L ((ω : O) ^ γ) + κ * (c / α + 1) := by
          by_contra hge
          exact hstop ((rel2_nuVal_iff_mem_blockJ_dvd p B hq_lt_μ.le).2
            ⟨⟨le_self_add, not_lt.1 hge⟩, mul_dvd_of (nuVal_mem_nuSet p B hq_lt_μ.le).2.1⟩)
        have hnext_le : relNuVal ρ κ L ((ω : O) ^ γ + 1) ≤
            relNuVal ρ κ L ((ω : O) ^ γ) + κ * (c / α + 1) := by
          rw [relNuVal_succ_eq_lh2_add_kappa p B hq_lt_μ]
          obtain ⟨qM, hqM⟩ := (nuVal_le_lh2_le_L p B hq_lt_μ.le).2.2
          obtain ⟨qV, hqV⟩ := (nuVal_mem_nuSet p B hq_lt_μ.le).2.1
          rw [hqM, hqV, ← mul_add] at hlh2_lt ⊢
          rw [← mul_add_one]
          exact mul_le_mul_right (Order.add_one_le_of_lt ((mul_lt_mul_iff_right₀ kp).1 hlh2_lt)) κ
        have hcap_le : relPowerCap ρ α L γ ≤ c + α := by
          rw [add_eps_eq_mul_div_succ ep]
          apply (mul_le_mul_iff_right₀ ap).2
          apply (mul_le_mul_iff_right₀ kp).1
          rw [relPowerWidthIdx_mul p B hq_lt_μ]
          apply (add_le_add_iff_left (relNuVal ρ κ L ((ω : O) ^ γ))).1
          rwa [relNuWidth_endpoint p B hq_lt_μ]
        have hhas : HasRelKappa α (ridx α c + α) :=
          (below_nextEps_data ep ((eps_principal E).1 (hr_c.symm ▸ hr_lt) (lt_nextEps α))).1
        calc ridx α (relPowerCap ρ α L γ) ≤ ridx α (c + α) := ridx_mono ap hcap_le
          _ ≤ ridx α c + α := ridx_add_le ap hhas
          _ = ridx α c₀ + α := by rw [hr_c]
          _ ≤ α * γ + α := add_le_add_left hr_c₀ α
          _ = α * (γ + 1) := (mul_add_one α γ).symm
  -- Now conclude the terminal chart bound `rlow ρ α ν_μ L < nextEps α`
  refine ⟨hcap, ?_⟩
  induction η using Ordinal.limitRecOn with
  | zero =>
    have hμ1 : relMuVal ρ κ L = 1 := by rw [← hη, Ordinal.opow_zero]
    have hlh2 : relLh2 ρ (relNuVal ρ κ L (relMuVal ρ κ L)) = relNuVal ρ κ L (relMuVal ρ κ L) := by
      rw [hμ1, show (1 : O) = 0 + 1 from (zero_add 1).symm]
      exact relLh2_nuVal_succ_eq_self p B (by rw [hμ1]; exact zero_lt_one)
    have hL_lt : L < relNuVal ρ κ L (relMuVal ρ κ L) + κ := by
      have := L_lt_lh2_muVal_add_kappa p B; rwa [hlh2] at this
    have hch : rchart ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) α =
        relNuVal ρ κ L (relMuVal ρ κ L) + κ := by
      calc rchart ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) α
          = rchart ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) (α * 1 + 0) := by rw [mul_one, add_zero]
        _ = relNuVal ρ κ L (relMuVal ρ κ L) + κ := by
          rw [rchart_mul_add _ ap, relKappa_zero, add_zero, mul_one]
    have hlow_lt : rlow ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) L < α := by
      by_contra hge
      exact hL_lt.not_ge (hch ▸ (rchart_le_iff p C.hk ap hνL).2 (not_lt.1 hge))
    exact hlow_lt.trans (lt_nextEps α)
  | add_one δ _ =>
    have δη : δ < δ + 1 := lt_add_one δ
    have ihδ := hcap δ δη
    have hδ_next : α * (δ + 1) < nextEps α :=
      (eps_principal E).2 (lt_nextEps α) small
    have hr_lt : ridx α (relPowerCap ρ α L δ) < nextEps α := ihδ.trans_lt hδ_next
    let c := relLh α (relRoot α (relPowerCap ρ α L δ))
    have hD := lt_next_of_ridx_lt ep hr_lt
    have hdom : ∀ δ' < δ + 1, relPowerCap ρ α L δ' ≤ c := by
      intro δ' hδ'
      have hle_δ : δ' ≤ δ := Order.le_of_lt_succ hδ'
      have hle_cap : relPowerCap ρ α L δ' ≤ relPowerCap ρ α L δ := by
        rcases hle_δ.lt_or_eq with lt | rfl
        · have ntδ : (ω : O) ^ δ < relMuVal ρ κ L :=
            ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 δη).trans_eq hη
          have ntδ' := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt.trans δη)).trans_eq hη
          have wlt := relNuWidth_strict_power_nonterminal C W B hκlim lt ntδ
          rw [← relPowerWidthIdx_mul p B ntδ', ← relPowerWidthIdx_mul p B ntδ] at wlt
          exact ((mul_lt_mul_iff_right₀ ap).2 ((mul_lt_mul_iff_right₀ kp).1 wlt)).le
        · exact le_rfl
      have hroot : relRoot α (relPowerCap ρ α L δ) = relKappa α (ridx α (relPowerCap ρ α L δ)) :=
        (relKappa_ridx ap _).symm
      exact hle_cap.trans ((relLh_spec ap (hroot ▸ (below_nextEps_data ep hr_lt).2.2.1)).2 (relRoot_reaches α _))
    have hstop := rel_power_wall_stops_block C W B (by positivity : (0 : O) < δ + 1)
      hη.le hD.2.2 hdom
    rw [hη] at hstop
    have hlh2_lt : relLh2 ρ (relNuVal ρ κ L (relMuVal ρ κ L)) <
        relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
      by_contra hge
      exact hstop ((rel2_nuVal_iff_mem_blockJ_dvd p B le_rfl).2
        ⟨⟨le_self_add, not_lt.1 hge⟩, mul_dvd_of (nuVal_mem_nuSet p B le_rfl).2.1⟩)
    have hL_lt : L < relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
      have h1 := L_lt_lh2_muVal_add_kappa p B
      obtain ⟨qM, hqM⟩ := (nuVal_le_lh2_le_L p B le_rfl).2.2
      obtain ⟨qV, hqV⟩ := (nuVal_mem_nuSet p B le_rfl).2.1
      rw [hqM, hqV, ← mul_add] at hlh2_lt
      have h2 : relLh2 ρ (relNuVal ρ κ L (relMuVal ρ κ L)) + κ ≤
          relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
        rw [hqM, hqV, ← mul_add, ← mul_add_one]
        exact mul_le_mul_right (Order.add_one_le_of_lt ((mul_lt_mul_iff_right₀ kp).1 hlh2_lt)) κ
      exact h1.trans_le h2
    have hch : rchart ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) (c + α) =
        relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
      rw [add_eps_eq_mul_div_succ ep, ← add_zero (α * (c / α + 1)), rchart_mul_add _ ap,
        relKappa_zero, add_zero]
    have hlow_lt : rlow ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) L < c + α := by
      by_contra hge
      exact hL_lt.not_ge (hch ▸ (rchart_le_iff p C.hk ap hνL).2 (not_lt.1 hge))
    exact hlow_lt.trans ((eps_principal E).1 hD.2.1 (lt_nextEps α))
  | limit η lim _ =>
    let c₀ : O := ⨆ δ : Set.Iio η, relPowerCap ρ α L δ.1
    have hαη_next : α * η < nextEps α := (eps_principal E).2 (lt_nextEps α) small
    have hHαη : HasRelKappa α (α * η) := (below_nextEps_data ep hαη_next).1
    have hc₀_le : c₀ ≤ relKappa α (α * η) := by
      refine Ordinal.iSup_le fun δ => ?_
      have ihδ := hcap δ.1 δ.2
      have hlt : α * (δ.1 + 1) < α * η := (mul_lt_mul_iff_right₀ ap).2 (lim.add_one_lt δ.2)
      exact (lt_relKappa_of_ridx_lt ap hHαη (ihδ.trans_lt hlt)).le
    have hr_c₀ : ridx α c₀ ≤ α * η := (ridx_mono ap hc₀_le).trans_eq (ridx_relKappa ap hHαη)
    have hr_lt : ridx α c₀ < nextEps α := hr_c₀.trans_lt hαη_next
    let c := relLh α (relRoot α c₀)
    have hD := lt_next_of_ridx_lt ep hr_lt
    have hdom : ∀ δ < η, relPowerCap ρ α L δ ≤ c := by
      intro δ hδ
      have h1 : relPowerCap ρ α L δ ≤ c₀ := Ordinal.le_iSup (fun x : Set.Iio η => relPowerCap ρ α L x.1) ⟨δ, hδ⟩
      have hroot : relRoot α c₀ = relKappa α (ridx α c₀) := (relKappa_ridx ap c₀).symm
      exact h1.trans ((relLh_spec ap (hroot ▸ (below_nextEps_data ep hr_lt).2.2.1)).2 (relRoot_reaches α c₀))
    have hstop := rel_power_wall_stops_block C W B lim.bot_lt hη.le hD.2.2 hdom
    rw [hη] at hstop
    have hlh2_lt : relLh2 ρ (relNuVal ρ κ L (relMuVal ρ κ L)) <
        relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
      by_contra hge
      exact hstop ((rel2_nuVal_iff_mem_blockJ_dvd p B le_rfl).2
        ⟨⟨le_self_add, not_lt.1 hge⟩, mul_dvd_of (nuVal_mem_nuSet p B le_rfl).2.1⟩)
    have hL_lt : L < relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
      have h1 := L_lt_lh2_muVal_add_kappa p B
      obtain ⟨qM, hqM⟩ := (nuVal_le_lh2_le_L p B le_rfl).2.2
      obtain ⟨qV, hqV⟩ := (nuVal_mem_nuSet p B le_rfl).2.1
      rw [hqM, hqV, ← mul_add] at hlh2_lt
      have h2 : relLh2 ρ (relNuVal ρ κ L (relMuVal ρ κ L)) + κ ≤
          relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
        rw [hqM, hqV, ← mul_add, ← mul_add_one]
        exact mul_le_mul_right (Order.add_one_le_of_lt ((mul_lt_mul_iff_right₀ kp).1 hlh2_lt)) κ
      exact h1.trans_le h2
    have hch : rchart ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) (c + α) =
        relNuVal ρ κ L (relMuVal ρ κ L) + κ * (c / α + 1) := by
      rw [add_eps_eq_mul_div_succ ep, ← add_zero (α * (c / α + 1)), rchart_mul_add _ ap,
        relKappa_zero, add_zero]
    have hlow_lt : rlow ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) L < c + α := by
      by_contra hge
      exact hL_lt.not_ge (hch ▸ (rchart_le_iff p C.hk ap hνL).2 (not_lt.1 hge))
    exact hlow_lt.trans ((eps_principal E).1 hD.2.1 (lt_nextEps α))

/-- **Direction B (converse to Direction A)**: if the terminal block hosts a proper relative
row-two pair `x <₂ y` under `rchart ρ α ν_μ`, then `nextEps α ≤ μ`. -/
theorem next_le_mu_of_relTerminal_host {ρ α L x y : O} (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L) (ep : (ω : O) ^ α = α)
    (hκlim : Order.IsSuccLimit (relKappa ρ α))
    (hdouble : relKappa ρ α + relKappa ρ α ≤ L)
    (xy : x < y) (r2 : rel2 α x y)
    (cap : rchart ρ α (relNuVal ρ (relKappa ρ α) L (relMuVal ρ (relKappa ρ α) L)) y ≤ L) :
    nextEps α ≤ relMuVal ρ (relKappa ρ α) L := by
  let κ := relKappa ρ α
  have p := C.p
  have hμ := relMuVal_addIndecomp p B hdouble
  have ind : IsPrincipal (· + ·) (relMuVal ρ κ L) := fun a b am bm =>
    ((add_lt_add_iff_left a).2 bm).trans_eq (hμ.2 a am)
  obtain ⟨η, hη⟩ := ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 ind).resolve_left hμ.1.ne'
  have hη' : (ω : O) ^ η = relMuVal ρ κ L := hη
  by_contra hlt
  push Not at hlt
  have small : η < nextEps α := (opow_exp_lt_iff (nextEps_isEps α)).1 (hη'.symm ▸ hlt)
  have hlow := (relPowerCap_ridx_and_terminal_lt_next C W B ep hκlim hη' small).2
  have hL_le_y : nextEps α ≤ y := ((belowNextRelative ep).no_pair_below x y xy r2).trans xy.le
  have hy_le : y ≤ rlow ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) L :=
    (rchart_le_iff p C.hk C.ap (nuVal_mem_nuSet p B le_rfl).1.2).1 cap
  exact (hL_le_y.trans hy_le).not_gt hlow

/-- **Wall bound below `nextEps α`**: if `κ < nextEps α` and `μ < nextEps α`, then
`L < nextEps α`. -/
theorem relLh_lt_next_of_mu_lt {ρ α L : O} (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : RelBlockLaws ρ (relKappa ρ α) L) (ep : (ω : O) ^ α = α)
    (hκlim : Order.IsSuccLimit (relKappa ρ α))
    (hdouble : relKappa ρ α + relKappa ρ α ≤ L)
    (hκ : relKappa ρ α < nextEps α) (hμlt : relMuVal ρ (relKappa ρ α) L < nextEps α) :
    L < nextEps α := by
  let κ := relKappa ρ α
  have p := C.p
  have ap := C.ap
  have E := nextEps_isEps α
  have Lp := nextEps_pos α
  have Elim := eps_limit E Lp
  have hμ := relMuVal_addIndecomp p B hdouble
  have ind : IsPrincipal (· + ·) (relMuVal ρ κ L) := fun a b am bm =>
    ((add_lt_add_iff_left a).2 bm).trans_eq (hμ.2 a am)
  obtain ⟨η, hη⟩ := ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 ind).resolve_left hμ.1.ne'
  have hη' : (ω : O) ^ η = relMuVal ρ κ L := hη
  have small : η < nextEps α := (opow_exp_lt_iff E).1 (hη'.symm ▸ hμlt)
  obtain ⟨hcap, hlow⟩ := relPowerCap_ridx_and_terminal_lt_next C W B ep hκlim hη' small
  -- Uniform bound `B₀ := relKappa α (α * η + 1) < nextEps α` on every `relPowerWidthIdx δ` (`δ < η`)
  have hidx_lt : α * η + 1 < nextEps α :=
    Elim.add_one_lt ((eps_principal E).2 (lt_nextEps α) small)
  have hD := below_nextEps_data ep hidx_lt
  let B₀ := relKappa α (α * η + 1)
  have hB₀_lt : B₀ < nextEps α := hD.2.1
  have hwidth_le : ∀ ξ < relMuVal ρ κ L, relNuWidth ρ κ L ξ ≤ κ * B₀ := by
    intro ξ hξ
    rcases eq_zero_or_pos ξ with rfl | ξp
    · have e : relNuVal ρ κ L 0 + relNuWidth ρ κ L 0 = relNuVal ρ κ L 0 + κ := by
        rw [relNuWidth_endpoint p B hξ, relNuVal_succ_eq_lh2_add_kappa p B hξ,
          relLh2_nuVal_zero p B, relNuVal_zero p B]
      rw [add_left_cancel e]
      have h1B : (1 : O) ≤ B₀ := by
        have := le_relKappa hD.1
        exact (le_add_self : (1 : O) ≤ α * η + 1).trans this
      exact (mul_one κ).symm.trans_le (mul_le_mul_right h1B κ)
    · obtain ⟨σ, δ, hξ_eq, hδ_le⟩ := exists_last_power ξ ξp
      have δη : δ < η := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1
        (hδ_le.trans_lt (hη'.symm ▸ hξ))
      have hδ_lt_μ : (ω : O) ^ δ < relMuVal ρ κ L := hδ_le.trans_lt hξ
      rw [hξ_eq, relNuWidth_shift_power p B (hξ_eq ▸ hξ), ← relPowerWidthIdx_mul p B hδ_lt_μ]
      apply mul_le_mul_right _ κ
      have h1 : relPowerWidthIdx ρ κ L δ ≤ relPowerCap ρ α L δ := Ordinal.le_mul_right _ ap
      have h2 : ridx α (relPowerCap ρ α L δ) < α * η + 1 :=
        (hcap δ δη).trans_lt (Order.lt_add_one_iff.2 (mul_le_mul_right (Order.add_one_le_of_lt δη) α))
      exact h1.trans (lt_relKappa_of_ridx_lt ap hD.1 h2).le
  -- Induct on `ξ ≤ μ`: `ν_ξ ≤ κ + (κ * B₀) * ξ`
  have hν_le : ∀ ξ ≤ relMuVal ρ κ L, relNuVal ρ κ L ξ ≤ κ + (κ * B₀) * ξ := by
    intro ξ
    induction ξ using Ordinal.limitRecOn with
    | zero => intro _; rw [relNuVal_zero p B, mul_zero, add_zero]
    | add_one ξ ih =>
      intro hξ1
      have hξ : ξ < relMuVal ρ κ L := (lt_add_one ξ).trans_le hξ1
      rw [← relNuWidth_endpoint p B hξ, mul_add_one, ← add_assoc]
      exact add_le_add (ih hξ.le) (hwidth_le ξ hξ)
    | limit ξ lim ih =>
      intro hξ
      rw [relNuVal_isLimit_eq_iSup p B lim hξ]
      refine Ordinal.iSup_le fun ζ => ?_
      exact (ih ζ.1 ζ.2 (ζ.2.le.trans hξ)).trans
        ((add_le_add_iff_left κ).2 (mul_le_mul_right ζ.2.le _))
  have hν_lt : relNuVal ρ κ L (relMuVal ρ κ L) < nextEps α :=
    (hν_le _ le_rfl).trans_lt
      ((eps_principal E).1 hκ ((eps_principal E).2 ((eps_principal E).2 hκ hB₀_lt) hμlt))
  -- Finally `L < rchart (rlow L + 1) = ν_μ + κ * q' + κ_{r'} < nextEps α`
  let c := rlow ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) L
  have hL_lt : L < rchart ρ α (relNuVal ρ κ L (relMuVal ρ κ L)) (c + 1) := by
    by_contra hge
    exact (lt_add_one c).not_ge ((rchart_le_iff p C.hk ap (nuVal_mem_nuSet p B le_rfl).1.2).1 (not_lt.1 hge))
  have hc1_lt : c + 1 < nextEps α := Elim.add_one_lt hlow
  have hq_lt : (c + 1) / α < nextEps α := by
    by_contra h
    exact hc1_lt.not_ge ((Ordinal.le_mul_right (nextEps α) ap).trans
      ((mul_le_mul_right (not_lt.1 h) α).trans (Ordinal.mul_div_le (c + 1) α)))
  have hr_lt : relKappa ρ ((c + 1) % α) < nextEps α :=
    (small_kappa C.hk (mod_lt' ap (c + 1))).trans hκ
  refine hL_lt.trans ?_
  unfold rchart
  exact (eps_principal E).1 ((eps_principal E).1 hν_lt ((eps_principal E).2 hκ hq_lt)) hr_lt

/-! ### 6. Relative fixed-point envelope and first-level summary -/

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

/-- **Non-exceptional growth envelope**: if `ε > ρ` is an epsilon number, `hb : BoundedExceptions ρ ε`,
and every epsilon `β` with `ρ < β < ε` satisfies `relLh ρ (relKappa ρ β) < ε`, then
`∀ x < ε, relLh ρ (relKappa ρ x) < ε` and `relKappa ρ ε = ε`. -/
theorem relLh_lt_eps_of_eps_walls_lt {ρ ε : O} (hρ : AddIndec ρ) (ρε : ρ < ε)
    (ep : (ω : O) ^ ε = ε) (hb : BoundedExceptions ρ ε)
    (hβ : ∀ β, ρ < β → β < ε → (ω : O) ^ β = β → relLh ρ (relKappa ρ β) < ε) :
    (∀ x < ε, relLh ρ (relKappa ρ x) < ε) ∧ relKappa ρ ε = ε := by
  have p := hρ.pos
  have εp : 0 < ε := p.trans ρε
  have limε := eps_limit ep εp
  have hmain : ∀ x < ε, relLh ρ (relKappa ρ x) < ε := by
    intro x hx
    -- Case 1: there is an epsilon `β` with `ρ < β < ε` and `x < β`? No, just take the largest
    -- epsilon `β ≤ x` (if one exists `> ρ`), or `β = ρ` if none!
    by_cases hex : ∃ β, ρ < β ∧ β ≤ x ∧ (ω : O) ^ β = β ∧ x < nextEps β
    · obtain ⟨β, ρβ, βx, epβ, xnext⟩ := hex
      have βε : β < ε := βx.trans_lt hx
      let M := relLh ρ (relKappa ρ β) + 1
      have hM : M < ε := limε.add_one_lt (hβ β ρβ βε epβ)
      -- Strong induction on `y ≤ x`: `relLh ρ (relKappa ρ y) < ω ^ (M + y + 1)`
      have hbound : ∀ y ≤ x, relLh ρ (relKappa ρ y) < (ω : O) ^ (M + y + 1) := by
        intro y
        induction y using WellFoundedLT.induction with
        | ind y ih =>
          intro yx
          have yε : y < ε := yx.trans_lt hx
          have rdy := recData_of_bounded hρ y fun i hi => hb i (hi.trans yε.le)
          rcases le_or_gt y β with yβ | βy
          · have hle : relLh ρ (relKappa ρ y) ≤ relLh ρ (relKappa ρ β) := by
              rcases yβ.lt_or_eq with lt | rfl
              · exact (relLh_lt_relKappa_of_lt p (recData_of_bounded hρ β fun i hi =>
                  hb i (hi.trans βε.le)).1 lt).le.trans
                  (relKappa_le_relLh p (recData_of_bounded hρ β fun i hi => hb i (hi.trans βε.le)).2.1)
              · exact le_rfl
            have hMlt : M < (ω : O) ^ (M + y + 1) := by
              have h1 : M < (ω : O) ^ (M + 1) :=
                (Ordinal.right_le_opow M Ordinal.one_lt_omega0).trans_lt
                  ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one M))
              have hexp : M + 1 ≤ M + y + 1 := by
                calc M + 1 ≤ M + (y + 1) := (add_le_add_iff_left M).2 le_add_self
                  _ = M + y + 1 := (add_assoc M y 1).symm
              exact h1.trans_le ((Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).2 hexp)
            exact (hle.trans_lt (lt_add_one _)).trans hMlt
          · -- `β < y < nextEps β`, so `y` is NOT exceptional!
            have hnotfix : ρ * (ω : O) ^ y ≠ y := by
              intro fix
              obtain ⟨_, yep⟩ := DotRelativeSecondEpsilon.fixed_index_is_later_epsilon hρ fix
              exact (yx.trans_lt xnext).not_ge (nextEps_le_of_lt_eps βy yep)
            -- First bound `relKappa ρ y < ω ^ (M + y + 1)`
            have hk_lt : relKappa ρ y < (ω : O) ^ (M + y + 1) := by
              induction y using Ordinal.limitRecOn with
              | zero => rw [relKappa_zero]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
              | add_one z _ =>
                have rdz := recData_of_bounded hρ z fun i hi => hb i (hi.trans ((lt_add_one z).le.trans yε.le))
                rw [relKappa_succ p rdz.1 rdz.2.1]
                have hz := ih z (lt_add_one z) ((lt_add_one z).le.trans yx)
                have h1lt : (1 : O) < (ω : O) ^ (M + z + 1) := by
                  rw [← Ordinal.opow_zero ω]
                  exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (by positivity)
                have h1 : relLh ρ (relKappa ρ z) + 1 < (ω : O) ^ (M + z + 1) :=
                  (Ordinal.isPrincipal_add_omega0_opow (M + z + 1)) hz h1lt
                have hlt : M + z + 1 < M + (z + 1) + 1 := by
                  rw [← add_assoc M z 1]; exact lt_add_one _
                exact h1.trans ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hlt)
              | limit z lim _ =>
                rw [relKappa_limit lim fun w wz => (recData_of_bounded hρ w fun i hi =>
                  hb i (hi.trans (wz.le.trans yε.le))).1]
                have hle : (⨆ w : Set.Iio z, relKappa ρ w.1) ≤ (ω : O) ^ (M + z) := by
                  refine Ordinal.iSup_le fun w => ?_
                  have hw := ih w.1 w.2 (w.2.le.trans yx)
                  have hkw : relKappa ρ w.1 ≤ relLh ρ (relKappa ρ w.1) :=
                    relKappa_le_relLh p (recData_of_bounded hρ w.1 fun i hi => hb i (hi.trans (w.2.le.trans yε.le))).2.1
                  have hlt : M + w.1 + 1 < M + z := by
                    rw [add_assoc]; exact (add_lt_add_iff_left M).2 (lim.add_one_lt w.2)
                  exact (hkw.trans_lt hw).le.trans
                    ((Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).2 hlt.le)
                exact hle.trans_lt ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one _))
            -- Now bound `relLh ρ (relKappa ρ y)` using `RecData`
            by_cases hdvd : ρ ∣ y
            · obtain ⟨q, hq⟩ := hdvd
              rcases eq_zero_or_pos q with rfl | qp
              · rw [mul_zero] at hq; subst hq
                exact (βy.not_ge bot_le).elim
              · obtain ⟨q₀, γ, hq_eq, -⟩ := exists_last_power q qp
                have hy_eq : y = ρ * (q₀ + (ω : O) ^ γ) := by rw [hq, hq_eq]
                have hγ_le : γ ≤ y :=
                  (Ordinal.right_le_opow γ Ordinal.one_lt_omega0).trans
                    (le_add_self.trans ((Ordinal.le_mul_right _ p).trans_eq hy_eq.symm))
                have hγ_lt : γ < y := lt_of_le_of_ne hγ_le fun eq => by
                  subst eq
                  have h1 : ρ * (ω : O) ^ γ ≤ ρ * (q₀ + (ω : O) ^ γ) :=
                    mul_le_mul_right le_add_self ρ
                  rw [← hy_eq] at h1
                  have h2 : γ ≤ ρ * (ω : O) ^ γ :=
                    (Ordinal.right_le_opow γ Ordinal.one_lt_omega0).trans (Ordinal.le_mul_right _ p)
                  exact hnotfix (le_antisymm h1 h2)
                rcases eq_zero_or_pos γ with rfl | γp
                · -- `γ = 0`, so `q = q₀ + 1` and `relLh ρ (relKappa ρ y) = relKappa ρ y`
                  rw [Ordinal.opow_zero] at hy_eq
                  have hq0_lt : ρ * q₀ < y := by
                    rw [hy_eq, mul_add_one]; exact lt_add_of_pos_right _ p
                  have rdq0 := recData_of_bounded hρ (ρ * q₀) fun i hi =>
                    hb i (hi.trans (hq0_lt.le.trans yε.le))
                  have hend := relKappa_cell_endpoint hρ rdq0.1 rdq0.2.1
                  have heq : ρ * q₀ + ρ = y := by rw [hy_eq, mul_add_one]
                  rw [heq] at hend
                  have hLh_eq : relLh ρ (relKappa ρ y) = relKappa ρ y := by
                    rw [hend.2.1]; exact relLh_eq_of_isLh hend.2.2.2.1
                  rwa [hLh_eq]
                · have hrec : relLh ρ (relKappa ρ y) = relKappa ρ y + relLh ρ (relKappa ρ γ) :=
                    rdy.2.2.2.1 q₀ γ γp hy_eq
                  rw [hrec]
                  have hexp : M + γ + 1 < M + y + 1 := by
                    calc M + γ + 1 = M + (γ + 1) := add_assoc M γ 1
                      _ ≤ M + y := (add_le_add_iff_left M).2 (Order.add_one_le_of_lt hγ_lt)
                      _ < M + y + 1 := lt_add_one _
                  have hγ_bd : relLh ρ (relKappa ρ γ) < (ω : O) ^ (M + y + 1) :=
                    (ih γ hγ_lt (hγ_lt.le.trans yx)).trans
                      ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hexp)
                  exact (Ordinal.isPrincipal_add_omega0_opow (M + y + 1)) hk_lt hγ_bd
            · have hnd_k : ¬ ρ ∣ relKappa ρ y := fun h => hdvd ((relKappa_dvd_iff hρ y rdy.1).1 h)
              have hnd : relLh ρ (relKappa ρ y) = relKappa ρ y :=
                relLh_eq_of_isLh (rel_isLh_self_of_not_dvd p hnd_k)
              rwa [hnd]
      exact (hbound x le_rfl).trans
        (opow_lt_eps ep (limε.add_one_lt ((eps_principal ep).1 hM hx)))
    · -- No epsilon `β` with `ρ < β ≤ x < nextEps β`, so `x < nextEps ρ` (unless `x` itself is an epsilon)
      push Not at hex
      by_cases hxe : ρ < x ∧ (ω : O) ^ x = x
      · exact hβ x hxe.1 hx hxe.2
      · -- Check if `x < nextEps ρ`
        have hx_lt : x < nextEps ρ := by
          by_contra hge
          have h1 : nextEps ρ ≤ x := not_lt.1 hge
          -- Let `β := sSup {γ ≤ x | ρ < γ ∧ ω^γ = γ}`
          let Eset : Set O := {γ | γ ≤ x ∧ ρ < γ ∧ (ω : O) ^ γ = γ}
          have hEne : Eset.Nonempty := ⟨nextEps ρ, h1, lt_nextEps ρ, nextEps_isEps ρ⟩
          have hEbd : BddAbove Eset := ⟨x, fun _ h => h.1⟩
          let β := sSup Eset
          have hβx : β ≤ x := csSup_le hEne fun _ h => h.1
          have hρβ : ρ < β := (lt_nextEps ρ).trans_le (le_csSup hEbd ⟨h1, lt_nextEps ρ, nextEps_isEps ρ⟩)
          have hβep : (ω : O) ^ β = β := by
            refine le_antisymm ?_ (Ordinal.right_le_opow β Ordinal.one_lt_omega0)
            by_cases hmem : β ∈ Eset
            · exact hmem.2.2.le
            · have hlim : Order.IsSuccLimit β := by
                refine Order.isSuccLimit_iff_of_orderBot.2 ⟨(hρ.pos.trans hρβ).ne', fun a hcov => ?_⟩
                obtain ⟨γ, hγ, haγ⟩ := exists_lt_of_lt_csSup hEne hcov.1
                have hγlt : γ < β := lt_of_le_of_ne (le_csSup hEbd hγ) fun e => hmem (e ▸ hγ)
                have hγ1 : γ + 1 < β := by
                  obtain ⟨γ', hγ', hlt⟩ := exists_lt_of_lt_csSup hEne hγlt
                  exact ((eps_limit hγ'.2.2 (hρ.pos.trans hγ'.2.1)).add_one_lt hlt).trans_le (le_csSup hEbd hγ')
                exact hcov.2 (haγ.trans (lt_add_one γ)) hγ1
              have hopow : (ω : O) ^ β = ⨆ a : Set.Iio β, (ω : O) ^ a.1 := by
                have h := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_sSup (s := Set.Iio β)
                  ⟨0, hlim.bot_lt⟩ (⟨β, fun _ hx => hx.le⟩)
                have hs : sSup (Set.Iio β) = β := by
                  apply le_antisymm (csSup_le ⟨0, hlim.bot_lt⟩ fun _ hx => hx.le)
                  apply le_of_forall_lt; intro z hz
                  exact (lt_add_one z).trans_le (le_csSup ⟨β, fun _ hx => hx.le⟩ (hlim.add_one_lt hz))
                rw [hs] at h
                rw [h]
                apply le_antisymm
                · refine csSup_le (by exact ⟨(ω : O) ^ (0 : O), ⟨0, hlim.bot_lt, rfl⟩⟩) ?_
                  rintro _ ⟨a, ha, rfl⟩
                  exact Ordinal.le_iSup (fun x : Set.Iio β => (ω : O) ^ x.1) ⟨a, ha⟩
                · refine Ordinal.iSup_le fun a => ?_
                  exact le_csSup (⟨(ω : O) ^ β, by rintro _ ⟨b, hb, rfl⟩; exact (Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).2 hb.le⟩) ⟨a.1, a.2, rfl⟩
              rw [hopow]
              refine Ordinal.iSup_le fun a => ?_
              obtain ⟨γ, hγ, haγ⟩ := exists_lt_of_lt_csSup hEne a.2
              exact (opow_lt_eps hγ.2.2 haγ).le.trans (le_csSup hEbd hγ)
          have hnext_le : nextEps β ≤ x := hex β hρβ hβx hβep
          have hnext_mem : nextEps β ∈ Eset :=
            ⟨hnext_le, hρβ.trans (lt_nextEps β), nextEps_isEps β⟩
          exact (lt_nextEps β).not_ge (le_csSup hEbd hnext_mem)
        have hNE : RelativeBelowEpsilon.NextEps ρ (nextEps ρ) :=
          ⟨lt_nextEps ρ, nextEps_isEps ρ, fun y ρy ylt yep =>
            (nextEps_le_of_lt_eps ρy yep).not_gt ylt⟩
        have h1 := DotRelativeSecondEpsilon.firstEps_data hρ hNE
        obtain ⟨g, pow⟩ := ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 hρ.2).resolve_left hρ.ne_zero
        have hF : DotRelativeFirstPairKappaInputs.FirstEpsOver ρ (nextEps ρ) :=
          ⟨hρ, ⟨g, pow.symm⟩, hNE.1, hNE.2.1, fun y yd hy => le_of_not_gt fun ry => hNE.2.2 y ry yd hy⟩
        obtain ⟨_, hκ_first⟩ := DotRelativeFirstPairKappaInputs.fixed_kappa_at_firstEps hF
        have hlt_first : relLh ρ (relKappa ρ x) < nextEps ρ := by
          have hlh_lt := relLh_lt_relKappa_of_lt p h1.1 hx_lt
          rwa [hκ_first] at hlh_lt
        exact hlt_first.trans_le (nextEps_le_of_lt_eps ρε ep)
  refine ⟨hmain, ?_⟩
  have rdε := recData_of_bounded hρ ε hb
  refine le_antisymm ?_ (le_relKappa rdε.1)
  rw [relKappa_limit limε fun x hx => (recData_of_bounded hρ x fun i hi => hb i (hi.trans hx.le)).1]
  refine Ordinal.iSup_le fun x => ?_
  have rdx := recData_of_bounded hρ x.1 fun i hi => hb i (hi.trans x.2.le)
  exact (relKappa_le_relLh p rdx.2.1).trans (hmain x.1 x.2).le

/-- **Relative fixed-point theorem (`kappa_nativeChainIndex_one` lifted to base `ρ`)**:
if `α > ρ` is an epsilon number with `BoundedExceptions ρ α`, and every epsilon `β` with
`ρ < β < α` satisfies `RelSmallIntervals ρ (relKappa ρ β)` and `μ^ρ_β < nextEps β`, then
every `x < α` has `relLh ρ (relKappa ρ x) < α` and **`relKappa ρ α = α`**. -/
theorem relKappa_fixed_of_mu_lt_below {ρ α : O} (hρ : AddIndec ρ) (ρα : ρ < α)
    (ep : (ω : O) ^ α = α) (hb : BoundedExceptions ρ α)
    (hT : ∀ β, ρ < β → β < α → (ω : O) ^ β = β → RelSmallIntervals ρ (relKappa ρ β))
    (hμ : ∀ β, ρ < β → β < α → (ω : O) ^ β = β →
      relMuVal ρ (relKappa ρ β) (relLh ρ (relKappa ρ β)) < nextEps β) :
    (∀ x < α, relLh ρ (relKappa ρ x) < α) ∧ relKappa ρ α = α := by
  -- Prove by well-founded induction on epsilon numbers `ε` with `ρ < ε ≤ α`
  suffices key : ∀ ε ≤ α, ρ < ε → (ω : O) ^ ε = ε →
      (∀ x < ε, relLh ρ (relKappa ρ x) < ε) ∧ relKappa ρ ε = ε from
    key α le_rfl ρα ep
  intro ε
  induction ε using WellFoundedLT.induction with
  | ind ε ih =>
    intro εα ρε epε
    have hbε : BoundedExceptions ρ ε := fun i hi => hb i (hi.trans εα)
    refine relLh_lt_eps_of_eps_walls_lt hρ ρε epε hbε ?_
    intro β ρβ βε epβ
    have βα : β < α := βε.trans_le εα
    have hbβ : BoundedExceptions ρ β := fun i hi => hb i (hi.trans βα.le)
    have hκβ : relKappa ρ β = β := (ih β βε βα.le ρβ epβ).2
    obtain ⟨C, W, B, hκlim, hdouble⟩ := bundle_of_bounded_smallIntervals hρ ρβ epβ hbβ (hT β ρβ βα epβ)
    have hLlt : relLh ρ (relKappa ρ β) < nextEps β :=
      relLh_lt_next_of_mu_lt C W B epβ hκlim hdouble (hκβ.symm ▸ lt_nextEps β) (hμ β ρβ βα epβ)
    exact hLlt.trans_le (nextEps_le_of_lt_eps βε epε)

/-- **Combined relative first-level theorem at the least epsilon `α > ρ` with `α⁺ ≤ μ^ρ_α`**:
assuming `BoundedExceptions ρ α` and `RelSmallIntervals ρ (relKappa ρ β)` for all epsilons
`ρ < β ≤ α`, if `α` is the least epsilon `> ρ` with `nextEps α ≤ μ^ρ_α`, then:
1. `∀ x < α, relLh ρ (relKappa ρ x) < α` and `relKappa ρ α = α`;
2. the terminal block `[ν_μ, relLh2 ρ ν_μ]` of `[α, relLh ρ α]` hosts the proper relative
   3-chain `ν_μ <₂ rchart (α⁺ · ω) <₂ rchart (α⁺ · (ω + 1))`;
3. no earlier epsilon `β` with `ρ < β < α` hosts a proper relative row-two pair in its
   terminal chart. -/
theorem relFirstLevel_at_least_mu {ρ α : O} (hρ : AddIndec ρ) (ρα : ρ < α)
    (ep : (ω : O) ^ α = α) (hb : BoundedExceptions ρ α)
    (hT : ∀ β, ρ < β → β ≤ α → (ω : O) ^ β = β → RelSmallIntervals ρ (relKappa ρ β))
    (hleast : ∀ β, ρ < β → β < α → (ω : O) ^ β = β →
      relMuVal ρ (relKappa ρ β) (relLh ρ (relKappa ρ β)) < nextEps β)
    (hbig : nextEps α ≤ relMuVal ρ (relKappa ρ α) (relLh ρ (relKappa ρ α))) :
    let L := relLh ρ α
    let μ := relMuVal ρ α L
    let ν := relNuVal ρ α L μ
    let t₁ := rchart ρ α ν (nextEps α * ω)
    let t₂ := rchart ρ α ν (nextEps α * (ω + 1))
    (∀ x < α, relLh ρ (relKappa ρ x) < α) ∧
    relKappa ρ α = α ∧
    (ν < t₁ ∧ t₁ < t₂ ∧ t₂ ≤ relLh2 ρ ν ∧ rel2 ρ ν t₁ ∧ rel2 ρ t₁ t₂) ∧
    (∀ β, ρ < β → β < α → (ω : O) ^ β = β → ∀ x y, x < y → rel2 β x y →
      ¬ rchart ρ β (relNuVal ρ (relKappa ρ β) (relLh ρ (relKappa ρ β))
          (relMuVal ρ (relKappa ρ β) (relLh ρ (relKappa ρ β)))) y ≤
        relLh ρ (relKappa ρ β)) := by
  have ⟨hwalls, hfix⟩ := relKappa_fixed_of_mu_lt_below hρ ρα ep hb
    (fun β h1 h2 h3 => hT β h1 h2.le h3) hleast
  obtain ⟨C, W, B, hκlim, hdouble⟩ := bundle_of_bounded_smallIntervals hρ ρα ep hb (hT α ρα le_rfl ep)
  have hhost := relTerminal_host_of_next_le_mu C W B ep hκlim hdouble hbig
  refine ⟨hwalls, hfix, ?_, ?_⟩
  · simpa only [hfix] using hhost
  · intro β ρβ βα epβ x y xy r2 cap
    have hbβ : BoundedExceptions ρ β := fun i hi => hb i (hi.trans βα.le)
    obtain ⟨Cβ, Wβ, Bβ, hκlimβ, hdoubleβ⟩ :=
      bundle_of_bounded_smallIntervals hρ ρβ epβ hbβ (hT β ρβ βα.le epβ)
    exact (hleast β ρβ βα epβ).not_ge
      (next_le_mu_of_relTerminal_host Cβ Wβ Bβ epβ hκlimβ hdoubleβ xy r2 cap)

/-! ### 7. `R1Calculator` sanity checks below `ε₀` -/

-- Check basic `R1Calculator` endpoints for small `R₁` values below `ε₀`
example : R1Calculator.endpoint (.omega) = .add .omega 1 := by decide
example : R1Calculator.endpoint (.add .omega .omega) = .add (.add .omega .omega) 1 := by decide

end LogicUnity.CrossRepo.RelativeMuFirstLevel

#print axioms LogicUnity.CrossRepo.RelativeMuFirstLevel.chart_order_reduction_bar
#print axioms LogicUnity.CrossRepo.RelativeMuFirstLevel.rel_common_offset_rows
#print axioms LogicUnity.CrossRepo.RelativeMuFirstLevel.relNuWidth_strict_power_nonterminal
#print axioms LogicUnity.CrossRepo.RelativeMuFirstLevel.relNuWidth_strict_power_terminal
#print axioms LogicUnity.CrossRepo.RelativeMuFirstLevel.relTerminal_chart_bounds_relative_component
#print axioms LogicUnity.CrossRepo.RelativeMuFirstLevel.relTerminal_host_of_next_le_mu
#print axioms LogicUnity.CrossRepo.RelativeMuFirstLevel.relPowerCap_ridx_and_terminal_lt_next
#print axioms LogicUnity.CrossRepo.RelativeMuFirstLevel.next_le_mu_of_relTerminal_host
#print axioms LogicUnity.CrossRepo.RelativeMuFirstLevel.relLh_lt_next_of_mu_lt
#print axioms LogicUnity.CrossRepo.RelativeMuFirstLevel.relKappa_fixed_of_mu_lt_below
#print axioms LogicUnity.CrossRepo.RelativeMuFirstLevel.relFirstLevel_at_least_mu
