import LogicUnity.CrossRepo.RelativeWallWitness
import LogicUnity.CrossRepo.RelativeWallWitnessWindow
import LogicUnity.CrossRepo.RelativeRowTwoSmallIntervals
import LogicUnity.CrossRepo.DotRelativeOrderReduction

/-! # `ChartHyp ρ α`, `RelBlockLaws`, and unconditional relative-to-relative order reduction at every exceptional index

Discharges open item 1 of `lanes/main/A-EQUALS-C-PLAN.md` (after `A-R1590`, `RelativeWallWitness`):
for any additively indecomposable base `ρ` and any exceptional index `α` (`ρ * ω ^ α = α`,
equivalently an epsilon number strictly above `ρ`) whose strictly smaller exceptional indices have
bounded reach (`∀ i < α, BoundedExceptions ρ i`):

1. `exceptional_hasRelKappa` and `exceptional_double_reach`: `HasRelKappa ρ α` and
   `rel1 ρ (relKappa ρ α) (relKappa ρ α + relKappa ρ α)` hold **without** assuming bounded reach
   at `α` itself (via `RelativeWallWitness.reach_add` applied to `rel1_refl`).
2. `exceptional_witnesses_cofinal` and `exceptional_smallIntervals`: witnessed walls from
   `RelativeWallWitness.recData_of_bounded` are cofinal below `relKappa ρ α`, so
   `RelativeRowTwoSmallIntervals.smallIntervals_of_witnesses` gives `RelSmallIntervals ρ (relKappa ρ α)`.
3. `chartHyp_of_exceptional` and `chartHyp_and_wallSupply_of_exceptional`: all six fields of
   `RelativeOrderReductionExpand.ChartHyp ρ α` (including `dvd1` via `dvd1_of_shift`) together with
   `DotRelativeLocalCompletion.WallSupply ρ α`.
4. `blockLaws_of_exceptional` and `order_reduction_of_exceptional`: when `α` itself has bounded
   reach (`BoundedExceptions ρ α`), `RelBlockLaws ρ (relKappa ρ α) (relLh ρ (relKappa ρ α))`
   holds and Carlson's relative-to-relative order reduction (`DotRelativeOrderReduction.chart_order_reduction`)
   holds on every `ν`-block `ξ ≤ relMuVal` with no extra side hypotheses.
5. `exceptional_iff_double_reach`: for any `0 < α` with `BoundedExceptions ρ α`,
   `rel1 ρ (relKappa ρ α) (relKappa ρ α + relKappa ρ α) ↔ ρ * ω ^ α = α` (the exceptional indices
   are exactly the positive indices with long relative components).
6. `thirdEps_chart_hyp`: unconditional `ChartHyp ρ t ∧ WallSupply ρ t` at the third epsilon number
   `t` above `ρ` (extending `DotRelativeOrderReduction.secondEps_chart_hyp`).
-/

namespace LogicUnity.CrossRepo.RelativeChartHypBounded

open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_refl rel1_le proper_rel1_dvd)
open RnKappaIndex (Min1 IsLh BoundedReach)
open RnCarlson2016Part1Sec2 (AddIndec)
open DotWilkenHeight (relative_first_between)
open RelativeKappaWallRecurrence
open RelativeBelowEpsilon (NextEps)
open RelativeRowTwoSkeleton (RelSmallIntervals RelBlockLaws dvd1_of_shift relMuVal relNuVal)
open RelativeRowTwoLaws (relLh2)
open RelativeRowTwoSmallIntervals (RelWitness smallIntervals_of_witnesses blockLaws_of_witnesses)
open RelativeOrderReductionChart (rchart)
open RelativeOrderReductionExpand (ChartHyp BlockStart)
open DotRelativeWitnessedRecurrence (RecData)
open DotRelativeLocalCompletion (WallSupply)
open DotRelativeOrderReduction (chart_order_reduction skeleton_block_start)
open RelativeWallWitness (BoundedExceptions recData_of_bounded reach_add wallSupply_of_bounded
  boundedExceptions_thirdEps)

/-! ### 1. Exceptional indices are epsilon numbers strictly above `ρ` -/

private theorem add_eq_right_of_addIndec {ρ a : O} (hρ : AddIndec ρ) (ha : a < ρ) :
    a + ρ = ρ := by
  apply le_antisymm _ le_add_self
  refine le_of_forall_lt fun x hx => ?_
  rcases lt_or_ge x a with hxa | hax
  · exact hxa.trans ha
  · have hsub : a + (x - a) = x := Ordinal.add_sub_cancel_of_le hax
    have hlt : x - a < ρ := (add_lt_add_iff_left a).1 (by rw [hsub]; exact hx)
    rw [← hsub]
    exact hρ.2 a (x - a) ha hlt

theorem exceptional_of_later_epsilon {ρ α : O} (hρ : AddIndec ρ) (hρα : ρ < α)
    (heps : (ω : O) ^ α = α) : ρ * (ω : O) ^ α = α := by
  obtain ⟨g, hg⟩ := ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 hρ.2).resolve_left hρ.ne_zero
  dsimp only at hg
  have hgα : g < α := by
    by_contra h
    have hle : α ≤ g := not_lt.1 h
    have h1 : α ≤ ρ := by
      calc α = (ω : O) ^ α := heps.symm
        _ ≤ (ω : O) ^ g := (Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).2 hle
        _ = ρ := hg
    exact hρα.not_ge h1
  have hprinc : AddIndec α := by
    refine ⟨hρ.pos.trans hρα, ?_⟩
    rw [← heps]
    exact Ordinal.isPrincipal_add_omega0_opow α
  rw [← hg, ← Ordinal.opow_add, add_eq_right_of_addIndec hprinc hgα, heps]

theorem exceptional_iff_later_epsilon {ρ α : O} (hρ : AddIndec ρ) :
    ρ * (ω : O) ^ α = α ↔ ρ < α ∧ (ω : O) ^ α = α :=
  ⟨DotRelativeSecondEpsilon.fixed_index_is_later_epsilon hρ,
    fun ⟨h1, h2⟩ => exceptional_of_later_epsilon hρ h1 h2⟩

/-! ### 2. `HasRelKappa`, double reach `κ ≤₁ κ + κ`, and cofinal witnesses at exceptional indices -/

private theorem exceptional_pos_lim {ρ α : O} (hρ : AddIndec ρ) (fix : ρ * (ω : O) ^ α = α) :
    0 < α ∧ (ω : O) ^ α = α ∧ Order.IsSuccLimit α := by
  have p := hρ.pos
  have αpos : 0 < α := by
    have h : 0 < ρ * (ω : O) ^ α := mul_pos p (Ordinal.opow_pos _ Ordinal.omega0_pos)
    rwa [fix] at h
  have eps : (ω : O) ^ α = α :=
    ((Ordinal.le_mul_right _ p).trans_eq fix).antisymm
      (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
  have lim : Order.IsSuccLimit α := by
    have := Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 αpos.ne'
    rwa [eps] at this
  exact ⟨αpos, eps, lim⟩

theorem exceptional_hasRelKappa {ρ α : O} (hρ : AddIndec ρ) (fix : ρ * (ω : O) ^ α = α)
    (hb : ∀ i < α, BoundedExceptions ρ i) : HasRelKappa ρ α := by
  have ⟨_, _, lim⟩ := exceptional_pos_lim hρ fix
  exact hasRelKappa_limit lim fun η hη => (recData_of_bounded hρ η (hb η hη)).1

private theorem exceptional_below_lt {ρ α : O} (hρ : AddIndec ρ) (fix : ρ * (ω : O) ^ α = α)
    (hb : ∀ i < α, BoundedExceptions ρ i) :
    ∀ x < relKappa ρ α, ∃ η < α, x < relKappa ρ η := by
  have ⟨_, _, lim⟩ := exceptional_pos_lim hρ fix
  have hasBelow : ∀ η < α, HasRelKappa ρ η := fun η hη => (recData_of_bounded hρ η (hb η hη)).1
  intro x hx
  by_contra no
  have no' : ∀ η < α, relKappa ρ η ≤ x := fun η h => not_lt.1 fun l => no ⟨η, h, l⟩
  have hle : relKappa ρ α ≤ x := by
    rw [relKappa_limit lim hasBelow]
    exact Ordinal.iSup_le fun η => no' η.1 η.2
  exact hle.not_gt hx

/-- At every exceptional index `α` with bounded earlier exceptional reaches, `κ_α ≤₁ κ_α + κ_α`
holds unconditionally (even without assuming bounded reach at `α`). -/
theorem exceptional_double_reach {ρ α : O} (hρ : AddIndec ρ) (fix : ρ * (ω : O) ^ α = α)
    (hb : ∀ i < α, BoundedExceptions ρ i) :
    rel1 ρ (relKappa ρ α) (relKappa ρ α + relKappa ρ α) := by
  have p := hρ.pos
  have ⟨αpos, _, lim⟩ := exceptional_pos_lim hρ fix
  have below : ∀ η < α, RecData ρ η := fun η hη => recData_of_bounded hρ η (hb η hη)
  have hasBelow : ∀ η < α, HasRelKappa ρ η := fun η hη => (below η hη).1
  have hk : HasRelKappa ρ α := hasRelKappa_limit lim hasBelow
  set K := relKappa ρ α
  have M : Min1 (rel1 ρ) K := relKappa_min1 hk
  have D : ρ ∣ K := (relKappa_dvd_iff hρ α hk).2 ⟨(ω : O) ^ α, fix.symm⟩
  have K0 : 0 < K := αpos.trans_le (le_relKappa hk)
  have below_lt := exceptional_below_lt hρ fix hb
  have roots : ∀ x < K, ∀ t < K,
      ∃ d, ρ ∣ d ∧ Min1 (rel1 ρ) d ∧ x < d ∧ rel1 ρ d (d + t) ∧ d + t < K := by
    intro x hx t ht
    obtain ⟨η₁, h₁, x₁⟩ := below_lt x hx
    obtain ⟨η₂, h₂, t₂⟩ := below_lt t ht
    let β := max η₁ η₂ + 1
    have βi : β < α := lim.add_one_lt (max_lt h₁ h₂)
    let η := ρ * (ω : O) ^ β
    have ηi : η < α := by
      have : ρ * (ω : O) ^ β < ρ * (ω : O) ^ α :=
        (Ordinal.isNormal_mul_right p).strictMono
          ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 βi)
      rwa [fix] at this
    have βη : β ≤ η :=
      (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans (Ordinal.le_mul_right _ p)
    obtain ⟨Hη, bη, -, -, rec⟩ := below η ηi
    have Hβ : HasRelKappa ρ β := hasBelow β βi
    have bβ : BoundedReach (rel1 ρ) (relKappa ρ β) := (below β βi).2.1
    have e : relLh ρ (relKappa ρ η) = relKappa ρ η + relLh ρ (relKappa ρ β) := rec β rfl
    have x_lt : x < relKappa ρ η :=
      x₁.trans_le (relKappa_mono Hη ((le_max_left η₁ η₂).trans (le_self_add.trans βη)))
    have t_lt : t < relLh ρ (relKappa ρ β) :=
      (t₂.trans_le (relKappa_mono Hβ ((le_max_right η₁ η₂).trans le_self_add))).trans_le
        (relKappa_le_relLh p bβ)
    have le_wall : relKappa ρ η + t ≤ relLh ρ (relKappa ρ η) := by
      rw [e]
      exact (add_le_add_iff_left _).2 t_lt.le
    exact ⟨relKappa ρ η, (relKappa_dvd_iff hρ η Hη).2 ⟨_, rfl⟩, relKappa_min1 Hη, x_lt,
      relative_first_between le_self_add le_wall (relLh_spec p bη).1,
      le_wall.trans_lt (relLh_lt_relKappa_of_lt p hk ηi)⟩
  exact reach_add p D M K0 roots (rel1_refl ρ K)

/-- Witnessed walls are cofinal below `relKappa ρ α` at every exceptional index `α` with bounded
earlier exceptional reaches. -/
theorem exceptional_witnesses_cofinal {ρ α : O} (hρ : AddIndec ρ) (fix : ρ * (ω : O) ^ α = α)
    (hb : ∀ i < α, BoundedExceptions ρ i) :
    ∀ γ < relKappa ρ α, ∃ w, γ < w ∧ w < relKappa ρ α ∧ RelWitness ρ w := by
  have hk := exceptional_hasRelKappa hρ fix hb
  intro γ hγ
  obtain ⟨η, hη, hγη⟩ := exceptional_below_lt hρ fix hb γ hγ
  have Rη := recData_of_bounded hρ η (hb η hη)
  refine ⟨relLh ρ (relKappa ρ η), ?_, relLh_lt_relKappa_of_lt hρ.pos hk hη, Rη.2.2.1⟩
  exact hγη.trans_le (relKappa_le_relLh hρ.pos Rη.2.1)

/-! ### 3. `RelSmallIntervals`, `ChartHyp`, `WallSupply`, `RelBlockLaws`, and order reduction -/

theorem exceptional_smallIntervals {ρ α : O} (hρ : AddIndec ρ) (fix : ρ * (ω : O) ^ α = α)
    (hb : ∀ i < α, BoundedExceptions ρ i) :
    RelSmallIntervals ρ (relKappa ρ α) := by
  have ⟨αpos, _, _⟩ := exceptional_pos_lim hρ fix
  have hk := exceptional_hasRelKappa hρ fix hb
  have D : ρ ∣ relKappa ρ α := (relKappa_dvd_iff hρ α hk).2 ⟨(ω : O) ^ α, fix.symm⟩
  have K0 : 0 < relKappa ρ α := αpos.trans_le (le_relKappa hk)
  exact smallIntervals_of_witnesses hρ.pos D K0 (relKappa_min1 hk)
    (exceptional_double_reach hρ fix hb) (exceptional_witnesses_cofinal hρ fix hb)

/-- **`ChartHyp ρ α` at every exceptional index with bounded earlier exceptional reaches.** -/
theorem chartHyp_of_exceptional {ρ α : O} (hρ : AddIndec ρ) (fix : ρ * (ω : O) ^ α = α)
    (hb : ∀ i < α, BoundedExceptions ρ i) : ChartHyp ρ α := by
  have ⟨αpos, _, _⟩ := exceptional_pos_lim hρ fix
  have hk := exceptional_hasRelKappa hρ fix hb
  have D : ρ ∣ relKappa ρ α := (relKappa_dvd_iff hρ α hk).2 ⟨(ω : O) ^ α, fix.symm⟩
  have K0 : 0 < relKappa ρ α := αpos.trans_le (le_relKappa hk)
  have T := exceptional_smallIntervals hρ fix hb
  exact ⟨hρ.pos, hk, αpos, D, T, fun hd h1 => dvd1_of_shift hρ.pos K0 (relKappa_min1 hk) T hd h1⟩

/-- Both `ChartHyp ρ α` and `WallSupply ρ α` at every exceptional index with bounded earlier
exceptional reaches. -/
theorem chartHyp_and_wallSupply_of_exceptional {ρ α : O} (hρ : AddIndec ρ)
    (fix : ρ * (ω : O) ^ α = α) (hb : ∀ i < α, BoundedExceptions ρ i) :
    ChartHyp ρ α ∧ WallSupply ρ α :=
  ⟨chartHyp_of_exceptional hρ fix hb, wallSupply_of_bounded hρ hb⟩

/-- **`RelBlockLaws` at every exceptional index with bounded exceptional reaches up to `α`.** -/
theorem blockLaws_of_exceptional {ρ α : O} (hρ : AddIndec ρ) (fix : ρ * (ω : O) ^ α = α)
    (hb : BoundedExceptions ρ α) :
    RelBlockLaws ρ (relKappa ρ α) (relLh ρ (relKappa ρ α)) := by
  have hb_lt : ∀ i < α, BoundedExceptions ρ i := fun i hi j hj => hb j (hj.trans hi.le)
  have ⟨αpos, _, _⟩ := exceptional_pos_lim hρ fix
  have Rα := recData_of_bounded hρ α hb
  have hk : HasRelKappa ρ α := Rα.1
  have D : ρ ∣ relKappa ρ α := (relKappa_dvd_iff hρ α hk).2 ⟨(ω : O) ^ α, fix.symm⟩
  have K0 : 0 < relKappa ρ α := αpos.trans_le (le_relKappa hk)
  have isL := relLh_spec hρ.pos Rα.2.1
  have dbl : relKappa ρ α + relKappa ρ α ≤ relLh ρ (relKappa ρ α) :=
    isL.2 (exceptional_double_reach hρ fix hb_lt)
  exact blockLaws_of_witnesses hρ.pos D K0 (relKappa_min1 hk) isL dbl
    (exceptional_witnesses_cofinal hρ fix hb_lt)

/-- **Unconditional relative-to-relative order reduction at every exceptional index `α` with
`BoundedExceptions ρ α`**: on every `ν`-block `ξ ≤ relMuVal` of `[relKappa ρ α, relLh ρ (relKappa ρ α)]`,
`rchart ρ α ν` preserves and reflects both `rel1` and `rel2`. -/
theorem order_reduction_of_exceptional {ρ α ξ : O} (hρ : AddIndec ρ) (fix : ρ * (ω : O) ^ α = α)
    (hb : BoundedExceptions ρ α)
    (hξ : ξ ≤ relMuVal ρ (relKappa ρ α) (relLh ρ (relKappa ρ α))) :
    let ν := relNuVal ρ (relKappa ρ α) (relLh ρ (relKappa ρ α)) ξ
    let M := relLh2 ρ ν
    ∀ {a b : O}, 0 < a → rchart ρ α ν b ≤ M →
      (rel1 α a b ↔ rel1 ρ (rchart ρ α ν a) (rchart ρ α ν b)) ∧
      (rel2 α a b ↔ rel2 ρ (rchart ρ α ν a) (rchart ρ α ν b)) := by
  have hb_lt : ∀ i < α, BoundedExceptions ρ i := fun i hi j hj => hb j (hj.trans hi.le)
  have C := chartHyp_of_exceptional hρ fix hb_lt
  have W := wallSupply_of_bounded hρ hb_lt
  have B := blockLaws_of_exceptional hρ fix hb
  dsimp only
  intro a b ha hb'
  exact chart_order_reduction C W (skeleton_block_start hρ.pos B hξ) ha hb'

/-! ### 4. Exact characterization: exceptional indices = positive indices with long components -/

private theorem exists_add_omega0_opow_of_pos (q : O) (hq : 0 < q) :
    ∃ q₀ β : O, q = q₀ + (ω : O) ^ β := by
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    let β := Ordinal.log ω q
    have hpow_pos : (0 : O) < (ω : O) ^ β := Ordinal.opow_pos β Ordinal.omega0_pos
    have hle : (ω : O) ^ β ≤ q := Ordinal.opow_log_le_self ω hq.ne'
    let c := q / (ω : O) ^ β
    let r := q % (ω : O) ^ β
    have hdiv : (ω : O) ^ β * c + r = q := Ordinal.div_add_mod q ((ω : O) ^ β)
    have hr_lt_pow : r < (ω : O) ^ β := Ordinal.mod_lt q hpow_pos.ne'
    have hc_pos : 0 < c := by
      by_contra hc0
      have hc_eq : c = 0 := le_zero_iff.mp (not_lt.mp hc0)
      rw [hc_eq, mul_zero, zero_add] at hdiv
      exact hr_lt_pow.not_ge (hdiv.symm ▸ hle)
    have hc_lt_ω : c < ω := by
      rw [← Ordinal.lt_mul_iff_div_lt hpow_pos.ne']
      simpa [Ordinal.opow_add, Ordinal.opow_one] using
        Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 q
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hc_lt_ω
    rcases eq_zero_or_pos r with hr0 | hrpos
    · have hn_pos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp at hn; exact absurd hn hc_pos.ne'
        · exact hpos
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      refine ⟨(ω : O) ^ β * (m : O), β, ?_⟩
      rw [← hdiv, hr0, add_zero, hn, Nat.cast_succ, mul_add, mul_one]
    · have hrlt : r < q := hr_lt_pow.trans_le hle
      obtain ⟨r₀, γ, hr_eq⟩ := ih r hrlt hrpos
      exact ⟨(ω : O) ^ β * c + r₀, γ, by rw [← hdiv, hr_eq, add_assoc]⟩

private theorem not_dvd_mul_add_of_pos_lt {ρ q₀ r : O} (hr0 : 0 < r) (hrρ : r < ρ) :
    ¬ ρ ∣ ρ * q₀ + r := by
  rintro ⟨c, hc⟩
  rcases le_or_gt c q₀ with hle | hgt
  · have h1 : ρ * c ≤ ρ * q₀ := mul_le_mul_right hle ρ
    have h2 : ρ * q₀ < ρ * q₀ + r := lt_add_of_pos_right _ hr0
    exact (h1.trans_lt h2).ne hc.symm
  · have h1 : q₀ + 1 ≤ c := Order.add_one_le_of_lt hgt
    have h2 : ρ * q₀ + r < ρ * (q₀ + 1) := by
      rw [mul_add, mul_one]; exact (add_lt_add_iff_left _).2 hrρ
    have h3 : ρ * (q₀ + 1) ≤ ρ * c := mul_le_mul_right h1 ρ
    exact (h2.trans_le h3).ne hc

private theorem exists_add_one_of_not_isSuccLimit {r : O} (hr0 : 0 < r)
    (hlim : ¬ Order.IsSuccLimit r) : ∃ s : O, r = s + 1 := by
  by_contra h
  apply hlim
  refine ⟨not_isMin_iff.2 ⟨0, hr0⟩, fun s hcov => h ⟨s, ?_⟩⟩
  exact le_antisymm
    (not_lt.1 fun hlt => hcov.2 (lt_add_one s) hlt)
    (Order.add_one_le_of_lt hcov.1)

private theorem relKappa_mul_add_rem {ρ q₀ : O} (hρ : AddIndec ρ)
    (hb : ∀ i < ρ * (q₀ + 1), BoundedExceptions ρ i) :
    ∀ r < ρ, 0 < r →
      relKappa ρ (ρ * q₀ + r) = relLh ρ (relKappa ρ (ρ * q₀)) + r := by
  set W := relLh ρ (relKappa ρ (ρ * q₀))
  have h0_lt : ρ * q₀ < ρ * (q₀ + 1) := by
    rw [mul_add, mul_one]; exact lt_add_of_pos_right _ hρ.pos
  have R0 := recData_of_bounded hρ (ρ * q₀) (hb _ h0_lt)
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro hrρ hr0
    have hidx_lt : ρ * q₀ + r < ρ * (q₀ + 1) := by
      rw [mul_add, mul_one]; exact (add_lt_add_iff_left _).2 hrρ
    by_cases hlim : Order.IsSuccLimit r
    · have hlim_idx : Order.IsSuccLimit (ρ * q₀ + r) := Ordinal.isSuccLimit_add (ρ * q₀) hlim
      have hasBelow : ∀ η < ρ * q₀ + r, HasRelKappa ρ η := fun η hη =>
        (recData_of_bounded hρ η (hb η (hη.trans hidx_lt))).1
      rw [relKappa_limit hlim_idx hasBelow]
      apply le_antisymm
      · refine Ordinal.iSup_le fun ⟨η, hη⟩ => ?_
        dsimp only
        rcases le_or_gt η (ρ * q₀) with hle | hgt
        · calc relKappa ρ η ≤ relKappa ρ (ρ * q₀) := relKappa_mono R0.1 hle
            _ ≤ W := relKappa_le_relLh hρ.pos R0.2.1
            _ ≤ W + r := le_self_add
        · set s := η - ρ * q₀
          have hs_eq : ρ * q₀ + s = η := Ordinal.add_sub_cancel_of_le hgt.le
          have hs0 : 0 < s := (add_lt_add_iff_left (ρ * q₀)).1 (by rw [add_zero, hs_eq]; exact hgt)
          have hsr : s < r := (add_lt_add_iff_left (ρ * q₀)).1 (by rw [hs_eq]; exact hη)
          rw [← hs_eq, ih s hsr (hsr.trans hrρ) hs0]
          exact (add_le_add_iff_left W).2 hsr.le
      · refine le_of_forall_lt fun x hx => ?_
        rcases le_or_gt x W with hxW | hWx
        · have h1r : (1 : O) < r := by
            have h01 : (0 : O) < r := hr0
            simpa [Order.succ_eq_add_one] using hlim.succ_lt h01
          have h1lt : ρ * q₀ + 1 < ρ * q₀ + r := (add_lt_add_iff_left _).2 h1r
          calc x ≤ W := hxW
            _ < W + 1 := lt_add_one W
            _ = relKappa ρ (ρ * q₀ + 1) := (relKappa_succ hρ.pos R0.1 R0.2.1).symm
            _ ≤ ⨆ η : Set.Iio (ρ * q₀ + r), relKappa ρ η.1 :=
                Ordinal.le_iSup (fun η : Set.Iio (ρ * q₀ + r) => relKappa ρ η.1) ⟨ρ * q₀ + 1, h1lt⟩
        · set s := x - W
          have hs_eq : W + s = x := Ordinal.add_sub_cancel_of_le hWx.le
          have hs0 : 0 < s := (add_lt_add_iff_left W).1 (by rw [add_zero, hs_eq]; exact hWx)
          have hsr : s < r := (add_lt_add_iff_left W).1 (by rw [hs_eq]; exact hx)
          have hs1r : s + 1 < r := hlim.add_one_lt hsr
          have hs1lt : ρ * q₀ + (s + 1) < ρ * q₀ + r := (add_lt_add_iff_left _).2 hs1r
          calc x = W + s := hs_eq.symm
            _ < W + (s + 1) := (add_lt_add_iff_left W).2 (lt_add_one s)
            _ = relKappa ρ (ρ * q₀ + (s + 1)) :=
                (ih (s + 1) hs1r (hs1r.trans hrρ) (hs0.trans (lt_add_one s))).symm
            _ ≤ ⨆ η : Set.Iio (ρ * q₀ + r), relKappa ρ η.1 :=
                Ordinal.le_iSup (fun η : Set.Iio (ρ * q₀ + r) => relKappa ρ η.1)
                  ⟨ρ * q₀ + (s + 1), hs1lt⟩
    · obtain ⟨s, rfl⟩ := exists_add_one_of_not_isSuccLimit hr0 hlim
      rcases eq_zero_or_pos s with rfl | hs0
      · rw [zero_add]
        exact relKappa_succ hρ.pos R0.1 R0.2.1
      · have hsρ : s < ρ := (lt_add_one s).trans hrρ
        have hs_lt : ρ * q₀ + s < ρ * (q₀ + 1) := by
          rw [mul_add, mul_one]; exact (add_lt_add_iff_left _).2 hsρ
        have Rs := recData_of_bounded hρ (ρ * q₀ + s) (hb _ hs_lt)
        have hnd : ¬ ρ ∣ relKappa ρ (ρ * q₀ + s) := by
          rw [relKappa_dvd_iff hρ _ Rs.1]
          exact not_dvd_mul_add_of_pos_lt hs0 hsρ
        have hlh : relLh ρ (relKappa ρ (ρ * q₀ + s)) = relKappa ρ (ρ * q₀ + s) :=
          relLh_eq_of_isLh (rel_isLh_self_of_not_dvd hρ.pos hnd)
        rw [← add_assoc, relKappa_succ hρ.pos Rs.1 Rs.2.1, hlh, ih s (lt_add_one s) hsρ hs0, add_assoc]

private theorem relLh_succ_mul_eq_self {ρ q₀ : O} (hρ : AddIndec ρ)
    (hb : BoundedExceptions ρ (ρ * (q₀ + 1))) :
    relLh ρ (relKappa ρ (ρ * (q₀ + 1))) = relKappa ρ (ρ * (q₀ + 1)) := by
  have hb_lt : ∀ i < ρ * (q₀ + 1), BoundedExceptions ρ i := fun i hi j hj => hb j (hj.trans hi.le)
  set W := relLh ρ (relKappa ρ (ρ * q₀))
  have h0_lt : ρ * q₀ < ρ * (q₀ + 1) := by
    rw [mul_add, mul_one]; exact lt_add_of_pos_right _ hρ.pos
  have R0 := recData_of_bounded hρ (ρ * q₀) (hb_lt _ h0_lt)
  obtain ⟨g, hg⟩ := ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 hρ.2).resolve_left hρ.ne_zero
  dsimp only at hg
  rcases eq_zero_or_pos g with rfl | hg0
  · have hρ1 : ρ = 1 := by rw [← hg, Ordinal.opow_zero]
    have R0' : RecData 1 q₀ := by simpa [hρ1] using R0
    rw [hρ1, one_mul, relKappa_succ zero_lt_one R0'.1 R0'.2.1]
    have h1 : (1 : O) * (relLh 1 (relKappa 1 q₀) + 1) = relLh 1 (relKappa 1 q₀) + 1 := one_mul _
    rw [← h1]
    exact relLh_eq_of_isLh (rel_isLh_succ_mul zero_lt_one)
  · have hlimρ : Order.IsSuccLimit ρ := by
      rw [← hg]; exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hg0.ne'
    have hlim_idx : Order.IsSuccLimit (ρ * (q₀ + 1)) := by
      rw [mul_add, mul_one]; exact Ordinal.isSuccLimit_add (ρ * q₀) hlimρ
    have hasBelow : ∀ η < ρ * (q₀ + 1), HasRelKappa ρ η := fun η hη =>
      (recData_of_bounded hρ η (hb_lt η hη)).1
    have hK_eq : relKappa ρ (ρ * (q₀ + 1)) = W + ρ := by
      rw [relKappa_limit hlim_idx hasBelow]
      apply le_antisymm
      · refine Ordinal.iSup_le fun ⟨η, hη⟩ => ?_
        dsimp only
        rcases le_or_gt η (ρ * q₀) with hle | hgt
        · calc relKappa ρ η ≤ relKappa ρ (ρ * q₀) := relKappa_mono R0.1 hle
            _ ≤ W := relKappa_le_relLh hρ.pos R0.2.1
            _ ≤ W + ρ := le_self_add
        · set s := η - ρ * q₀
          have hs_eq : ρ * q₀ + s = η := Ordinal.add_sub_cancel_of_le hgt.le
          have hs0 : 0 < s := (add_lt_add_iff_left (ρ * q₀)).1 (by rw [add_zero, hs_eq]; exact hgt)
          have hsρ : s < ρ := by
            rw [mul_add, mul_one] at hη
            exact (add_lt_add_iff_left (ρ * q₀)).1 (by rw [hs_eq]; exact hη)
          rw [← hs_eq, relKappa_mul_add_rem hρ hb_lt s hsρ hs0]
          exact (add_le_add_iff_left W).2 hsρ.le
      · refine le_of_forall_lt fun x hx => ?_
        rcases le_or_gt x W with hxW | hWx
        · have h1ρ : (1 : O) < ρ := by
            simpa [Order.succ_eq_add_one] using hlimρ.succ_lt hρ.pos
          have h1lt : ρ * q₀ + 1 < ρ * (q₀ + 1) := by
            rw [mul_add, mul_one]; exact (add_lt_add_iff_left _).2 h1ρ
          calc x ≤ W := hxW
            _ < W + 1 := lt_add_one W
            _ = relKappa ρ (ρ * q₀ + 1) := (relKappa_succ hρ.pos R0.1 R0.2.1).symm
            _ ≤ ⨆ η : Set.Iio (ρ * (q₀ + 1)), relKappa ρ η.1 :=
                Ordinal.le_iSup (fun η : Set.Iio (ρ * (q₀ + 1)) => relKappa ρ η.1) ⟨ρ * q₀ + 1, h1lt⟩
        · set s := x - W
          have hs_eq : W + s = x := Ordinal.add_sub_cancel_of_le hWx.le
          have hs0 : 0 < s := (add_lt_add_iff_left W).1 (by rw [add_zero, hs_eq]; exact hWx)
          have hsρ : s < ρ := (add_lt_add_iff_left W).1 (by rw [hs_eq]; exact hx)
          have hs1ρ : s + 1 < ρ := hlimρ.add_one_lt hsρ
          have hs1lt : ρ * q₀ + (s + 1) < ρ * (q₀ + 1) := by
            rw [mul_add, mul_one]; exact (add_lt_add_iff_left _).2 hs1ρ
          calc x = W + s := hs_eq.symm
            _ < W + (s + 1) := (add_lt_add_iff_left W).2 (lt_add_one s)
            _ = relKappa ρ (ρ * q₀ + (s + 1)) :=
                (relKappa_mul_add_rem hρ hb_lt (s + 1) hs1ρ (hs0.trans (lt_add_one s))).symm
            _ ≤ ⨆ η : Set.Iio (ρ * (q₀ + 1)), relKappa ρ η.1 :=
                Ordinal.le_iSup (fun η : Set.Iio (ρ * (q₀ + 1)) => relKappa ρ η.1)
                  ⟨ρ * q₀ + (s + 1), hs1lt⟩
    have hW_add : W + ρ = ρ * (W / ρ + 1) := by
      have hdiv : ρ * (W / ρ) + W % ρ = W := Ordinal.div_add_mod W ρ
      have hrem : W % ρ < ρ := Ordinal.mod_lt W hρ.pos.ne'
      calc W + ρ = ρ * (W / ρ) + W % ρ + ρ := by rw [hdiv]
        _ = ρ * (W / ρ) + (W % ρ + ρ) := add_assoc _ _ _
        _ = ρ * (W / ρ) + ρ := by rw [add_eq_right_of_addIndec hρ hrem]
        _ = ρ * (W / ρ + 1) := by rw [mul_add, mul_one]
    rw [hK_eq, hW_add]
    exact relLh_eq_of_isLh (rel_isLh_succ_mul hρ.pos)

/-- **Exact characterization of long relative components:** for any additively indecomposable `ρ`
and any `0 < α` with `BoundedExceptions ρ α`, `relKappa ρ α` reaches `relKappa ρ α + relKappa ρ α`
iff `α` is an exceptional index (`ρ * ω ^ α = α`). -/
theorem exceptional_iff_double_reach {ρ α : O} (hρ : AddIndec ρ) (hα : 0 < α)
    (hb : BoundedExceptions ρ α) :
    rel1 ρ (relKappa ρ α) (relKappa ρ α + relKappa ρ α) ↔ ρ * (ω : O) ^ α = α := by
  constructor
  · intro hdbl
    by_contra hne
    have Rα := recData_of_bounded hρ α hb
    have hk : HasRelKappa ρ α := Rα.1
    set K := relKappa ρ α
    have K0 : 0 < K := hα.trans_le (le_relKappa hk)
    have hK_dvd : ρ ∣ K := proper_rel1_dvd hρ.pos (lt_add_of_pos_right K K0) hdbl
    have hα_dvd : ρ ∣ α := (relKappa_dvd_iff hρ α hk).1 hK_dvd
    obtain ⟨q, rfl⟩ := hα_dvd
    have hq0 : 0 < q := by
      by_contra h
      have hq : q = 0 := le_zero_iff.mp (not_lt.mp h)
      rw [hq, mul_zero] at hα
      exact lt_irrefl 0 hα
    obtain ⟨q₀, β, hq⟩ := exists_add_omega0_opow_of_pos q hq0
    rcases eq_zero_or_pos β with rfl | hβ0
    · rw [Ordinal.opow_zero] at hq
      subst hq
      have hlh := relLh_succ_mul_eq_self hρ hb
      have hle : K + K ≤ relLh ρ K := (relLh_spec hρ.pos Rα.2.1).2 hdbl
      rw [hlh] at hle
      exact (lt_add_of_pos_right K K0).not_ge hle
    · have hrec : relLh ρ K = K + relLh ρ (relKappa ρ β) := Rα.2.2.2.1 q₀ β hβ0 (by rw [hq])
      have hβ_le : β ≤ ρ * q := calc
        β ≤ (ω : O) ^ β := Ordinal.right_le_opow β Ordinal.one_lt_omega0
        _ ≤ q₀ + (ω : O) ^ β := le_add_self
        _ = q := hq.symm
        _ ≤ ρ * q := Ordinal.le_mul_right q hρ.pos
      have hβ_lt : β < ρ * q := by
        refine lt_of_le_of_ne hβ_le fun heq => hne ?_
        have h1 : ρ * (ω : O) ^ (ρ * q) ≤ ρ * q := by
          calc ρ * (ω : O) ^ (ρ * q) = ρ * (ω : O) ^ β := by rw [heq]
            _ ≤ ρ * (q₀ + (ω : O) ^ β) := mul_le_mul_right le_add_self ρ
            _ = ρ * q := by rw [hq]
        have h2 : ρ * q ≤ ρ * (ω : O) ^ (ρ * q) :=
          mul_le_mul_right ((Ordinal.le_mul_right q hρ.pos).trans
            (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)) ρ
        exact le_antisymm h1 h2
      have hlt : relLh ρ (relKappa ρ β) < K := relLh_lt_relKappa_of_lt hρ.pos hk hβ_lt
      have hle : K + K ≤ relLh ρ K := (relLh_spec hρ.pos Rα.2.1).2 hdbl
      rw [hrec] at hle
      exact ((add_lt_add_iff_left K).2 hlt).not_ge hle
  · intro fix
    exact exceptional_double_reach hρ fix fun i hi j hj => hb j (hj.trans hi.le)

/-! ### 5. Unconditional third-epsilon instance -/

/-- **Unconditional `ChartHyp ρ t ∧ WallSupply ρ t` at the third epsilon number `t` above `ρ`.**
Extends `DotRelativeOrderReduction.secondEps_chart_hyp` with no reach hypothesis. -/
theorem thirdEps_chart_hyp {ρ d e t : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (K : NextEps e t) :
    ChartHyp ρ t ∧ WallSupply ρ t := by
  have hfix : ρ * (ω : O) ^ t = t :=
    exceptional_of_later_epsilon hρ (H.1.trans (J.1.trans K.1)) K.2.1
  exact chartHyp_and_wallSupply_of_exceptional hρ hfix
    fun i hi => boundedExceptions_thirdEps hρ H J K hi

end LogicUnity.CrossRepo.RelativeChartHypBounded

#print axioms LogicUnity.CrossRepo.RelativeChartHypBounded.exceptional_iff_later_epsilon
#print axioms LogicUnity.CrossRepo.RelativeChartHypBounded.exceptional_hasRelKappa
#print axioms LogicUnity.CrossRepo.RelativeChartHypBounded.exceptional_double_reach
#print axioms LogicUnity.CrossRepo.RelativeChartHypBounded.exceptional_witnesses_cofinal
#print axioms LogicUnity.CrossRepo.RelativeChartHypBounded.exceptional_smallIntervals
#print axioms LogicUnity.CrossRepo.RelativeChartHypBounded.chartHyp_of_exceptional
#print axioms LogicUnity.CrossRepo.RelativeChartHypBounded.chartHyp_and_wallSupply_of_exceptional
#print axioms LogicUnity.CrossRepo.RelativeChartHypBounded.blockLaws_of_exceptional
#print axioms LogicUnity.CrossRepo.RelativeChartHypBounded.order_reduction_of_exceptional
#print axioms LogicUnity.CrossRepo.RelativeChartHypBounded.exceptional_iff_double_reach
#print axioms LogicUnity.CrossRepo.RelativeChartHypBounded.thirdEps_chart_hyp
