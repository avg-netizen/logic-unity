import LogicUnity.CrossRepo.HeightAllLevelTowerBridge
import LogicUnity.CrossRepo.DotLinkSixRelativeFirstFixed
import LogicUnity.CrossRepo.HeightStopsNextEpsIter
import LogicUnity.CrossRepo.Wilken2021W22Witness
import LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand
import R1Calculator

/-!
# WILKEN-BRIDGE: All-Base Relative First Band — Unconditional Native `relKappa`/`relMuAt`/`relNuVal`
Agreement on Successor Epsilons & Finite Ladders, All-Base Wilken First Veblen Band `relPhiTwo τ`,
and Exact First-Band Native-vs-Wilken Reduction

Advances `ROADMAP.md` Queue #2 (**WILKEN-BRIDGE**) from base `τ = 1` (`DotWilkenBridgeWilkenFirstBand`,
`DotWilkenBridgeFirstNu`) and conditional successor epsilons (`DotWilkenBridgeRelativeMu`) to
**every Wilken base `τ ∈ E₁`** (`τ = 1 ∨ IsEps τ`).

### Main Results (all sorry-free, zero `native_decide`, standard axioms only)

1. **Unconditional All-Base Native Fixedness & Sub-Threshold Bounds Below `firstIndex τ p 1`
   (arbitrary `AddIndec τ`, no `BoundedExceptions` assumption):**
   - `relMuAt_lt_nextEps_of_eps_lt_firstIndex_one`: every epsilon `β ∈ (τ, firstIndex τ p 1)`
     satisfies `relMuAt τ β < nextEps β`.
   - `relKappa_eq_self_of_eps_le_firstIndex_one`: every epsilon `α ∈ (τ, firstIndex τ p 1]`
     satisfies `BoundedExceptions τ α`, `∀ x < α, relLh τ (relKappa τ x) < α`, and
     `relKappa τ α = α`.
   - `relLh_lt_nextEps_of_eps_lt_firstIndex_one`: every epsilon `α ∈ (τ, firstIndex τ p 1)`
     satisfies `relLh τ α < nextEps α`.

2. **All-Base Native `relNuVal` Closed Form at `relMuAt = ω` & Unconditional Successor-Epsilon
   `WILKEN-BRIDGE`:**
   - `relNuVal_full_at_mu_omega`: for any `AddIndec τ`, epsilon `α > τ`, `BoundedExceptions τ α`,
     and `relMuAt τ α = ω`, `relNuVal τ K L b = K * (1 + b)` for every `b ≤ ω` (generalizing
     `DotWilkenBridgeFirstNu.native_nu_full_at_mu_omega` to all bases `τ`).
   - `relLh_bounds_at_mu_omega`: under the same hypotheses,
     `K * ω ≤ L ∧ L < relLh2 τ (K * ω) + K`.
   - `relMuAt_eq_muBase_nextEps_unconditional`: for every `τ ∈ E₁` and every `β` with
     `τ ≤ β`, `β < firstIndex τ p 1`, and `β < infOp τ`, unconditionally (no `BoundedExceptions`
     hypothesis): `nextEps β < firstIndex τ p 1`, `relKappa τ (nextEps β) = nextEps β`,
     `relMuAt τ (nextEps β) = ω`, `relMuAt τ (nextEps β) = muBase τ (nextEps β)`, and
     `∀ b ≤ ω, relNuVal τ (nextEps β) (relLh τ (nextEps β)) b = nextEps β * (1 + b)`.

3. **All-Base Wilken First Veblen Band (`relPhiTwo τ := thetaLim (baseΩ τ) 0 (baseΩ τ 1 * 2)`):**
   - `relEpsAbove τ η := nextEpsIter (relTowerID τ 0) η` enumerates all epsilons strictly above `τ`.
   - `relPhiTwo_spec`: for every `τ ∈ E₁`, `IsEps (relPhiTwo τ)` and
     `relTowerID τ 0 < relPhiTwo τ < relTowerID τ 1 < infOp τ`.
   - `thetaLim_relFirstBand`: for every `τ ∈ E₁` and every `η < relPhiTwo τ`,
     `thetaLim (baseΩ τ) 0 (baseΩ τ 1 + η) = relEpsAbove τ η`.
   - `relPhiTwo_isLeast_fixed_point`: `relPhiTwo τ` is the exact least fixed point of
     `η ↦ relEpsAbove τ η`.
   - `muBase_eq_omega_below_relPhiTwo`: for every `τ ∈ E₁` and every epsilon `α ∈ (τ, relPhiTwo τ)`,
     `muBase τ α = ω`.
   - `muBase_relPhiTwo_mul_nat`: for every `τ ∈ E₁` and every `n : ℕ`,
     `muBase τ (thetaLim (baseΩ τ) 0 (baseΩ τ 1 * (n + 1 : ℕ))) = ω ^ ((n + 1 : ℕ) : O)`.
   - `muBase_relPhiTwo` and `relPhiTwo_isLeast_muBase_gt_omega`: `muBase τ (relPhiTwo τ) = ω ^ 2`,
     and `relPhiTwo τ` is the exact least epsilon `α ∈ (τ, infOp τ)` with `ω < muBase τ α`.

4. **Coupled Native-vs-Wilken All-Base First-Band Bridge:**
   - `rel_mu_bridge_finite_eps_ladder`: for every `τ ∈ E₁` and every `n : ℕ`, setting
     `e_n := nextEps^[n] (relTowerID τ 0)`, unconditionally:
     `e_n < firstIndex τ p 1`, `e_n < relPhiTwo τ`, `e_n < relTowerID τ 1`,
     `relKappa τ e_n = e_n`, `relMuAt τ e_n = ω = muBase τ e_n`, and
     `∀ b ≤ ω, relNuVal τ e_n (relLh τ e_n) b = e_n * (1 + b)`.
   - `rel_mu_bridge_below_relPhiTwo_iff`: for every `τ ∈ E₁` and every epsilon `α` with
     `τ < α`, `α < relPhiTwo τ`, and `α < firstIndex τ p 1`, unconditionally
     `muBase τ α = ω ≤ relMuAt τ α` and `relMuAt τ α = muBase τ α ↔ relMuAt τ α ≤ ω`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2)
open RnCarlson2016Part1Sec2 (AddIndec)
open RelativeKappaWallRecurrence
open RelativeRowTwoSkeleton RelativeRowTwoLaws RelativeWallWitness RelativeChartHypBounded
open RelativeOrderReductionChart (rchart)
open RelativeMuFirstLevel
open DotWilkenHeight (RelativeChainTop nativeChainLast rel2_refl relative_second_trans)
open DotLinkSixCanonicalChains (firstTop firstTop_spec firstIndex firstIndex_spec)
open DotLinkSixRelativeWall (least_relative_chain_is_witnessed_wall)
open DotLinkSixRelativeThresholdLeast (relMuAt)
open DotLinkSixLimitHosts
  (firstIndex_base_epsilon bounded_at_firstIndex firstIndex_succ_gt_nextEps
   firstIndex_succ_gt_finite_epsilon_ladder)
open DotWilkenBridgeRelativeMu (omega_le_relative_mu relative_mu_eq_omega_at_nextEps
  relative_mu_bridge_nextEps)
open DotSecondEpsilonExactMu (finite_relative_nu)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open HeightStopsNextEpsIter
  (nextEpsIter nextEpsIter_zero nextEpsIter_add_one nextEpsIter_limit
   nextEpsIter_strictMono nextEpsIter_monotone le_nextEpsIter nextEpsIter_isEps
   nextEpsIter_nat_eq_iterate)
open HeightRelBaseWilkenMuTower
  (relTowerID relTowerID_one_eq_towerID relTowerID_zero_of_eps isEps_relTowerID lt_relTowerID
   relTowerID_lt_infOp nest_lt_thetaLimSup_of_ladder thetaSup_eq_thetaLim_nest_of_ladder
   not_sub_nest_of_lt_Omega_one_of_ladder)
open HeightAllLevelTowerBridge
  (firstIndex_zero_eq_relTowerID_zero nextEps_one_eq_eps0)
open Wilken2021W22Witness (theta0_data theta0_argD low_theta_eq_opow)
open RelativeBelowEpsilonCaps (addIndec_of_eps)
open RelativeEdgeStops (addIndec_one)

noncomputable section

/-- Every `τ ∈ E₁` (`τ = 1 ∨ IsEps τ`) is additively indecomposable (`AddIndec τ`). -/
theorem addIndec_of_isE1 {τ : O} (hτ : IsE1 τ) : AddIndec τ := by
  rcases hτ with rfl | heps
  · exact addIndec_one
  · exact addIndec_of_eps heps

/-! ### 1. Unconditional all-base native fixedness & sub-threshold bounds below `firstIndex τ p 1` -/

section NativeBelowFirstIndexOne

/-- Every epsilon `β` with `τ < β < firstIndex τ p 1` satisfies `relMuAt τ β < nextEps β`
unconditionally (no `BoundedExceptions` assumption needed). -/
theorem relMuAt_lt_nextEps_of_eps_lt_firstIndex_one {τ β : O} (p : AddIndec τ)
    (hτβ : τ < β) (hβα : β < firstIndex τ p 1) (hβep : (ω : O) ^ β = β) :
    relMuAt τ β < nextEps β := by
  let α := firstIndex τ p 1
  let t := firstTop τ 1
  have T := firstTop_spec p.pos 1
  obtain ⟨Kα, rootα, _⟩ := firstIndex_spec τ p 1
  have wall : RnKappaIndex.IsLh (rel1 τ) (relKappa τ α) t :=
    rootα.symm ▸ (least_relative_chain_is_witnessed_wall p.pos T).1
  have bdα : BoundedExceptions τ α := bounded_at_firstIndex p 1
  have bdβ : BoundedExceptions τ β := fun i hi => bdα i (hi.trans hβα.le)
  have hTβ : RelSmallIntervals τ (relKappa τ β) :=
    (chartHyp_of_exceptional p (exceptional_of_later_epsilon p hτβ hβep)
      (fun i hi j hj => bdβ j (hj.trans hi.le))).T
  by_contra! hbig
  let L := relLh τ (relKappa τ β)
  obtain ⟨C, W, B, lim, double⟩ := bundle_of_bounded_smallIntervals p hτβ hβep bdβ hTβ
  obtain ⟨p01, p12, upper, R01, R12⟩ := relTerminal_host_of_next_le_mu C W B hβep lim double hbig
  let v := relNuVal τ (relKappa τ β) L (relMuVal τ (relKappa τ β) L)
  let f : Fin 3 → O := ![v, rchart τ β v (nextEps β * ω), rchart τ β v (nextEps β * (ω + 1))]
  have hs : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i <;> assumption
  have hee : ∀ i j, i ≤ j → rel2 τ (f i) (f j) := by
    intro i j ij
    fin_cases i <;> fin_cases j <;>
      first | exact rel2_refl _ _ | exact R01 | exact R12 |
        exact relative_second_trans p.pos R01 R12 | exact (by decide : ¬(_ : Fin 3) ≤ _).elim ij
  have hq : RelativeChainTop τ 1 (f nativeChainLast) := ⟨f, hs, hee, rfl⟩
  have htU : t ≤ f nativeChainLast := T.2 hq
  have hU : f nativeChainLast ≤ L := upper.trans (nuVal_le_lh2_le_L p.pos B le_rfl).2.1
  have hsep : L < relKappa τ α := relLh_lt_relKappa_of_lt p.pos Kα hβα
  exact (hsep.trans_le (DotAnswerCoreWall.rel1_le wall.1)).not_ge (htU.trans hU)

/-- Every epsilon `α` with `τ < α ≤ firstIndex τ p 1` unconditionally satisfies
`BoundedExceptions τ α`, `∀ x < α, relLh τ (relKappa τ x) < α`, and `relKappa τ α = α`. -/
theorem relKappa_eq_self_of_eps_le_firstIndex_one {τ α : O} (p : AddIndec τ)
    (hτα : τ < α) (hαle : α ≤ firstIndex τ p 1) (hαep : (ω : O) ^ α = α) :
    BoundedExceptions τ α ∧
    (∀ x < α, relLh τ (relKappa τ x) < α) ∧
    relKappa τ α = α := by
  have bdα : BoundedExceptions τ α := fun i hi => bounded_at_firstIndex p 1 i (hi.trans hαle)
  have hT : ∀ β, τ < β → β < α → (ω : O) ^ β = β → RelSmallIntervals τ (relKappa τ β) :=
    fun β hτβ hβα hβep =>
      (chartHyp_of_exceptional p (exceptional_of_later_epsilon p hτβ hβep)
        (fun i hi j hj => bdα j (hj.trans (hi.le.trans hβα.le)))).T
  have hμ : ∀ β, τ < β → β < α → (ω : O) ^ β = β → relMuAt τ β < nextEps β :=
    fun β hτβ hβα hβep => relMuAt_lt_nextEps_of_eps_lt_firstIndex_one p hτβ (hβα.trans_le hαle) hβep
  obtain ⟨hwalls, hfix⟩ := relKappa_fixed_of_mu_lt_below p hτα hαep bdα hT hμ
  exact ⟨bdα, hwalls, hfix⟩

/-- Every epsilon `α` with `τ < α < firstIndex τ p 1` unconditionally has
`relLh τ α < nextEps α`. -/
theorem relLh_lt_nextEps_of_eps_lt_firstIndex_one {τ α : O} (p : AddIndec τ)
    (hτα : τ < α) (hαlt : α < firstIndex τ p 1) (hαep : (ω : O) ^ α = α) :
    relLh τ α < nextEps α := by
  obtain ⟨bdα, _, hfix⟩ := relKappa_eq_self_of_eps_le_firstIndex_one p hτα hαlt.le hαep
  have hT : RelSmallIntervals τ (relKappa τ α) :=
    (chartHyp_of_exceptional p (exceptional_of_later_epsilon p hτα hαep)
      (fun i hi j hj => bdα j (hj.trans hi.le))).T
  obtain ⟨C, W, B, lim, dbl⟩ := bundle_of_bounded_smallIntervals p hτα hαep bdα hT
  have hμlt : relMuAt τ α < nextEps α :=
    relMuAt_lt_nextEps_of_eps_lt_firstIndex_one p hτα hαlt hαep
  have hκlt : relKappa τ α < nextEps α := hfix.symm ▸ lt_nextEps α
  have hL := relLh_lt_next_of_mu_lt C W B hαep lim dbl hκlt hμlt
  rwa [hfix] at hL

end NativeBelowFirstIndexOne

/-! ### 2. Exact all-base native `relNuVal` at `relMuAt = ω` & unconditional successor-epsilon bridge -/

section RelativeNuAndSuccessorBridge

/-- **All-base native `relNuVal` closed form at `relMuAt τ α = ω`:**
generalizes `DotWilkenBridgeFirstNu.native_nu_full_at_mu_omega` from base `1` to every
`AddIndec τ`. For any epsilon `α > τ` with `BoundedExceptions τ α` and `relMuAt τ α = ω`,
`relNuVal τ K L b = K * (1 + b)` for every `b ≤ ω`. -/
theorem relNuVal_full_at_mu_omega {τ α b : O} (p : AddIndec τ)
    (hτα : τ < α) (hαep : (ω : O) ^ α = α) (bd : BoundedExceptions τ α)
    (hμ : relMuAt τ α = ω) (hb : b ≤ ω) :
    relNuVal τ (relKappa τ α) (relLh τ (relKappa τ α)) b = relKappa τ α * (1 + b) := by
  let K := relKappa τ α
  let L := relLh τ K
  have hT : RelSmallIntervals τ K :=
    (chartHyp_of_exceptional p (exceptional_of_later_epsilon p hτα hαep)
      (fun i hi j hj => bd j (hj.trans hi.le))).T
  obtain ⟨_, _, B, _, _⟩ := bundle_of_bounded_smallIntervals p hτα hαep bd hT
  have hμ' : relMuVal τ K L = ω := hμ
  rcases hb.eq_or_lt with rfl | hlt
  · rw [Ordinal.one_add_omega0]
    rw [relNuVal_isLimit_eq_iSup p.pos B Ordinal.isSuccLimit_omega0 hμ'.ge]
    apply le_antisymm
    · refine Ordinal.iSup_le fun x => ?_
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 x.2
      have hnle : (n : O) ≤ relMuVal τ K L := by rw [hμ']; exact (Ordinal.natCast_lt_omega0 n).le
      rw [hn, finite_relative_nu p.pos B n hnle]
      exact mul_le_mul_right (Ordinal.lt_omega0.2 ⟨n + 1, by simp⟩).le K
    · apply le_of_forall_lt
      intro y hy
      have hKpos : 0 < K := B.pos
      have hdiv : y / K < ω := by
        by_contra! hge
        exact hy.not_ge ((mul_le_mul_right hge K).trans (Ordinal.mul_div_le y K))
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hdiv
      have hnle : (n : O) ≤ relMuVal τ K L := by rw [hμ']; exact (Ordinal.natCast_lt_omega0 n).le
      have hylt : y < K * ((n : O) + 1) := by
        rw [mul_add_one]
        conv_lhs => rw [← Ordinal.div_add_mod y K, hn]
        exact (add_lt_add_iff_left _).2 (Ordinal.mod_lt y hKpos.ne')
      calc y < K * ((n : O) + 1) := hylt
        _ = relNuVal τ K L (n : O) := (finite_relative_nu p.pos B n hnle).symm
        _ ≤ ⨆ x : Set.Iio (ω : O), relNuVal τ K L x.1 :=
            Ordinal.le_iSup (fun x : Set.Iio (ω : O) => relNuVal τ K L x.1)
              ⟨(n : O), Ordinal.natCast_lt_omega0 n⟩
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hlt
    have hnle : (n : O) ≤ relMuVal τ K L := by rw [hμ']; exact (Ordinal.natCast_lt_omega0 n).le
    rw [finite_relative_nu p.pos B n hnle]
    have hcomm : (n : O) + 1 = 1 + (n : O) := by
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, Nat.add_comm]
    rw [hcomm]

/-- At `relMuAt τ α = ω`, the relative wall `L = relLh τ K` satisfies
`K * ω ≤ L < relLh2 τ (K * ω) + K`. -/
theorem relLh_bounds_at_mu_omega {τ α : O} (p : AddIndec τ)
    (hτα : τ < α) (hαep : (ω : O) ^ α = α) (bd : BoundedExceptions τ α)
    (hμ : relMuAt τ α = ω) :
    relKappa τ α * ω ≤ relLh τ (relKappa τ α) ∧
    relLh τ (relKappa τ α) < relLh2 τ (relKappa τ α * ω) + relKappa τ α := by
  let K := relKappa τ α
  let L := relLh τ K
  have hT : RelSmallIntervals τ K :=
    (chartHyp_of_exceptional p (exceptional_of_later_epsilon p hτα hαep)
      (fun i hi j hj => bd j (hj.trans hi.le))).T
  obtain ⟨_, _, B, _, _⟩ := bundle_of_bounded_smallIntervals p hτα hαep bd hT
  have hμ' : relMuVal τ K L = ω := hμ
  have hνω : relNuVal τ K L ω = K * ω := by
    simpa [Ordinal.one_add_omega0] using relNuVal_full_at_mu_omega p hτα hαep bd hμ le_rfl
  have hmem := nuVal_mem_nuSet p.pos B (show relMuVal τ K L ≤ relMuVal τ K L from le_rfl)
  have htop := L_lt_lh2_muVal_add_kappa p.pos B
  rw [hμ', hνω] at hmem htop
  exact ⟨hmem.1.2, htop⟩

/-- **Unconditional All-Base `WILKEN-BRIDGE` on Successor Epsilons:**
for every Wilken base `τ ∈ E₁` and every `β` with `τ ≤ β`, `β < firstIndex τ p 1`, and
`β < infOp τ`, discharging `BoundedExceptions` unconditionally yields:
1. `nextEps β < firstIndex τ p 1`,
2. `relKappa τ (nextEps β) = nextEps β`,
3. `relMuAt τ (nextEps β) = ω`,
4. `relMuAt τ (nextEps β) = muBase τ (nextEps β)`,
5. `∀ b ≤ ω, relNuVal τ (nextEps β) (relLh τ (nextEps β)) b = nextEps β * (1 + b)`. -/
theorem relMuAt_eq_muBase_nextEps_unconditional {τ β : O} (hτ : IsE1 τ)
    (hτβ : τ ≤ β) (hβlt : β < firstIndex τ (addIndec_of_isE1 hτ) 1) (hβW : β < infOp τ) :
    let p := addIndec_of_isE1 hτ
    let e := nextEps β
    e < firstIndex τ p 1 ∧
    relKappa τ e = e ∧
    relMuAt τ e = ω ∧
    relMuAt τ e = muBase τ e ∧
    (∀ b ≤ ω, relNuVal τ e (relLh τ e) b = e * (1 + b)) := by
  intro p e
  have he_lt : e < firstIndex τ p 1 := firstIndex_succ_gt_nextEps p 0 hβlt
  have hτe : τ < e := hτβ.trans_lt (lt_nextEps β)
  have heep : (ω : O) ^ e = e := nextEps_isEps β
  obtain ⟨bd, _, hfix⟩ := relKappa_eq_self_of_eps_le_firstIndex_one p hτe he_lt.le heep
  have hμω : relMuAt τ e = ω := relative_mu_eq_omega_at_nextEps p hτβ bd
  have hbridge : relMuAt τ e = muBase τ e := relative_mu_bridge_nextEps p hτ hτβ hβW bd
  have hν : ∀ b ≤ ω, relNuVal τ e (relLh τ e) b = e * (1 + b) := fun b hb => by
    have h := relNuVal_full_at_mu_omega p hτe heep bd hμω hb
    rwa [hfix] at h
  exact ⟨he_lt, hfix, hμω, hbridge, hν⟩

end RelativeNuAndSuccessorBridge

/-! ### 3. All-base Wilken first Veblen band (`relPhiTwo τ := thetaLim (baseΩ τ) 0 (baseΩ τ 1 * 2)`) -/

section WilkenAllBaseFirstBand

/-- Transfinite enumerator of epsilon numbers strictly above `τ ∈ E₁`:
`relEpsAbove τ 0 = relTowerID τ 0` (`ε_0` for `τ = 1`, `nextEps τ` for `IsEps τ`),
`relEpsAbove τ (η + 1) = nextEps (relEpsAbove τ η)`, and `iSup` at limits. -/
noncomputable def relEpsAbove (τ η : O) : O :=
  nextEpsIter (relTowerID τ 0) η

/-- The first relative `φ(2, ·)`-fixed point above `τ ∈ E₁`:
`relPhiTwo τ := thetaLim (baseΩ τ) 0 (baseΩ τ 1 * 2)`. At `τ = 1`, this is `φ(2, 0)`. -/
noncomputable def relPhiTwo (τ : O) : O :=
  thetaLim (baseΩ τ) 0 (baseΩ τ 1 * 2)

theorem relEpsAbove_zero (τ : O) : relEpsAbove τ 0 = relTowerID τ 0 :=
  nextEpsIter_zero _

theorem relEpsAbove_add_one (τ η : O) : relEpsAbove τ (η + 1) = nextEps (relEpsAbove τ η) :=
  nextEpsIter_add_one _ _

theorem relEpsAbove_limit (τ : O) {η : O} (hη : IsSuccLimit η) :
    relEpsAbove τ η = ⨆ γ : Set.Iio η, relEpsAbove τ γ.1 :=
  nextEpsIter_limit _ hη

theorem relEpsAbove_strictMono (τ : O) : StrictMono (relEpsAbove τ) :=
  nextEpsIter_strictMono _

theorem relEpsAbove_isEps {τ : O} (hτ : IsE1 τ) (η : O) : IsEps (relEpsAbove τ η) :=
  nextEpsIter_isEps (isEps_relTowerID hτ 0) η

theorem lt_relEpsAbove {τ : O} (hτ : IsE1 τ) (η : O) : τ < relEpsAbove τ η :=
  (lt_relTowerID hτ 0).trans_le (le_nextEpsIter _ _)

theorem relTowerID_zero_eq_nextEps {τ : O} (hτ : IsE1 τ) : relTowerID τ 0 = nextEps τ := by
  rcases hτ with rfl | hτep
  · unfold relTowerID
    rw [baseΩ_one, thetaSup_eq_thetaLim_nest_of_ladder stdLadder 0]
    have hnest11 : nest stdΩ 1 1 = stdΩ 1 := by
      rw [nest, if_neg (lt_irrefl _), thetaLim_zero stdLadder 1]
    rw [hnest11, nextEps_one_eq_eps0]
    simpa using Wilken2021W28FirstEpsilonBand.theta_band 0 zero_le
  · exact relTowerID_zero_of_eps hτep

theorem relTowerID_zero_le_of_eps_gt {τ x : O} (hτ : IsE1 τ) (hτx : τ < x) (hx : IsEps x) :
    relTowerID τ 0 ≤ x := by
  rw [relTowerID_zero_eq_nextEps hτ]
  exact nextEps_le_of_lt_eps hτx hx

/-- Every epsilon number `x > τ` is `relEpsAbove τ η` for a unique ordinal `η`. -/
theorem exists_relEpsAbove_eq_of_eps_gt {τ x : O} (hτ : IsE1 τ) (hτx : τ < x) (hx : IsEps x) :
    ∃ η : O, relEpsAbove τ η = x := by
  let S : Set O := {η : O | x ≤ relEpsAbove τ η}
  have hSne : S.Nonempty := ⟨x, (relEpsAbove_strictMono τ).le_apply⟩
  obtain ⟨η, hη_mem, hη_min⟩ := WellFounded.has_min Ordinal.lt_wf S hSne
  refine ⟨η, le_antisymm ?_ hη_mem⟩
  induction η using Ordinal.limitRecOn with
  | zero =>
    rw [relEpsAbove_zero]
    exact relTowerID_zero_le_of_eps_gt hτ hτx hx
  | add_one γ _ =>
    have hγlt : relEpsAbove τ γ < x := lt_of_not_ge fun hge => hη_min γ hge (lt_add_one γ)
    rw [relEpsAbove_add_one]
    exact nextEps_le_of_lt_eps hγlt hx
  | limit γ hγ _ =>
    rw [relEpsAbove_limit τ hγ]
    refine Ordinal.iSup_le fun δ => ?_
    exact (lt_of_not_ge fun hge => hη_min δ.1 hge δ.2).le

private theorem omega1_term_of_ladder {Ω : ℕ → O} (L : Ladder Ω) : TLim Ω 1 (Ω 1) := by
  rw [← thetaLim_zero L 1]
  exact .high le_rfl (L.pos 3) (.lowΩ (L.pos 1))

private theorem omega1_term_zero_of_ladder {Ω : ℕ → O} (L : Ladder Ω) : TLim Ω 0 (Ω 1) := by
  rw [← thetaLim_zero L 1]
  exact .high (by decide) (L.pos 3) (.lowΩ (L.pos 0))

private theorem omega1_mul_nat_tlim {Ω : ℕ → O} (L : Ladder Ω) (n : ℕ) :
    TLim Ω 1 (Ω 1 * (n : O)) ∧ TLim Ω 0 (Ω 1 * (n : O)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero]
    exact ⟨.lowΩ (L.pos 1), .lowΩ (L.pos 0)⟩
  | succ k ih =>
    rw [Nat.cast_succ, mul_add_one]
    exact ⟨.add ih.1 (omega1_term_of_ladder L), .add ih.2 (omega1_term_zero_of_ladder L)⟩

private theorem starLim_zero_omega1_of_ladder {Ω : ℕ → O} (L : Ladder Ω) :
    starLim Ω 0 (Ω 1) = 0 := by
  have h1 : Ω 1 = nest Ω 1 1 := by
    rw [nest, if_neg (lt_irrefl _), thetaLim_zero L 1]
  rw [h1]
  rcases starLim_mem L (h1 ▸ omega1_term_of_ladder L) with hz | hmem
  · exact hz
  · exfalso
    have hpos : 0 < starLim Ω 0 (nest Ω 1 1) := (L.pos 0).trans_le hmem.2.2.1
    have hsub0 : Sub Ω 0 (starLim Ω 0 (nest Ω 1 1)) (nest Ω 1 1) := by
      have H : ∀ x, Sub Ω 1 (starLim Ω 0 (nest Ω 1 1)) x →
          Sub Ω 0 (starLim Ω 0 (nest Ω 1 1)) x := by
        intro x hs
        induction hs with
        | refl => exact Sub.refl
        | summand h1 h2 _ ih => exact Sub.summand h1 h2 ih
        | app hk hlt _ ih => exact Sub.app (Nat.zero_le _) hlt ih
      exact H _ hmem.1
    exact not_sub_nest_of_lt_Omega_one_of_ladder L le_rfl le_rfl hpos hmem.2.2.2 hsub0

private theorem starLim_zero_omega1_mul_nat {Ω : ℕ → O} (L : Ladder Ω) (n : ℕ) :
    starLim Ω 0 (Ω 1 * (n : O)) = 0 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero]
    rcases starLim_mem L (TLim.lowΩ (L.pos 1) : TLim Ω 1 0) with hz | hmem
    · exact hz
    · exact ((L.pos 0).not_ge
        (hmem.2.2.1.trans (starLim_le_self (m := 0) L (.lowΩ (L.pos 1)) (L.pos 1)))).elim
  | succ k ih =>
    rw [Nat.cast_succ, mul_add_one]
    have hle := starLim_add_le (m := 0) L (omega1_mul_nat_tlim L k).1 (omega1_term_of_ladder L)
    rw [ih, starLim_zero_omega1_of_ladder L, max_self] at hle
    exact le_antisymm hle zero_le

/-- For any ladder `L : Ladder Ω` and any `n : ℕ`, `Ω 1 * n < nest Ω 2 1 < thetaLimSup Ω 1`. -/
theorem omega1_mul_nat_lt_nest21 {Ω : ℕ → O} (L : Ladder Ω) (n : ℕ) :
    Ω 1 * (n : O) < nest Ω 2 1 := by
  have hnest : nest Ω 2 1 = thetaLim Ω 1 (Ω 2) := by
    rw [nest, if_pos (by decide : (1 : ℕ) < 2), nest, if_neg (lt_irrefl _), thetaLim_zero L 2]
  have hΩ1_lt : Ω 1 < nest Ω 2 1 := by
    rw [hnest, ← thetaLim_zero L 1]
    have hdom0 : (0 : O) < thetaLimSup Ω 2 := (L.pos 2).trans (Omega_lt_thetaLimSup L 1)
    have hdom2 : Ω 2 < thetaLimSup Ω 2 := Omega_lt_thetaLimSup L 1
    refine (thetaLim_lt_thetaLim_iff L hdom0 hdom2).2 (.inl ⟨L.pos 2, ?_⟩)
    have hst : starLim Ω 1 0 = 0 := by
      rcases starLim_mem L (TLim.lowΩ (L.pos 2) : TLim Ω 2 0) with hz | hmem
      · exact hz
      · exact ((L.pos 1).not_ge
          (hmem.2.2.1.trans (starLim_le_self (m := 1) L (.lowΩ (L.pos 2)) (L.pos 2)))).elim
    rw [hst]
    exact thetaLim_pos L 1 _
  have hP : IsPrincipal (· + ·) (nest Ω 2 1) := by
    rw [hnest]; exact thetaLim_principal L 1 _
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero]
    exact (L.pos 1).trans hΩ1_lt
  | succ k ih =>
    rw [Nat.cast_succ, mul_add_one]
    exact hP ih hΩ1_lt

theorem omega1_mul_nat_lt_thetaLimSup {Ω : ℕ → O} (L : Ladder Ω) (n : ℕ) :
    Ω 1 * (n : O) < thetaLimSup Ω 1 :=
  (omega1_mul_nat_lt_nest21 L n).trans (nest_lt_thetaLimSup_of_ladder L (n := 2) (m := 1) (by omega))

/-- For every `τ ∈ E₁` and every `n : ℕ`, `thetaLim (baseΩ τ) 0 (baseΩ τ 1 * (n + 1))`
is an epsilon number strictly below `relTowerID τ 1 < infOp τ`. -/
theorem thetaLim_omega1_mul_nat_spec {τ : O} (hτ : IsE1 τ) (n : ℕ) :
    let e := thetaLim (baseΩ τ) 0 (baseΩ τ 1 * ((n + 1 : ℕ) : O))
    IsEps e ∧ τ < e ∧ e < relTowerID τ 1 ∧ e < infOp τ := by
  intro e
  let L := baseLadder hτ
  have hdom : baseΩ τ 1 * ((n + 1 : ℕ) : O) < thetaLimSup (baseΩ τ) 1 :=
    omega1_mul_nat_lt_thetaLimSup L (n + 1)
  have hge : baseΩ τ 1 ≤ baseΩ τ 1 * ((n + 1 : ℕ) : O) :=
    Ordinal.le_mul_left (baseΩ τ 1) (by exact_mod_cast Nat.succ_pos n)
  have heps : IsEps e := ((thetaLim_epsilon_iff L hdom).2 hge).1
  have hτe : τ < e := by
    have h0 : baseΩ τ 0 = τ := baseΩ_zero τ
    have hle : baseΩ τ 0 ≤ e := Omega_le_thetaLim L 0 _
    rcases hle.lt_or_eq with hlt | heq
    · rwa [h0] at hlt
    · exfalso
      -- `relTowerID τ 0 = thetaLim (baseΩ τ) 0 (baseΩ τ 1) ≤ e`
      have h1 : relTowerID τ 0 ≤ e := by
        unfold relTowerID
        rw [thetaSup_eq_thetaLim_nest_of_ladder L 0]
        have hnest11 : nest (baseΩ τ) 1 1 = baseΩ τ 1 := by
          rw [nest, if_neg (lt_irrefl _), thetaLim_zero L 1]
        rw [hnest11]
        rcases eq_or_lt_of_le hge with hge_eq | hge_lt
        · rw [hge_eq]
        · exact ((thetaLim_lt_thetaLim_iff L (Omega_lt_thetaLimSup L 0) hdom).2
            (.inl ⟨hge_lt, (starLim_zero_omega1_of_ladder L).symm ▸ thetaLim_pos L 0 _⟩)).le
      exact (lt_relTowerID hτ 0).not_ge (h1.trans (h0 ▸ heq.symm).le)
  have hlt1 : e < relTowerID τ 1 := by
    unfold relTowerID
    rw [thetaSup_eq_thetaLim_nest_of_ladder L 1]
    exact (thetaLim_lt_thetaLim_iff L hdom (nest_lt_thetaLimSup_of_ladder L (by omega))).2
      (.inl ⟨omega1_mul_nat_lt_nest21 L (n + 1),
        (starLim_zero_omega1_mul_nat L (n + 1)).symm ▸ thetaLim_pos L 0 _⟩)
  exact ⟨heps, hτe, hlt1, hlt1.trans (relTowerID_lt_infOp hτ 1)⟩

/-- Basic properties of `relPhiTwo τ := thetaLim (baseΩ τ) 0 (baseΩ τ 1 * 2)` for every `τ ∈ E₁`. -/
theorem relPhiTwo_spec {τ : O} (hτ : IsE1 τ) :
    IsEps (relPhiTwo τ) ∧
    relTowerID τ 0 < relPhiTwo τ ∧
    relPhiTwo τ < relTowerID τ 1 ∧
    relPhiTwo τ < infOp τ := by
  have h := thetaLim_omega1_mul_nat_spec hτ 1
  simp only [Nat.cast_add, Nat.cast_one, show (1 : O) + 1 = 2 by norm_num] at h
  have hgt0 : relTowerID τ 0 < relPhiTwo τ := by
    unfold relTowerID relPhiTwo
    rw [thetaSup_eq_thetaLim_nest_of_ladder (baseLadder hτ) 0]
    have hnest11 : nest (baseΩ τ) 1 1 = baseΩ τ 1 := by
      rw [nest, if_neg (lt_irrefl _), thetaLim_zero (baseLadder hτ) 1]
    rw [hnest11]
    have hdom2 : baseΩ τ 1 * 2 < thetaLimSup (baseΩ τ) 1 := by
      simpa using omega1_mul_nat_lt_thetaLimSup (baseLadder hτ) 2
    have h12 : baseΩ τ 1 < baseΩ τ 1 * 2 := by
      rw [Ordinal.mul_two]
      exact lt_add_of_pos_right _ ((baseLadder hτ).pos 1)
    exact (thetaLim_lt_thetaLim_iff (baseLadder hτ) (Omega_lt_thetaLimSup (baseLadder hτ) 0) hdom2).2
      (.inl ⟨h12, (starLim_zero_omega1_of_ladder (baseLadder hτ)).symm ▸
        thetaLim_pos (baseLadder hτ) 0 _⟩)
  exact ⟨h.1, hgt0, h.2.2.1, h.2.2.2⟩

private theorem band_dom_rel {τ η : O} (hτ : IsE1 τ) (hη : η < infOp τ) :
    baseΩ τ 1 + η < thetaLimSup (baseΩ τ) 1 := by
  let L := baseLadder hτ
  have hsmall : η < baseΩ τ 1 := hη.trans (oneInf_lt L)
  exact dom_add L (omega1_term_of_ladder L) hsmall
    (L.principal 2 (L.lt_succ 1) (hsmall.trans (L.lt_succ 1)))

/-- For every `τ ∈ E₁` and every `η < relPhiTwo τ`, `thetaLim (baseΩ τ) 0 (baseΩ τ 1 + η) < relPhiTwo τ`. -/
theorem thetaLim_add_lt_relPhiTwo {τ η : O} (hτ : IsE1 τ) (hη : η < relPhiTwo τ) :
    thetaLim (baseΩ τ) 0 (baseΩ τ 1 + η) < relPhiTwo τ := by
  let L := baseLadder hτ
  have hφW : relPhiTwo τ < infOp τ := (relPhiTwo_spec hτ).2.2.2
  have hηW : η < infOp τ := hη.trans hφW
  have hηΩ : η < baseΩ τ 1 := hηW.trans (oneInf_lt L)
  have hdom1 : baseΩ τ 1 + η < thetaLimSup (baseΩ τ) 1 := band_dom_rel hτ hηW
  have hdom2 : baseΩ τ 1 * 2 < thetaLimSup (baseΩ τ) 1 := by
    simpa using omega1_mul_nat_lt_thetaLimSup L 2
  have harg : baseΩ τ 1 + η < baseΩ τ 1 * 2 := by
    rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 hηΩ
  have hst : starLim (baseΩ τ) 0 (baseΩ τ 1 + η) < relPhiTwo τ := by
    have hle := starLim_add_le (m := 0) L (omega1_term_of_ladder L) (TLim.lowΩ hηΩ)
    rw [starLim_zero_omega1_of_ladder L, max_eq_right zero_le] at hle
    exact (hle.trans (starLim_le_self (m := 0) L (.lowΩ hηΩ) hηΩ)).trans_lt hη
  exact (thetaLim_lt_thetaLim_iff L hdom1 hdom2).2 (.inl ⟨harg, hst⟩)

/-- **Core first-band collapse for arbitrary `τ ∈ E₁`:**
if `η < relPhiTwo τ` and `∀ γ ≤ η, γ < relEpsAbove τ γ`, then
`thetaLim (baseΩ τ) 0 (baseΩ τ 1 + η) = relEpsAbove τ η`. -/
private theorem thetaLim_relFirstBand_of_no_fixed {τ : O} (hτ : IsE1 τ) :
    ∀ η < relPhiTwo τ, (∀ γ ≤ η, γ < relEpsAbove τ γ) →
      thetaLim (baseΩ τ) 0 (baseΩ τ 1 + η) = relEpsAbove τ η := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hη hnf
    let Ω := baseΩ τ
    let L := baseLadder hτ
    let e := relEpsAbove τ η
    have hφW : relPhiTwo τ < infOp τ := (relPhiTwo_spec hτ).2.2.2
    have hdom : Ω 1 + η < thetaLimSup Ω 1 := band_dom_rel hτ (hη.trans hφW)
    have hQt : IsEps (thetaLim Ω 0 (Ω 1 + η)) := ((thetaLim_epsilon_iff L hdom).2 le_self_add).1
    have hτQt : τ < thetaLim Ω 0 (Ω 1 + η) := by
      have h0 : relTowerID τ 0 ≤ thetaLim Ω 0 (Ω 1 + η) := by
        unfold relTowerID
        rw [thetaSup_eq_thetaLim_nest_of_ladder L 0]
        have hnest11 : nest Ω 1 1 = Ω 1 := by
          rw [nest, if_neg (lt_irrefl _), thetaLim_zero L 1]
        rw [hnest11]
        rcases eq_or_lt_of_le (zero_le : (0 : O) ≤ η) with hη0 | hηp
        · rw [← hη0, add_zero]
        · simpa only [add_zero] using
            (thetaLim_add_lt L (dvd_refl (Ω 1)) hηp ((hη.trans hφW).trans (oneInf_lt L)) hdom).le
      exact (lt_relTowerID hτ 0).trans_le h0
    obtain ⟨k, hK⟩ := exists_relEpsAbove_eq_of_eps_gt hτ hτQt hQt
    have hlower : e ≤ thetaLim Ω 0 (Ω 1 + η) := by
      rw [← hK]
      refine (relEpsAbove_strictMono τ).monotone ?_
      by_contra! hlt
      have hηΩ : η < Ω 1 := (hη.trans hφW).trans (oneInf_lt L)
      have hz := thetaLim_add_lt L (dvd_refl (Ω 1)) hlt hηΩ hdom
      rw [ih k hlt (hlt.trans hη) (fun γ hγ => hnf γ (hγ.trans hlt.le)), hK] at hz
      exact lt_irrefl _ hz
    -- Upper bound via `Candidate`
    have he_lt_φ : e < relPhiTwo τ := by
      by_cases hη0 : η = 0
      · subst hη0; rw [show e = relTowerID τ 0 from relEpsAbove_zero τ]; exact (relPhiTwo_spec hτ).2.1
      · -- `e = relEpsAbove τ η ≤ thetaLim Ω 0 (Ω 1 + η) < relPhiTwo τ`
        exact hlower.trans_lt (thetaLim_add_lt_relPhiTwo hτ hη)
    have heΩ : e < Ω 1 := (he_lt_φ.trans hφW).trans (oneInf_lt L)
    have hηe : η < e := hnf η le_rfl
    have heE : IsEps e := relEpsAbove_isEps hτ η
    have hτe : τ < e := lt_relEpsAbove hτ η
    obtain ⟨n, hn, hd⟩ := lt_thetaLimSup_iff.1 hdom
    have heq : ∀ ξ ≤ Ω 1 + η, thetaLim Ω 0 ξ = theta Ω n 0 ξ := fun ξ hξ =>
      thetaLim_eq L hn (hξ.trans_lt hd)
    have h0 : Ω 0 = τ := baseΩ_zero τ
    have hcand : Candidate Ω n 0 (theta Ω n) (theta Ω n 0) (Ω 1 + η) e := by
      refine ⟨heΩ, ?_, ?_⟩
      · intro x hx
        induction hx with
        | lowΩ h => exact fun _ => h.trans (h0 ▸ hτe)
        | lowβ h => exact fun _ => h
        | add _ _ ih1 ih2 =>
          exact fun hxΩ => principal_of_eps heE (ih1 (le_self_add.trans_lt hxΩ))
            (ih2 (le_add_self.trans_lt hxΩ))
        | @high k ξ hk hkn _ _ _ =>
          exact fun h => (h.not_ge ((L.strictMono.monotone (by omega)).trans
            (Omega_le_theta hkn L))).elim
        | @self ξ hξ _ hs =>
          intro _
          rw [← heq ξ hξ.le]
          by_cases hξΩ : ξ < Ω 1
          · rw [low_theta_eq_opow L 0 ξ hξΩ]
            have hlog : log ω (Ω 0) < e := (log_le_self _ _).trans_lt (h0 ▸ hτe)
            have hxe : ξ < e := hs hξΩ
            have hex : expoT (log ω (Ω 0)) ξ < e := by
              by_cases ht : EpsTail (ω ^ log ω (Ω 0)) ξ
              · rw [expoT_of_tail ht, ← Order.succ_eq_add_one]
                exact (isSuccLimit_of_eps heE).succ_lt hxe
              · rw [expoT_of_not_tail ht]
                exact principal_of_eps heE hlog hxe
            exact ((opow_lt_opow_iff_right one_lt_omega0).2 hex).trans_eq heE
          · have hrr : Ω 1 + (ξ - Ω 1) = ξ := Ordinal.add_sub_cancel_of_le (le_of_not_gt hξΩ)
            have hdd : ξ - Ω 1 < η := (add_lt_add_iff_left _).1 (hrr ▸ hξ)
            rw [← hrr, ih _ hdd (hdd.trans hη) (fun γ hγ => hnf γ (hγ.trans hdd.le))]
            exact relEpsAbove_strictMono τ hdd
      · have hz : Hull Ω n 0 (theta Ω n) (theta Ω n 0) (Ω 1 + η) e (theta Ω n 1 0) :=
          Hull.high (by decide) hn (L.pos 3) (Hull.lowΩ (L.pos 0))
        rw [theta_zero hn L] at hz
        exact Hull.add hz (Hull.lowβ hηe)
    exact le_antisymm ((heq _ le_rfl).trans_le (theta_le_of_candidate (by omega) hcand)) hlower

/-- **No fixed point of `relEpsAbove τ` lies strictly below `relPhiTwo τ`:**
for every `τ ∈ E₁` and every `η < relPhiTwo τ`, `η < relEpsAbove τ η`. -/
theorem lt_relEpsAbove_of_lt_relPhiTwo {τ η : O} (hτ : IsE1 τ) (hη : η < relPhiTwo τ) :
    η < relEpsAbove τ η := by
  by_contra! hle
  let S : Set O := {δ : O | δ < relPhiTwo τ ∧ relEpsAbove τ δ ≤ δ}
  have hSne : S.Nonempty := ⟨η, hη, hle⟩
  obtain ⟨δ, ⟨hδφ, hδle⟩, hδmin⟩ := WellFounded.has_min Ordinal.lt_wf S hSne
  have hδfix : relEpsAbove τ δ = δ := le_antisymm hδle (relEpsAbove_strictMono τ).le_apply
  have hnf_below : ∀ γ < δ, γ < relEpsAbove τ γ := fun γ hγ =>
    lt_of_not_ge fun hge => hδmin γ ⟨hγ.trans hδφ, hge⟩ hγ
  have hband_below : ∀ γ < δ, thetaLim (baseΩ τ) 0 (baseΩ τ 1 + γ) = relEpsAbove τ γ :=
    fun γ hγ => thetaLim_relFirstBand_of_no_fixed hτ γ (hγ.trans hδφ)
      (fun u hu => hnf_below u (hu.trans_lt hγ))
  -- Build a `Candidate` showing `relPhiTwo τ ≤ δ`, contradicting `δ < relPhiTwo τ`.
  let Ω := baseΩ τ
  let L := baseLadder hτ
  have hφW : relPhiTwo τ < infOp τ := (relPhiTwo_spec hτ).2.2.2
  have hδΩ : δ < Ω 1 := (hδφ.trans hφW).trans (oneInf_lt L)
  have hδE : IsEps δ := hδfix ▸ relEpsAbove_isEps hτ δ
  have hτδ : τ < δ := hδfix ▸ lt_relEpsAbove hτ δ
  have hdom2 : Ω 1 * 2 < thetaLimSup Ω 1 := by
    simpa using omega1_mul_nat_lt_thetaLimSup L 2
  obtain ⟨n, hn, hd⟩ := lt_thetaLimSup_iff.1 hdom2
  have heq : ∀ ξ ≤ Ω 1 * 2, thetaLim Ω 0 ξ = theta Ω n 0 ξ := fun ξ hξ =>
    thetaLim_eq L hn (hξ.trans_lt hd)
  have h0 : Ω 0 = τ := baseΩ_zero τ
  have hΩ1_pos : 0 < Ω 1 := L.pos 1
  have hΩ1_P : IsPrincipal (· + ·) (Ω 1) := L.principal 1
  have hmul_add_mod : ∀ q r : O, r < Ω 1 → (Ω 1 * q + r) % Ω 1 = r := fun q r hr => by
    have hdiv : (Ω 1 * q + r) / Ω 1 = q := by
      rw [Ordinal.mul_add_div _ hΩ1_pos.ne', Ordinal.div_eq_zero_of_lt hr, add_zero]
    have heq : Ω 1 * q + (Ω 1 * q + r) % Ω 1 = Ω 1 * q + r := by
      simpa only [hdiv] using Ordinal.div_add_mod (Ω 1 * q + r) (Ω 1)
    exact add_left_cancel heq
  have hmod_lt : ∀ x, Hull Ω n 0 (theta Ω n) (theta Ω n 0) (Ω 1 * 2) δ x → x % Ω 1 < δ := by
    intro x hx
    induction hx with
    | lowΩ h =>
      rw [Ordinal.mod_eq_of_lt (h.trans (L.lt_succ 0))]
      exact h.trans (h0 ▸ hτδ)
    | lowβ h =>
      rw [Ordinal.mod_eq_of_lt (h.trans hδΩ)]
      exact h
    | @add a b _ _ iha ihb =>
      have ha : Ω 1 * (a / Ω 1) + a % Ω 1 = a := Ordinal.div_add_mod a (Ω 1)
      have hb : Ω 1 * (b / Ω 1) + b % Ω 1 = b := Ordinal.div_add_mod b (Ω 1)
      by_cases hbq : b / Ω 1 = 0
      · have hbmod : b % Ω 1 = b := by
          have hb' := hb; rw [hbq, mul_zero, zero_add] at hb'; exact hb'
        have hsum : a + b = Ω 1 * (a / Ω 1) + (a % Ω 1 + b % Ω 1) := by
          calc a + b = (Ω 1 * (a / Ω 1) + a % Ω 1) + b % Ω 1 := by rw [ha, hbmod]
            _ = Ω 1 * (a / Ω 1) + (a % Ω 1 + b % Ω 1) := add_assoc _ _ _
        have hr_lt : a % Ω 1 + b % Ω 1 < Ω 1 :=
          (principal_of_eps hδE iha ihb).trans hδΩ
        rw [hsum, hmul_add_mod _ _ hr_lt]
        exact principal_of_eps hδE iha ihb
      · have hbp : 0 < b / Ω 1 := pos_iff_ne_zero.2 hbq
        have habs : a % Ω 1 + Ω 1 * (b / Ω 1) = Ω 1 * (b / Ω 1) := by
          have h1 : (1 : O) + (b / Ω 1 - 1) = b / Ω 1 :=
            Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.2 hbp)
          calc a % Ω 1 + Ω 1 * (b / Ω 1)
              = a % Ω 1 + (Ω 1 + Ω 1 * (b / Ω 1 - 1)) := by
                rw [← mul_one_add, h1]
            _ = (a % Ω 1 + Ω 1) + Ω 1 * (b / Ω 1 - 1) := (add_assoc _ _ _).symm
            _ = Ω 1 + Ω 1 * (b / Ω 1 - 1) := by
                rw [hΩ1_P.add_eq_right (Ordinal.mod_lt a hΩ1_pos.ne')]
            _ = Ω 1 * (b / Ω 1) := by rw [← mul_one_add, h1]
        have hsum : a + b = Ω 1 * (a / Ω 1 + b / Ω 1) + b % Ω 1 := by
          calc a + b
              = (Ω 1 * (a / Ω 1) + a % Ω 1) + (Ω 1 * (b / Ω 1) + b % Ω 1) := by rw [ha, hb]
            _ = Ω 1 * (a / Ω 1) + (a % Ω 1 + Ω 1 * (b / Ω 1)) + b % Ω 1 := by
                simp only [add_assoc]
            _ = Ω 1 * (a / Ω 1) + Ω 1 * (b / Ω 1) + b % Ω 1 := by rw [habs]
            _ = Ω 1 * (a / Ω 1 + b / Ω 1) + b % Ω 1 := by rw [← mul_add]
        rw [hsum, hmul_add_mod _ _ (Ordinal.mod_lt b hΩ1_pos.ne')]
        exact ihb
    | @high k ξ hk hkn _ _ _ =>
      have hge : Ω 1 ≤ theta Ω n k ξ :=
        (L.strictMono.monotone (by omega : 1 ≤ k)).trans (Omega_le_theta hkn L)
      have hPth : IsPrincipal (· + ·) (theta Ω n k ξ) := theta_principal hkn L
      have hpos : 0 < theta Ω n k ξ := hΩ1_pos.trans_le hge
      obtain ⟨e, he⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 hPth).resolve_left hpos.ne'
      change (ω : O) ^ e = theta Ω n k ξ at he
      have hΩ1eps : (ω : O) ^ Ω 1 = Ω 1 := Wilken2021W22Witness.omega_hi_eps L 0
      have hle_e : Ω 1 ≤ e := (opow_le_opow_iff_right one_lt_omega0).1 (by rw [hΩ1eps, he]; exact hge)
      have hdvd : Ω 1 ∣ theta Ω n k ξ := by
        refine ⟨(ω : O) ^ (e - Ω 1), ?_⟩
        calc theta Ω n k ξ = (ω : O) ^ e := he.symm
          _ = (ω : O) ^ (Ω 1 + (e - Ω 1)) := by rw [Ordinal.add_sub_cancel_of_le hle_e]
          _ = (ω : O) ^ Ω 1 * (ω : O) ^ (e - Ω 1) := opow_add _ _ _
          _ = Ω 1 * (ω : O) ^ (e - Ω 1) := by rw [hΩ1eps]
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, Ordinal.mul_mod]
      exact (zero_lt_one.trans (one_lt_of_eps hδE))
    | @self ξ hξ _ ihξ =>
      have hltΩ1 : theta Ω n 0 ξ < Ω 1 := by
        rw [← heq ξ hξ.le]
        exact thetaLim_lt L (hξ.trans hdom2)
      rw [Ordinal.mod_eq_of_lt hltΩ1, ← heq ξ hξ.le]
      by_cases hξΩ : ξ < Ω 1
      · rw [low_theta_eq_opow L 0 ξ hξΩ]
        have hlog : log ω (Ω 0) < δ := (log_le_self _ _).trans_lt (h0 ▸ hτδ)
        have hξδ : ξ < δ := by rwa [Ordinal.mod_eq_of_lt hξΩ] at ihξ
        have hex : expoT (log ω (Ω 0)) ξ < δ := by
          by_cases ht : EpsTail (ω ^ log ω (Ω 0)) ξ
          · rw [expoT_of_tail ht, ← Order.succ_eq_add_one]
            exact (isSuccLimit_of_eps hδE).succ_lt hξδ
          · rw [expoT_of_not_tail ht]
            exact principal_of_eps hδE hlog hξδ
        exact ((opow_lt_opow_iff_right one_lt_omega0).2 hex).trans_eq hδE
      · have hgeΩ1 : Ω 1 ≤ ξ := le_of_not_gt hξΩ
        have hsub : ξ - Ω 1 < Ω 1 := by
          rw [Ordinal.mul_two] at hξ
          exact (add_lt_add_iff_left (Ω 1)).1 ((Ordinal.add_sub_cancel_of_le hgeΩ1).trans_lt hξ)
        have hmod_eq : ξ % Ω 1 = ξ - Ω 1 := by
          have h1 : Ω 1 * 1 + (ξ - Ω 1) = ξ := by rw [mul_one, Ordinal.add_sub_cancel_of_le hgeΩ1]
          calc ξ % Ω 1 = (Ω 1 * 1 + (ξ - Ω 1)) % Ω 1 := by rw [h1]
            _ = ξ - Ω 1 := hmul_add_mod 1 (ξ - Ω 1) hsub
        have hsub_lt_δ : ξ - Ω 1 < δ := hmod_eq ▸ ihξ
        have hrr : Ω 1 + (ξ - Ω 1) = ξ := Ordinal.add_sub_cancel_of_le hgeΩ1
        rw [← hrr, hband_below (ξ - Ω 1) hsub_lt_δ]
        exact (relEpsAbove_strictMono τ hsub_lt_δ).trans_eq hδfix
  have hcand : Candidate Ω n 0 (theta Ω n) (theta Ω n 0) (Ω 1 * 2) δ := by
    refine ⟨hδΩ, ?_, ?_⟩
    · intro x hx hxΩ
      simpa [Ordinal.mod_eq_of_lt hxΩ] using hmod_lt x hx
    · have hz : Hull Ω n 0 (theta Ω n) (theta Ω n 0) (Ω 1 * 2) δ (theta Ω n 1 0) :=
        Hull.high (by decide) hn (L.pos 3) (Hull.lowΩ (L.pos 0))
      rw [theta_zero hn L] at hz
      have hadd := Hull.add hz hz
      rwa [← Ordinal.mul_two] at hadd
  have hle_φ : relPhiTwo τ ≤ δ :=
    (heq (Ω 1 * 2) le_rfl).trans_le (theta_le_of_candidate (by omega) hcand)
  exact hδφ.not_ge hle_φ

/-- **All-Base Wilken First Veblen Band Collapse:**
for every Wilken base `τ ∈ E₁` and every `η < relPhiTwo τ`,
`thetaLim (baseΩ τ) 0 (baseΩ τ 1 + η) = relEpsAbove τ η`. -/
theorem thetaLim_relFirstBand {τ η : O} (hτ : IsE1 τ) (hη : η < relPhiTwo τ) :
    thetaLim (baseΩ τ) 0 (baseΩ τ 1 + η) = relEpsAbove τ η :=
  thetaLim_relFirstBand_of_no_fixed hτ η hη
    (fun _ hγ => lt_relEpsAbove_of_lt_relPhiTwo hτ (hγ.trans_lt hη))

/-- **`relPhiTwo τ` is the exact least fixed point of `η ↦ relEpsAbove τ η`** for every `τ ∈ E₁`. -/
theorem relPhiTwo_isLeast_fixed_point {τ : O} (hτ : IsE1 τ) :
    IsLeast {η : O | relEpsAbove τ η = η} (relPhiTwo τ) := by
  have hφ_eps : IsEps (relPhiTwo τ) := (relPhiTwo_spec hτ).1
  have hφ_lim : IsSuccLimit (relPhiTwo τ) := isSuccLimit_of_eps hφ_eps
  have hfix : relEpsAbove τ (relPhiTwo τ) = relPhiTwo τ := by
    apply le_antisymm
    · rw [relEpsAbove_limit τ hφ_lim]
      refine Ordinal.iSup_le fun γ => ?_
      rw [← thetaLim_relFirstBand hτ γ.2]
      exact (thetaLim_add_lt_relPhiTwo hτ γ.2).le
    · exact (relEpsAbove_strictMono τ).le_apply
  refine ⟨hfix, fun η hη => ?_⟩
  by_contra! hlt
  exact (lt_relEpsAbove_of_lt_relPhiTwo hτ hlt).ne' hη

/-- **All-Base Wilken `muBase τ α = ω` Throughout the First Relative Veblen Band:**
for every `τ ∈ E₁` and every epsilon `α` with `τ < α < relPhiTwo τ`, `muBase τ α = ω`. -/
theorem muBase_eq_omega_below_relPhiTwo {τ α : O} (hτ : IsE1 τ)
    (hτα : τ < α) (hαφ : α < relPhiTwo τ) (hαep : IsEps α) :
    muBase τ α = ω := by
  obtain ⟨η, rfl⟩ := exists_relEpsAbove_eq_of_eps_gt hτ hτα hαep
  have hη : η < relPhiTwo τ := ((relEpsAbove_strictMono τ).le_apply).trans_lt hαφ
  let L := baseLadder hτ
  have hφW : relPhiTwo τ < infOp τ := (relPhiTwo_spec hτ).2.2.2
  have hηW : η < infOp τ := hη.trans hφW
  have hηΩ : η < baseΩ τ 1 := hηW.trans (oneInf_lt L)
  have hH : thetaLim (baseΩ τ) 0 (baseΩ τ 1 + η) = relEpsAbove τ η :=
    thetaLim_relFirstBand hτ hη
  have hD : baseΩ τ 1 + η < thetaLimSup (baseΩ τ) 1 := band_dom_rel hτ hηW
  have htη : TLim (baseΩ τ) 0 η := (TLim_zero_iff_lt_oneInf L hηΩ).2 hηW
  have ha := (theta0_data L hD (.add (omega1_term_zero_of_ladder L) htη)).2
  rw [hH] at ha
  let M := baseLadder (.inr hαep : IsE1 (relEpsAbove τ η))
  have hd := theta0_argD L hD (dvd_refl (baseΩ τ 1)) hηΩ
  rw [hH] at hd
  have har : argD (baseΩ τ) (relEpsAbove τ η) = baseΩ τ 1 * ((0 : O) + ((1 : ℕ) : O)) := by
    simpa using hd
  have hit : iotaT (baseΩ τ) (baseΩ (relEpsAbove τ η)) 0 = 0 :=
    iotaT_eq L M (by simpa only [baseΩ_zero] using ha) (IT.zero M)
  unfold muBase
  rw [muOp_eq L (dvd_zero ω) har, hit, chi_of_lt (M.pos 0)]
  simp [opow_one]

/-- **Exact `muBase τ` at all finite multiples `baseΩ τ 1 * (n + 1)`:**
for every `τ ∈ E₁` and every `n : ℕ`,
`muBase τ (thetaLim (baseΩ τ) 0 (baseΩ τ 1 * (n + 1))) = ω ^ ((n + 1 : ℕ) : O)`. -/
theorem muBase_relPhiTwo_mul_nat {τ : O} (hτ : IsE1 τ) (n : ℕ) :
    muBase τ (thetaLim (baseΩ τ) 0 (baseΩ τ 1 * ((n + 1 : ℕ) : O))) = ω ^ ((n + 1 : ℕ) : O) := by
  let L := baseLadder hτ
  let e := thetaLim (baseΩ τ) 0 (baseΩ τ 1 * ((n + 1 : ℕ) : O))
  obtain ⟨heps, _, _, heW⟩ := thetaLim_omega1_mul_nat_spec hτ n
  let M := baseLadder (.inr heps : IsE1 e)
  have hdom : baseΩ τ 1 * ((n + 1 : ℕ) : O) + 0 < thetaLimSup (baseΩ τ) 1 := by
    rw [add_zero]; exact omega1_mul_nat_lt_thetaLimSup L (n + 1)
  have hd := theta0_argD L hdom (dvd_mul_right (baseΩ τ 1) _) (L.pos 1)
  rw [add_zero] at hd
  have har : argD (baseΩ τ) e = baseΩ τ 1 * ((0 : O) + ((n + 1 : ℕ) : O)) := by
    dsimp only [e]
    rw [hd, zero_add]
  have hit : iotaT (baseΩ τ) (baseΩ e) 0 = 0 :=
    iotaT_eq L M (by rw [baseΩ_zero]; exact heW) (IT.zero M)
  unfold muBase
  rw [muOp_eq L (dvd_zero ω) har, hit, chi_of_lt (M.pos 0)]
  simp

/-- At `relPhiTwo τ = thetaLim (baseΩ τ) 0 (baseΩ τ 1 * 2)`, `muBase τ (relPhiTwo τ) = ω ^ 2`. -/
theorem muBase_relPhiTwo {τ : O} (hτ : IsE1 τ) :
    muBase τ (relPhiTwo τ) = ω ^ (2 : O) := by
  have h := muBase_relPhiTwo_mul_nat hτ 1
  simpa [relPhiTwo, show ((1 + 1 : ℕ) : O) = (2 : O) by norm_num] using h

/-- **Exact `IsLeast` characterization of `relPhiTwo τ`:**
for every `τ ∈ E₁`, `relPhiTwo τ` is the exact least epsilon `α ∈ (τ, infOp τ)` with
`ω < muBase τ α` (equivalently `ω ^ 2 ≤ muBase τ α`). -/
theorem relPhiTwo_isLeast_muBase_gt_omega {τ : O} (hτ : IsE1 τ) :
    IsLeast {α : O | τ < α ∧ α < infOp τ ∧ IsEps α ∧ ω < muBase τ α} (relPhiTwo τ) := by
  obtain ⟨hφep, hφgt0, _, hφW⟩ := relPhiTwo_spec hτ
  refine ⟨⟨(lt_relTowerID hτ 0).trans hφgt0, hφW, hφep, ?_⟩, ?_⟩
  · rw [muBase_relPhiTwo hτ]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 (show (1 : O) < 2 by norm_num)
      |> fun h => by rwa [opow_one] at h
  · rintro α ⟨hτα, _, hαep, hgt⟩
    by_contra! hlt
    exact hgt.ne' (muBase_eq_omega_below_relPhiTwo hτ hτα hlt hαep)

end WilkenAllBaseFirstBand

/-! ### 4. Coupled native-vs-Wilken all-base first-band bridge -/

section CoupledAllBaseBridge

/-- **Unconditional All-Base Finite Epsilon Ladder `WILKEN-BRIDGE`:**
for every Wilken base `τ ∈ E₁` and every `n : ℕ`, setting `e_n := nextEps^[n] (relTowerID τ 0)`,
unconditionally (no `BoundedExceptions`, no `< infOp τ` assumptions):
- `e_n < firstIndex τ p 1`, `e_n < relPhiTwo τ`, `e_n < relTowerID τ 1`,
- `relKappa τ e_n = e_n`,
- `relMuAt τ e_n = ω = muBase τ e_n`,
- `∀ b ≤ ω, relNuVal τ e_n (relLh τ e_n) b = e_n * (1 + b)`. -/
theorem rel_mu_bridge_finite_eps_ladder {R : Rows} (hR : presents (· ≤ 2) false R)
    {τ : O} (hτ : IsE1 τ) (n : ℕ) :
    let p := addIndec_of_isE1 hτ
    let e := nextEps^[n] (relTowerID τ 0)
    e < firstIndex τ p 1 ∧
    e < relPhiTwo τ ∧
    e < relTowerID τ 1 ∧
    relKappa τ e = e ∧
    relMuAt τ e = ω ∧
    relMuAt τ e = muBase τ e ∧
    (∀ b ≤ ω, relNuVal τ e (relLh τ e) b = e * (1 + b)) := by
  intro p e
  have he0 : relTowerID τ 0 = firstIndex τ p 0 :=
    (firstIndex_zero_eq_relTowerID_zero hR hτ p).symm
  have he_lt1 : e < firstIndex τ p 1 := by
    change nextEps^[n] (relTowerID τ 0) < firstIndex τ p 1
    rw [he0]
    exact firstIndex_succ_gt_finite_epsilon_ladder p 0 n
  have he_eq_iter : e = relEpsAbove τ n := (nextEpsIter_nat_eq_iterate (relTowerID τ 0) n).symm
  have hφ_lim : IsSuccLimit (relPhiTwo τ) := isSuccLimit_of_eps (relPhiTwo_spec hτ).1
  have hn_lt_φ : (n : O) < relPhiTwo τ :=
    (Ordinal.natCast_lt_omega0 n).trans_le (Ordinal.omega0_le_of_isSuccLimit hφ_lim)
  have he_lt_φ : e < relPhiTwo τ := by
    rw [he_eq_iter, ← (relPhiTwo_isLeast_fixed_point hτ).1]
    exact relEpsAbove_strictMono τ hn_lt_φ
  have he_lt_T1 : e < relTowerID τ 1 := he_lt_φ.trans (relPhiTwo_spec hτ).2.2.1
  have hτe : τ < e := by
    rw [he_eq_iter]; exact lt_relEpsAbove hτ n
  have heep : (ω : O) ^ e = e := by
    rw [he_eq_iter]; exact relEpsAbove_isEps hτ n
  obtain ⟨bd, _, hfix⟩ := relKappa_eq_self_of_eps_le_firstIndex_one p hτe he_lt1.le heep
  have hμω : relMuAt τ e = ω := by
    cases n with
    | zero =>
      change relMuAt τ (relTowerID τ 0) = ω
      rw [he0]
      exact HeightAllLevelTowerBridge.relMuAt_firstIndex_zero hR hτ p
    | succ k =>
      have hsucc : nextEps^[k + 1] (relTowerID τ 0) = nextEps (nextEps^[k] (relTowerID τ 0)) :=
        Function.iterate_succ_apply' nextEps k (relTowerID τ 0)
      have hτk : τ ≤ nextEps^[k] (relTowerID τ 0) :=
        ((lt_relTowerID hτ 0).trans_le (by
          rw [← nextEpsIter_nat_eq_iterate]; exact le_nextEpsIter _ _)).le
      change relMuAt τ (nextEps^[k + 1] (relTowerID τ 0)) = ω
      rw [hsucc]
      exact relative_mu_eq_omega_at_nextEps p hτk (hsucc ▸ bd)
  have hμW : muBase τ e = ω := muBase_eq_omega_below_relPhiTwo hτ hτe he_lt_φ heep
  have hν : ∀ b ≤ ω, relNuVal τ e (relLh τ e) b = e * (1 + b) := fun b hb => by
    have h := relNuVal_full_at_mu_omega p hτe heep bd hμω hb
    rwa [hfix] at h
  exact ⟨he_lt1, he_lt_φ, he_lt_T1, hfix, hμω, hμω.trans hμW.symm, hν⟩

/-- **Exact All-Base First-Band Native-vs-Wilken Reduction:**
for every Wilken base `τ ∈ E₁` and every epsilon `α` with `τ < α`, `α < relPhiTwo τ`, and
`α < firstIndex τ p 1`:
1. unconditionally `relKappa τ α = α` and `muBase τ α = ω ≤ relMuAt τ α`;
2. `relMuAt τ α = muBase τ α ↔ relMuAt τ α ≤ ω` (so the entire remaining first-band gap across
   all bases `τ ∈ E₁` is the single upper bound `relMuAt τ α ≤ ω` at limit epsilons below
   `min (relPhiTwo τ) (firstIndex τ p 1)`). -/
theorem rel_mu_bridge_below_relPhiTwo_iff {τ α : O} (hτ : IsE1 τ)
    (hτα : τ < α) (hαφ : α < relPhiTwo τ)
    (hα1 : α < firstIndex τ (addIndec_of_isE1 hτ) 1) (hαep : IsEps α) :
    relKappa τ α = α ∧
    muBase τ α = ω ∧
    muBase τ α ≤ relMuAt τ α ∧
    (relMuAt τ α = muBase τ α ↔ relMuAt τ α ≤ ω) := by
  let p := addIndec_of_isE1 hτ
  obtain ⟨bd, _, hfix⟩ := relKappa_eq_self_of_eps_le_firstIndex_one p hτα hα1.le hαep
  have hμW : muBase τ α = ω := muBase_eq_omega_below_relPhiTwo hτ hτα hαφ hαep
  have hlo : ω ≤ relMuAt τ α := omega_le_relative_mu p hτα hαep bd
  exact ⟨hfix, hμW, hμW.symm ▸ hlo, ⟨fun h => (h.trans hμW).le, fun h => (h.antisymm hlo).trans hμW.symm⟩⟩

end CoupledAllBaseBridge

/-! ### 5. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.val 1 .zero, by decide⟩
private def nOmegaMul2 : NONote := ⟨.oadd nOne.val 2 .zero, by decide⟩
private def nPowOmega : NONote := ⟨.oadd nOmega.val 1 .zero, by decide⟩
private def nPowOmegaEnd : NONote := ⟨.oadd nOmega.val 1 (.oadd nOne.val 1 nOne.val), by decide⟩
private def nPowOmegaMul2 : NONote := ⟨.oadd nOmegaMul2.val 1 .zero, by decide⟩
private def nPowOmegaMul2End : NONote :=
  ⟨.oadd nOmegaMul2.val 1 (.oadd nOne.val 2 nOne.val), by decide⟩

/-- Below `ε₀`: `endpoint (ω ^ ω) = ω ^ ω + ω + 1` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmega :
    endpoint nPowOmega.val = nPowOmegaEnd.val := by decide

theorem r1calc_interval_omegaPowOmega_at_wall :
    intervalCheck nPowOmega nPowOmegaEnd = true := by decide

/-- Below `ε₀`: `endpoint (ω ^ (ω · 2)) = ω ^ (ω · 2) + ω · 2 + 1` (`by decide`). -/
theorem r1calc_endpoint_omegaPowOmegaMul2 :
    endpoint nPowOmegaMul2.val = nPowOmegaMul2End.val := by decide

theorem r1calc_interval_omegaPowOmegaMul2_at_wall :
    intervalCheck nPowOmegaMul2 nPowOmegaMul2End = true := by decide

end R1CalculatorChecks

end

end LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand

#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.addIndec_of_isE1
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.relMuAt_lt_nextEps_of_eps_lt_firstIndex_one
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.relKappa_eq_self_of_eps_le_firstIndex_one
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.relLh_lt_nextEps_of_eps_lt_firstIndex_one
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.relNuVal_full_at_mu_omega
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.relLh_bounds_at_mu_omega
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.relMuAt_eq_muBase_nextEps_unconditional
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.exists_relEpsAbove_eq_of_eps_gt
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.thetaLim_omega1_mul_nat_spec
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.relPhiTwo_spec
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.thetaLim_add_lt_relPhiTwo
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.lt_relEpsAbove_of_lt_relPhiTwo
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.thetaLim_relFirstBand
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.relPhiTwo_isLeast_fixed_point
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.muBase_eq_omega_below_relPhiTwo
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.muBase_relPhiTwo_mul_nat
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.muBase_relPhiTwo
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.relPhiTwo_isLeast_muBase_gt_omega
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.rel_mu_bridge_finite_eps_ladder
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.rel_mu_bridge_below_relPhiTwo_iff
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.r1calc_endpoint_omegaPowOmega
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.r1calc_interval_omegaPowOmega_at_wall
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.r1calc_endpoint_omegaPowOmegaMul2
#print axioms LogicUnity.CrossRepo.WilkenBridgeRelativeFirstBand.r1calc_interval_omegaPowOmegaMul2_at_wall
