import LogicUnity.CrossRepo.DotLinkSixRelativeChainCut
import LogicUnity.CrossRepo.RelativeWallWitness
import LogicUnity.CrossRepo.HeightRelStopsThirdEps
import LogicUnity.CrossRepo.HeightStopsBandPowerLaw
import LogicUnity.CrossRepo.HeightStopsEpsPreimageRigidity
import LogicUnity.CrossRepo.HeightAllLevelTowerBridge
import R1Calculator.Correctness

/-!
# HEIGHT (`Stops`): Unconditional All-Base Relative Band-Power Law, Relative Epsilon-Preimage
Rigidity, Exact 3-Way `RelStops` Epsilon Classification Below `chainCut`, and Cofinal-`RelStops`
Characterization of `infOp τ`

Advances `ROADMAP.md` Queue #1 (`HEIGHT`, `C = W`, **Stops** priority) unconditionally for every
additively indecomposable base `ρ : Ordinal.{0}` (`p : AddIndec ρ`), generalizing the pure-`R₂`
(`ρ = 1`) band-power law (`HeightStopsBandPowerLaw`) and epsilon-preimage rigidity
(`HeightStopsEpsPreimageRigidity`, `A-R1621`) to all `AddIndec ρ` on `[0, indexCut ρ p)` /
`[0, chainCut ρ]`, and closing Caveat 2 of `HeightRelStopsChainCut`.

All theorems are **sorry-free**, use **zero `native_decide`**, and depend only on standard axioms
`[propext, Classical.choice, Quot.sound]`.

### Main Results

1. **Unconditional `RecData` Below `indexCut ρ p` and Relative Additive-Principal Preimage Rigidity:**
   - `boundedExceptions_of_lt_indexCut` and `recData_of_lt_indexCut`: every `ξ < indexCut ρ p`
     satisfies `BoundedExceptions ρ ξ` and `RecData ρ ξ` unconditionally.
   - `nextEps_lt_indexCut`: `α < indexCut ρ p → nextEps α < indexCut ρ p`.
   - `relAddPrincipal_preimage`: for every `0 < ξ < indexCut ρ p`, if `IsPrincipal (· + ·)
     (relKappa ρ ξ)` then `IsPrincipal (· + ·) ξ`.

2. **Unconditional All-Base Relative Band-Power Law & Relative `nextEps` Multiplicative Law:**
   - `rel_band_power_law_joint`, `relKappa_opow_eq_relLh_mul_opow_sub`,
     `relLh_opow_eq_relLh_mul_opow_sub_add`: for every epsilon ordinal `α` with
     `ρ < α < indexCut ρ p` and every `β ∈ (α, nextEps α)`:
     `relLh ρ (relKappa ρ β) < relLh ρ (relKappa ρ α) * ω ^ (β - α)`,
     `relKappa ρ (ω ^ β) = relLh ρ (relKappa ρ α) * ω ^ (β - α)`, and
     `relLh ρ (relKappa ρ (ω ^ β)) = relLh ρ (relKappa ρ α) * ω ^ (β - α) + relLh ρ (relKappa ρ β)`.
   - `relKappa_nextEps_eq_relLh_mul_nextEps`: for every epsilon `α` with `ρ < α < indexCut ρ p`,
     `relKappa ρ (nextEps α) = relLh ρ (relKappa ρ α) * nextEps α
       = (nextEps α) ^ (Ordinal.log (nextEps α) (relLh ρ (relKappa ρ α)) + 1)`.
   - `relKappa_nextEps_isEps_iff`: no successor epsilon `nextEps α < indexCut ρ p` (`ρ < α`) maps
     under `relKappa ρ` to a strictly larger epsilon ordinal.

3. **Unconditional All-Base Relative Epsilon-Preimage Rigidity & Preimage Dichotomy:**
   - `relEps_preimage_isEps`: for every `ξ < indexCut ρ p`,
     `ω ^ (relKappa ρ ξ) = relKappa ρ ξ → ω ^ ξ = ξ`.
   - `relEps_preimage_dichotomy`: for every `ξ < indexCut ρ p` and epsilon `E` with
     `relKappa ρ ξ = E`, either `ξ = E`, or `ξ < E ∧ IsEpsLimit ξ ∧ nextEps ρ < ξ`.

4. **Exact 3-Way `RelStops` Classification at Epsilon Ordinals `≤ chainCut ρ` and Closing Caveat 2
   of `HeightRelStopsChainCut`:**
   - `relStops_le_chainCut_iff`: exact classification of `RelStops ρ L` for all `L ≤ chainCut ρ`.
   - `relStops_eps_iff` & `relStops_eps_mutually_exclusive`: exact 3-way classification of
     `RelStops ρ E` for every epsilon ordinal `E ≤ chainCut ρ`.
   - `relStops_eps_iff_cofinal_relStops`: for every epsilon ordinal `E ≤ chainCut ρ`,
     `RelStops ρ E ↔ ∀ x < E, ∃ L, x < L ∧ L < E ∧ RelStops ρ L`.
   - `relStops_indexCut_iff`, `relStops_relTowerID_succ_classification`, and
     `relStops_infOp_iff_forall_m_exists_relStops_gt_relTowerID` (closes Caveat 2 of
     `HeightRelStopsChainCut`: for every Wilken base `τ ∈ E₁` with `infOp τ ≤ chainCut τ`,
     `RelStops τ (infOp τ) ↔ ∀ m : ℕ, ∃ L, relTowerID τ m < L ∧ L < infOp τ ∧ RelStops τ L`).

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`) and `#print axioms`.**
-/

namespace LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity

open Classical Ordinal OriginalProblems.Patterns Wilken2021
open Order (IsSuccLimit)
open scoped Ordinal
open LogicUnity.CrossRepo.DotAnswerCoreWall (O rel1 admissible_epsilon)
open LogicUnity.CrossRepo.RnCarlson2016Part1Sec2 (AddIndec)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 BoundedReach)
open LogicUnity.CrossRepo.RnCarlsonRecurrence (isSuccLimit_omega0_opow)
open LogicUnity.CrossRepo.RelativeKappaWallRecurrence
  (HasRelKappa relKappa relLh relKappa_zero relKappa_strictMono relKappa_mono le_relKappa
   relKappa_min1 relKappa_limit relKappa_limit_eq_iSup_lh relKappa_of_lt_rho relKappa_rho
   relKappa_cell_interior relKappa_cell_endpoint relKappa_dvd_iff relKappa_mul_add_opow_shift
   relLh_mul_add_opow_shift relLh_add_of_dvd_wall relLh_zero relLh_eq_of_isLh
   relLh_lt_relKappa_of_lt relKappa_le_relLh boundedReach_of_lt_hasRelKappa hasRelKappa_of_lt)
open LogicUnity.CrossRepo.RelativeBelowEpsilon (relKappa_nextEps)
open LogicUnity.CrossRepo.DotRelativeWitnessedRecurrence (RecData)
open LogicUnity.CrossRepo.RelativeWallWitness (BoundedExceptions recData_of_bounded)
open LogicUnity.CrossRepo.DotLinkSixCanonicalChains (firstIndex firstIndex_spec)
open LogicUnity.CrossRepo.DotLinkSixRelativeChainCut
  (indexCut chainCut index_lt_cut indexCut_isSuccLimit indexCut_epsilon
   has_before_indexCut kappa_indexCut_eq_chainCut indexCut_le_chainCut)
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
  (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open LogicUnity.CrossRepo.NativeMuFirstLevel (nextEps_spec)
open LogicUnity.CrossRepo.HeightStopsEpsilonBoundary (RelStops)
open LogicUnity.CrossRepo.HeightRelStopsThirdEps
  (relStops_zero min1_of_relStops relStops_relKappa_of_isSuccLimit
   relStops_pos_lt_relKappa_iff_omega_mul)
open LogicUnity.CrossRepo.HeightStopsBandPowerLaw
  (isPrincipal_add_mul_opow mul_eps_eq_opow_succ_log)
open LogicUnity.CrossRepo.HeightChainIndexMuDichotomy (IsEpsLimit)
open LogicUnity.CrossRepo.HeightRelBaseWilkenMuTower
  (relTowerID relTowerID_lt_infOp iSup_relTowerID_eq_infOp isEps_relTowerID isEps_infOp)

/-! ### 0. Pure Ordinal Arithmetic Helpers -/

section OrdinalHelpers

private theorem eps_one_lt {E : O} (hE : (ω : O) ^ E = E) : (1 : O) < E :=
  (admissible_epsilon hE).1

private theorem eps_pos {E : O} (hE : (ω : O) ^ E = E) : (0 : O) < E :=
  zero_lt_one.trans (eps_one_lt hE)

private theorem eps_isSuccLimit {E : O} (hE : (ω : O) ^ E = E) : IsSuccLimit E :=
  hE ▸ isSuccLimit_omega0_opow (eps_pos hE)

private theorem eps_isPrincipal_add {E : O} (hE : (ω : O) ^ E = E) : IsPrincipal (· + ·) E :=
  hE ▸ Ordinal.isPrincipal_add_omega0_opow E

private theorem eps_isPrincipal_mul {E : O} (hE : (ω : O) ^ E = E) : IsPrincipal (· * ·) E := by
  have hEE : (ω : O) ^ ((ω : O) ^ E) = E := by rw [hE, hE]
  exact hEE ▸ Ordinal.isPrincipal_mul_omega0_opow_opow E

private theorem opow_lt_nextEps {α β : O} (hβ : β < nextEps α) : (ω : O) ^ β < nextEps α :=
  ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hβ).trans_eq (nextEps_isEps α)

private theorem sub_pos_of_lt {α β : O} (h : α < β) : 0 < β - α := by
  by_contra h0
  have h0' : β - α = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
  have hba := Ordinal.add_sub_cancel_of_le h.le
  rw [h0', add_zero] at hba
  exact h.ne hba

private theorem sub_lt_sub_of_lt {α γ β : O} (hαγ : α ≤ γ) (hγβ : γ < β) :
    γ - α < β - α := by
  by_contra hge
  have hle : β - α ≤ γ - α := not_lt.1 hge
  have h1 : α + (β - α) ≤ α + (γ - α) := add_le_add_right hle α
  rw [Ordinal.add_sub_cancel_of_le (hαγ.trans hγβ.le), Ordinal.add_sub_cancel_of_le hαγ] at h1
  exact hγβ.not_ge h1

private theorem sub_isSuccLimit_of_isSuccLimit {α β : O} (hαβ : α < β) (hlim : IsSuccLimit β) :
    IsSuccLimit (β - α) := by
  refine Ordinal.isSuccLimit_iff.2 ⟨(sub_pos_of_lt hαβ).ne', ?_⟩
  intro x hx
  have h1 : α + x < β := by
    calc α + x < α + (β - α) := (add_lt_add_iff_left α).2 hx.lt
      _ = β := Ordinal.add_sub_cancel_of_le hαβ.le
  have h2 : α + (x + 1) < β := by
    rw [← add_assoc]
    simpa [Order.succ_eq_add_one] using hlim.succ_lt h1
  have h3 : x + 1 < β - α := by
    by_contra hge
    have h4 : α + (β - α) ≤ α + (x + 1) := add_le_add_right (not_lt.1 hge) α
    rw [Ordinal.add_sub_cancel_of_le hαβ.le] at h4
    exact h2.not_ge h4
  exact hx.2 (lt_add_one x) h3

private theorem isEps_sSup {S : Set O} (hne : S.Nonempty) (hbdd : BddAbove S)
    (hep : ∀ e ∈ S, (ω : O) ^ e = e) :
    (ω : O) ^ (sSup S) = sSup S := by
  apply le_antisymm
  · rcases Ordinal.zero_or_succ_or_isSuccLimit (sSup S) with h0 | ⟨u, hu⟩ | hlim
    · obtain ⟨e, heS⟩ := hne
      have hpos : (0 : O) < sSup S := (eps_pos (hep e heS)).trans_le (le_csSup hbdd heS)
      exact absurd h0 hpos.ne'
    · have hult : u < sSup S := hu ▸ lt_add_one u
      obtain ⟨e, heS, hue⟩ := (lt_csSup_iff hbdd hne).1 hult
      have heq : e = sSup S :=
        le_antisymm (le_csSup hbdd heS) (hu.symm ▸ Order.add_one_le_of_lt hue)
      exact heq ▸ (hep e heS).le
    · rw [(Ordinal.isNormal_opow Ordinal.one_lt_omega0).apply_of_isSuccLimit hlim]
      refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
      obtain ⟨e, heS, hxe⟩ := (lt_csSup_iff hbdd hne).1 hx
      calc (ω : O) ^ x ≤ (ω : O) ^ e := Ordinal.opow_le_opow_right Ordinal.omega0_pos hxe.le
        _ = e := hep e heS
        _ ≤ sSup S := le_csSup hbdd heS
  · exact Ordinal.right_le_opow (sSup S) Ordinal.one_lt_omega0

private theorem addIndec_eq_omega0_opow {ρ : O} (p : AddIndec ρ) :
    ∃ δ : O, ρ = (ω : O) ^ δ := by
  have hpr : IsPrincipal (· + ·) ρ := fun a b ha hb => p.2 a b ha hb
  obtain ⟨δ, hδ⟩ := (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hpr).resolve_left p.ne_zero
  exact ⟨δ, hδ.symm⟩

/-- For any `AddIndec ρ`, epsilon `α > ρ`, and `γ ≥ α`, `ρ * ω ^ γ = ω ^ γ`. -/
theorem rho_mul_opow_eq_self {ρ α γ : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαep : (ω : O) ^ α = α) (hαγ : α ≤ γ) :
    ρ * (ω : O) ^ γ = (ω : O) ^ γ := by
  obtain ⟨δ, rfl⟩ := addIndec_eq_omega0_opow p
  have hδα : δ < α := by
    by_contra hge
    have hle : (ω : O) ^ α ≤ (ω : O) ^ δ :=
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone (not_lt.1 hge)
    rw [hαep] at hle
    exact hρα.not_ge hle
  have hδadd : δ + α = α := (eps_isPrincipal_add hαep).add_eq_right hδα
  have hδγ : δ + γ = γ := by
    have hdecomp : α + (γ - α) = γ := Ordinal.add_sub_cancel_of_le hαγ
    calc δ + γ = δ + (α + (γ - α)) := by rw [hdecomp]
      _ = (δ + α) + (γ - α) := (add_assoc _ _ _).symm
      _ = α + (γ - α) := by rw [hδadd]
      _ = γ := hdecomp
  rw [← Ordinal.opow_add, hδγ]

/-- Every additively principal ordinal strictly above `ρ` (`AddIndec ρ`) is divisible by `ρ`. -/
private theorem dvd_of_addIndec_lt_principal {ρ K : O} (p : AddIndec ρ)
    (hρK : ρ < K) (hKpr : IsPrincipal (· + ·) K) : ρ ∣ K := by
  obtain ⟨δ, rfl⟩ := addIndec_eq_omega0_opow p
  have hK0 : K ≠ 0 := (p.pos.trans hρK).ne'
  obtain ⟨γ, hγ⟩ := (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hKpr).resolve_left hK0
  have hδγ : δ ≤ γ := by
    by_contra hlt
    have h1 : (ω : O) ^ γ < (ω : O) ^ δ :=
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (lt_of_not_ge hlt)
    exact hρK.not_gt (hγ ▸ h1)
  refine ⟨(ω : O) ^ (γ - δ), ?_⟩
  rw [← Ordinal.opow_add, Ordinal.add_sub_cancel_of_le hδγ]
  exact hγ.symm

/-- Every non-principal limit ordinal `q` decomposes as `q = q₀ + ω ^ β` with `0 < β`,
`0 < q₀ < q`, and `ω ^ β < q`. -/
private theorem exists_add_opow_last_of_not_principal {q : O}
    (hlim : IsSuccLimit q) (hnot : ¬ IsPrincipal (· + ·) q) :
    ∃ q₀ β : O, 0 < β ∧ 0 < q₀ ∧ q₀ < q ∧ (ω : O) ^ β < q ∧ q = q₀ + (ω : O) ^ β := by
  obtain ⟨q₀, β, hq_eq, _⟩ := RnCarlsonRecurrence.exists_add_opow_last q hlim.bot_lt
  have hβ0 : 0 < β := by
    by_contra h0
    have h0' : β = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    rw [h0', Ordinal.opow_zero] at hq_eq
    exact (hlim.add_one_lt ((lt_add_one q₀).trans_eq hq_eq.symm)).ne hq_eq.symm
  have hq₀0 : 0 < q₀ := by
    rcases eq_zero_or_pos q₀ with rfl | hp
    · rw [zero_add] at hq_eq
      exact absurd (hq_eq.symm ▸ Ordinal.isPrincipal_add_omega0_opow β) hnot
    · exact hp
  have hq₀_lt : q₀ < q :=
    (lt_add_of_pos_right q₀ (Ordinal.opow_pos β Ordinal.omega0_pos)).trans_eq hq_eq.symm
  have hpow_lt : (ω : O) ^ β < q := by
    have hle : (ω : O) ^ β ≤ q := by rw [hq_eq]; exact le_add_self
    refine hle.lt_of_ne ?_
    intro heq
    exact hnot (heq ▸ Ordinal.isPrincipal_add_omega0_opow β)
  exact ⟨q₀, β, hβ0, hq₀0, hq₀_lt, hpow_lt, hq_eq⟩

end OrdinalHelpers

/-! ### 1. Unconditional `RecData` Below `indexCut ρ p` and Relative Additive-Principal Preimage Rigidity -/

section RecDataAndAddPrincipal

/-- Every index `ξ < indexCut ρ p` satisfies `BoundedExceptions ρ ξ` unconditionally. -/
theorem boundedExceptions_of_lt_indexCut {ρ ξ : O} (p : AddIndec ρ) (hξ : ξ < indexCut ρ p) :
    BoundedExceptions ρ ξ := fun _ hi _ _ =>
  boundedReach_of_lt_hasRelKappa (kappa_indexCut_eq_chainCut p).1 (hi.trans_lt hξ)

/-- Every index `ξ < indexCut ρ p` satisfies `RecData ρ ξ` unconditionally. -/
theorem recData_of_lt_indexCut {ρ ξ : O} (p : AddIndec ρ) (hξ : ξ < indexCut ρ p) :
    RecData ρ ξ :=
  recData_of_bounded p ξ (boundedExceptions_of_lt_indexCut p hξ)

/-- `indexCut ρ p` is closed under `nextEps`. -/
theorem nextEps_lt_indexCut {ρ α : O} (p : AddIndec ρ) (hα : α < indexCut ρ p) :
    nextEps α < indexCut ρ p := by
  obtain ⟨d, hαd⟩ := Ordinal.lt_iSup_iff.1 hα
  have hdep : (ω : O) ^ (firstIndex ρ p d) = firstIndex ρ p d :=
    (DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p (firstIndex_spec ρ p d).2.2).2
  exact (nextEps_le_of_lt_eps hαd hdep).trans_lt (index_lt_cut p d)

/-- `nextEps ρ < indexCut ρ p` for every `AddIndec ρ`. -/
theorem nextEps_rho_lt_indexCut {ρ : O} (p : AddIndec ρ) :
    nextEps ρ < indexCut ρ p := by
  have h0ep := DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p (firstIndex_spec ρ p 0).2.2
  exact (nextEps_le_of_lt_eps h0ep.1 h0ep.2).trans_lt (index_lt_cut p 0)

/-- **Unconditional all-base relative additive-principal preimage rigidity:**
for every `AddIndec ρ` and every `0 < ξ < indexCut ρ p`, if `relKappa ρ ξ` is additively
principal, then `ξ` is additively principal. -/
theorem relAddPrincipal_preimage {ρ ξ : O} (p : AddIndec ρ)
    (hξ : ξ < indexCut ρ p)
    (hpr : IsPrincipal (· + ·) (relKappa ρ ξ)) :
    IsPrincipal (· + ·) ξ := by
  rcases le_or_gt ξ ρ with hle | hgt
  · rcases hle.lt_or_eq with hlt | rfl
    · rw [(relKappa_of_lt_rho p hlt).2.1] at hpr; exact hpr
    · rw [(relKappa_rho p).2.1] at hpr; exact hpr
  · have Hξ : HasRelKappa ρ ξ := has_before_indexCut p hξ
    have hρK : ρ < relKappa ρ ξ := by
      calc ρ = relKappa ρ ρ := (relKappa_rho p).2.1.symm
        _ < relKappa ρ ξ := relKappa_strictMono Hξ hgt
    have hDvdK : ρ ∣ relKappa ρ ξ := dvd_of_addIndec_lt_principal p hρK hpr
    have hDvdξ : ρ ∣ ξ := (relKappa_dvd_iff p ξ Hξ).1 hDvdK
    obtain ⟨q, hξq⟩ := hDvdξ
    have h1q : (1 : O) < q := by
      by_contra hle
      have hq1 : q ≤ 1 := not_lt.1 hle
      have : ξ ≤ ρ := by
        calc ξ = ρ * q := hξq
          _ ≤ ρ * 1 := mul_le_mul_right hq1 ρ
          _ = ρ := mul_one ρ
      exact hgt.not_ge this
    have hqpr : IsPrincipal (· + ·) q := by
      by_contra hnot
      rcases Ordinal.zero_or_succ_or_isSuccLimit q with rfl | ⟨q₀, hq⟩ | hqlim
      · exact (zero_lt_one.trans h1q).ne' rfl
      · have hq' : q = q₀ + 1 := by simpa [Order.succ_eq_add_one] using hq.symm
        have hξ_eq : ξ = ρ * q₀ + ρ := by rw [hξq, hq', mul_add, mul_one]
        have hlt : ρ * q₀ < ξ := by rw [hξ_eq]; exact lt_add_of_pos_right _ p.pos
        have Hq₀ : HasRelKappa ρ (ρ * q₀) := hasRelKappa_of_lt Hξ hlt
        have Bq₀ : BoundedReach (rel1 ρ) (relKappa ρ (ρ * q₀)) :=
          boundedReach_of_lt_hasRelKappa Hξ hlt
        have hend := relKappa_cell_endpoint p Hq₀ Bq₀
        have hKeq : relKappa ρ ξ = relLh ρ (relKappa ρ (ρ * q₀)) + ρ := by
          rw [hξ_eq]; exact hend.2.1
        have h1 : relLh ρ (relKappa ρ (ρ * q₀)) < relKappa ρ ξ :=
          relLh_lt_relKappa_of_lt p.pos Hξ hlt
        exact (hpr h1 hρK).ne hKeq.symm
      · obtain ⟨q₀, β, hβ0, _, hq₀q, hpowq, hq_eq⟩ :=
          exists_add_opow_last_of_not_principal hqlim hnot
        have hq₀_lt : ρ * q₀ < ξ := by
          rw [hξq]; exact (mul_lt_mul_iff_right₀ p.pos).2 hq₀q
        have Hq₀ : HasRelKappa ρ (ρ * q₀) := hasRelKappa_of_lt Hξ hq₀_lt
        have Bq₀ : BoundedReach (rel1 ρ) (relKappa ρ (ρ * q₀)) :=
          boundedReach_of_lt_hasRelKappa Hξ hq₀_lt
        have hpow_lt : ρ * (ω : O) ^ β < ξ := by
          rw [hξq]; exact (mul_lt_mul_iff_right₀ p.pos).2 hpowq
        have Hpow : HasRelKappa ρ (ρ * (ω : O) ^ β) := hasRelKappa_of_lt Hξ hpow_lt
        have hsh := (relKappa_mul_add_opow_shift p hβ0 Hq₀ Bq₀).2 Hpow
        have hKeq : relKappa ρ ξ =
            relKappa ρ (ρ * (q₀ + 1)) + relKappa ρ (ρ * (ω : O) ^ β) := by
          rw [hξq, hq_eq]; exact hsh
        have hq₀1_lt : q₀ + 1 < q := by
          simpa [Order.succ_eq_add_one] using hqlim.succ_lt hq₀q
        have h1 : relKappa ρ (ρ * (q₀ + 1)) < relKappa ρ ξ :=
          relKappa_strictMono Hξ (by rw [hξq]; exact (mul_lt_mul_iff_right₀ p.pos).2 hq₀1_lt)
        have h2 : relKappa ρ (ρ * (ω : O) ^ β) < relKappa ρ ξ :=
          relKappa_strictMono Hξ hpow_lt
        exact (hpr h1 h2).ne hKeq.symm
    obtain ⟨δ, hρδ⟩ := addIndec_eq_omega0_opow p
    have hq0 : q ≠ 0 := (zero_lt_one.trans h1q).ne'
    obtain ⟨β, hqβ⟩ := (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hqpr).resolve_left hq0
    have hξ_pow : ξ = (ω : O) ^ (δ + β) := by
      rw [hξq, hρδ, ← hqβ, Ordinal.opow_add]
    rw [hξ_pow]
    exact Ordinal.isPrincipal_add_omega0_opow (δ + β)

end RecDataAndAddPrincipal

/-! ### 2. Unconditional All-Base Relative Band-Power Law and Relative `nextEps` Law -/

section RelBandPowerLaw

/-- Helper: finite-multiple upper and lower bounds on `relLh ρ (relKappa ρ (ω ^ γ * n))`
when `ρ * ω ^ γ = ω ^ γ` and `ω ^ γ * n < indexCut ρ p`. -/
private theorem relLh_opow_mul_nat_bounds {ρ α γ : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαep : (ω : O) ^ α = α) (hαγ : α ≤ γ)
    (hpow_cut : (ω : O) ^ γ < indexCut ρ p) :
    ∀ n : ℕ, 0 < n →
      relLh ρ (relKappa ρ ((ω : O) ^ γ)) * (n : O) ≤
        relLh ρ (relKappa ρ ((ω : O) ^ γ * (n : O))) ∧
      relLh ρ (relKappa ρ ((ω : O) ^ γ * (n : O))) + ρ ≤
        (relLh ρ (relKappa ρ ((ω : O) ^ γ)) + ρ) * (n : O) := by
  have hγpos : 0 < γ := (eps_pos hαep).trans_le hαγ
  have hρpow : ρ * (ω : O) ^ γ = (ω : O) ^ γ := rho_mul_opow_eq_self p hρα hαep hαγ
  have hcut_ep : (ω : O) ^ (indexCut ρ p) = indexCut ρ p := indexCut_epsilon p
  have hmul_cut : ∀ m : ℕ, (ω : O) ^ γ * (m : O) < indexCut ρ p := fun m =>
    eps_isPrincipal_mul hcut_ep hpow_cut
      ((Ordinal.natCast_lt_omega0 m).trans
        (by
          have h1 : (ω : O) < indexCut ρ p := by
            have := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (eps_one_lt hcut_ep)
            rwa [Ordinal.opow_one, hcut_ep] at this
          exact h1))
  intro n
  induction n with
  | zero => intro h0; exact (Nat.lt_irrefl 0 h0).elim
  | succ k ih =>
    intro _
    cases k with
    | zero =>
      simp
    | succ m =>
      have hm_pos : 0 < m + 1 := Nat.succ_pos m
      obtain ⟨hlo_m, hhi_m⟩ := ih hm_pos
      have hq₀_eq : ρ * ((ω : O) ^ γ * ((m + 1 : ℕ) : O)) = (ω : O) ^ γ * ((m + 1 : ℕ) : O) := by
        rw [← mul_assoc, hρpow]
      have Hq₀ : HasRelKappa ρ (ρ * ((ω : O) ^ γ * ((m + 1 : ℕ) : O))) := by
        rw [hq₀_eq]; exact has_before_indexCut p (hmul_cut (m + 1))
      have Bq₀ : BoundedReach (rel1 ρ) (relKappa ρ (ρ * ((ω : O) ^ γ * ((m + 1 : ℕ) : O)))) := by
        rw [hq₀_eq]
        exact boundedReach_of_lt_hasRelKappa (kappa_indexCut_eq_chainCut p).1 (hmul_cut (m + 1))
      have Hpow : HasRelKappa ρ (ρ * (ω : O) ^ γ) := by
        rw [hρpow]; exact has_before_indexCut p hpow_cut
      have Bpow : BoundedReach (rel1 ρ) (relKappa ρ (ρ * (ω : O) ^ γ)) := by
        rw [hρpow]
        exact boundedReach_of_lt_hasRelKappa (kappa_indexCut_eq_chainCut p).1 hpow_cut
      have hsh := (relLh_mul_add_opow_shift p hγpos Hq₀ Bq₀ Hpow Bpow).1
      have hend := (relKappa_cell_endpoint p Hq₀ Bq₀).2.1
      have h1eq : ρ * ((ω : O) ^ γ * ((m + 1 : ℕ) : O)) + ρ =
          ρ * ((ω : O) ^ γ * ((m + 1 : ℕ) : O) + 1) := by rw [mul_add, mul_one]
      rw [h1eq] at hend
      have hm2 : ((m + 1 + 1 : ℕ) : O) = ((m + 1 : ℕ) : O) + 1 := by norm_cast
      have hlhs_idx : ρ * ((ω : O) ^ γ * ((m + 1 : ℕ) : O) + (ω : O) ^ γ) =
          (ω : O) ^ γ * ((m + 1 + 1 : ℕ) : O) := by
        rw [mul_add, hq₀_eq, hρpow, hm2, mul_add, mul_one]
      rw [hlhs_idx, hend, hq₀_eq, hρpow] at hsh
      constructor
      · rw [hsh, hm2, mul_add, mul_one]
        exact add_le_add_left (hlo_m.trans le_self_add) _
      · rw [hsh, add_assoc, hm2, mul_add, mul_one]
        exact add_le_add_left hhi_m _

/-- Helper: `relLh ρ (relKappa ρ (ω ^ γ)) * ω ≤ relKappa ρ (ω ^ γ * ω)`. -/
private theorem relLh_opow_mul_omega_le_relKappa {ρ α γ : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαep : (ω : O) ^ α = α) (hαγ : α ≤ γ)
    (hpowω_cut : (ω : O) ^ γ * ω < indexCut ρ p) :
    relLh ρ (relKappa ρ ((ω : O) ^ γ)) * ω ≤ relKappa ρ ((ω : O) ^ γ * ω) := by
  have hpow_cut : (ω : O) ^ γ < indexCut ρ p :=
    (lt_mul_of_one_lt_right (Ordinal.opow_pos γ Ordinal.omega0_pos) Ordinal.one_lt_omega0).trans
      hpowω_cut
  have hLpos : 0 < relLh ρ (relKappa ρ ((ω : O) ^ γ)) := by
    have hH := has_before_indexCut p hpow_cut
    have hB := boundedReach_of_lt_hasRelKappa (kappa_indexCut_eq_chainCut p).1 hpow_cut
    exact (Ordinal.opow_pos γ Ordinal.omega0_pos).trans_le
      ((le_relKappa hH).trans (relKappa_le_relLh p.pos hB))
  have Hω : HasRelKappa ρ ((ω : O) ^ γ * ω) := has_before_indexCut p hpowω_cut
  refine le_of_forall_lt fun z hz => ?_
  obtain ⟨x, hx, hzx⟩ :=
    ((Ordinal.isNormal_mul_right hLpos).lt_iff_exists_lt Ordinal.isSuccLimit_omega0).1 hz
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hx
  have hn1 : (n : O) ≤ ((n + 1 : ℕ) : O) := by exact_mod_cast Nat.le_succ n
  have hlt_idx : (ω : O) ^ γ * ((n + 1 : ℕ) : O) < (ω : O) ^ γ * ω :=
    (Ordinal.isNormal_mul_right (Ordinal.opow_pos γ Ordinal.omega0_pos)).strictMono
      (Ordinal.natCast_lt_omega0 (n + 1))
  calc z < relLh ρ (relKappa ρ ((ω : O) ^ γ)) * (n : O) := hzx
    _ ≤ relLh ρ (relKappa ρ ((ω : O) ^ γ)) * ((n + 1 : ℕ) : O) := mul_le_mul_right hn1 _
    _ ≤ relLh ρ (relKappa ρ ((ω : O) ^ γ * ((n + 1 : ℕ) : O))) :=
        (relLh_opow_mul_nat_bounds p hρα hαep hαγ hpow_cut (n + 1) (Nat.succ_pos n)).1
    _ < relKappa ρ ((ω : O) ^ γ * ω) := relLh_lt_relKappa_of_lt p.pos Hω hlt_idx

/-- **Joint strong induction proving the unconditional all-base relative band-power law:**
for every `AddIndec ρ`, every epsilon ordinal `α` with `ρ < α < indexCut ρ p`, and every
`β ∈ (α, nextEps α)`:
1. `relLh ρ (relKappa ρ β) < relLh ρ (relKappa ρ α) * ω ^ (β - α)`, and
2. `relKappa ρ (ω ^ β) = relLh ρ (relKappa ρ α) * ω ^ (β - α)`. -/
theorem rel_band_power_law_joint {ρ α : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαcut : α < indexCut ρ p) (hαep : (ω : O) ^ α = α) :
    ∀ β : O, α < β → β < nextEps α →
      relLh ρ (relKappa ρ β) < relLh ρ (relKappa ρ α) * (ω : O) ^ (β - α) ∧
        relKappa ρ ((ω : O) ^ β) = relLh ρ (relKappa ρ α) * (ω : O) ^ (β - α) := by
  set E := nextEps α
  set M := relLh ρ (relKappa ρ α)
  have hEcut : E < indexCut ρ p := nextEps_lt_indexCut p hαcut
  have hαpos : (0 : O) < α := eps_pos hαep
  have Hα : HasRelKappa ρ α := has_before_indexCut p hαcut
  have Bα : BoundedReach (rel1 ρ) (relKappa ρ α) :=
    boundedReach_of_lt_hasRelKappa (kappa_indexCut_eq_chainCut p).1 hαcut
  have hα_le_M : α ≤ M := (le_relKappa Hα).trans (relKappa_le_relLh p.pos Bα)
  have hρ_lt_M : ρ < M := hρα.trans_le hα_le_M
  have hMpos : (0 : O) < M := hαpos.trans_le hα_le_M
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hαβ hβE
    have hβcut : β < indexCut ρ p := hβE.trans hEcut
    have hpowE : (ω : O) ^ β < E := opow_lt_nextEps hβE
    have hpowcut : (ω : O) ^ β < indexCut ρ p := hpowE.trans hEcut
    have hdpos : 0 < β - α := sub_pos_of_lt hαβ
    have hpr_target : IsPrincipal (· + ·) (M * (ω : O) ^ (β - α)) :=
      isPrincipal_add_mul_opow hMpos hdpos
    have hM_lt_target : M < M * (ω : O) ^ (β - α) := by
      have h1lt : (1 : O) < (ω : O) ^ (β - α) := by
        rw [← Ordinal.opow_zero (ω : O)]
        exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hdpos
      simpa using (Ordinal.isNormal_mul_right hMpos).strictMono h1lt
    have hρ_lt_target : ρ < M * (ω : O) ^ (β - α) := hρ_lt_M.trans hM_lt_target
    -- Part A: `relLh ρ (relKappa ρ β) < M * ω ^ (β - α)`
    have hA : relLh ρ (relKappa ρ β) < M * (ω : O) ^ (β - α) := by
      set c := Ordinal.log ω β
      have hβpos : (0 : O) < β := hαpos.trans hαβ
      have hcle : (ω : O) ^ c ≤ β := Ordinal.opow_log_le_self ω hβpos.ne'
      have hα_le_c : α ≤ c := by
        by_contra hlt
        have hcα : c < α := lt_of_not_ge hlt
        have hc1α : c + 1 < α := by
          simpa [Order.succ_eq_add_one] using (eps_isSuccLimit hαep).succ_lt hcα
        have hlt_pow : β < (ω : O) ^ (c + 1) :=
          Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 β
        have hpow_lt : (ω : O) ^ (c + 1) < α := by
          rw [← hαep]; exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hc1α
        exact hαβ.not_ge (hlt_pow.trans hpow_lt).le
      by_cases heq : (ω : O) ^ c = β
      · -- Case A1: `β = ω ^ c` (non-epsilon)
        have hα_lt_c : α < c := lt_of_le_of_ne hα_le_c fun hca => by
          rw [← hca, hαep] at heq; exact hαβ.ne heq
        have hc_lt_β : c < β :=
          lt_of_le_of_ne (by rw [← heq]; exact Ordinal.right_le_opow c Ordinal.one_lt_omega0)
            fun hcβ => by
              have hcep : (ω : O) ^ c = c := by rw [heq, hcβ]
              exact (nextEps_le_of_lt_eps hα_lt_c hcep).not_gt (hcβ ▸ hβE)
        have hih_c := ih c hc_lt_β hα_lt_c (hc_lt_β.trans hβE)
        have hrec := (recData_of_lt_indexCut p hβcut).2.2.2.2 c
          (by rw [rho_mul_opow_eq_self p hρα hαep hα_le_c, heq])
        have hκc : relKappa ρ β = M * (ω : O) ^ (c - α) := by rw [← heq]; exact hih_c.2
        have hsub_lt : c - α < β - α := sub_lt_sub_of_lt hα_lt_c.le hc_lt_β
        have hsucc_le : (c - α) + 1 ≤ β - α := Order.add_one_le_of_lt hsub_lt
        calc relLh ρ (relKappa ρ β)
            = M * (ω : O) ^ (c - α) + relLh ρ (relKappa ρ c) := by rw [hrec, hκc]
          _ < M * (ω : O) ^ (c - α) + M * (ω : O) ^ (c - α) :=
              (add_lt_add_iff_left _).2 hih_c.1
          _ = M * ((ω : O) ^ (c - α) * (2 : O)) := by
              rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one, mul_add]
          _ < M * ((ω : O) ^ (c - α) * ω) :=
              (Ordinal.isNormal_mul_right hMpos).strictMono
                ((Ordinal.isNormal_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)).strictMono
                  (Ordinal.natCast_lt_omega0 2))
          _ = M * (ω : O) ^ ((c - α) + 1) := by rw [Ordinal.opow_add, Ordinal.opow_one]
          _ ≤ M * (ω : O) ^ (β - α) :=
              mul_le_mul_right ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone hsucc_le) M
      · -- Case A2: `β = ω ^ c + b` with `0 < b < β`
        have hpow_lt_β : (ω : O) ^ c < β := lt_of_le_of_ne hcle heq
        set b := β - (ω : O) ^ c
        have hβ_decomp : (ω : O) ^ c + b = β := Ordinal.add_sub_cancel_of_le hcle
        have hb_pos : 0 < b := sub_pos_of_lt hpow_lt_β
        have hb_lt_β : b < β := by
          refine (Ordinal.sub_le_self β ((ω : O) ^ c)).lt_of_ne fun hbβ => ?_
          have hlt1 : β < (ω : O) ^ (c + 1) :=
            Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 β
          have hadd_eq : (ω : O) ^ c + β = β := by simpa [b, hbβ] using hβ_decomp
          have hdiv_lt : β / (ω : O) ^ c < ω := by
            rw [← Ordinal.lt_mul_iff_div_lt (Ordinal.opow_pos c Ordinal.omega0_pos).ne']
            simpa [Ordinal.opow_add, Ordinal.opow_one] using hlt1
          obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hdiv_lt
          set r := β % (ω : O) ^ c
          have hβ_eq : β = (ω : O) ^ c * (n : O) + r := by
            rw [← hn]; exact (Ordinal.div_add_mod β ((ω : O) ^ c)).symm
          have h1n : (1 : O) + (n : O) = ((n + 1 : ℕ) : O) := by norm_cast; omega
          have hsucc_eq : (ω : O) ^ c + β = (ω : O) ^ c * ((n + 1 : ℕ) : O) + r := by
            calc (ω : O) ^ c + β
                = (ω : O) ^ c + ((ω : O) ^ c * (n : O) + r) := by rw [hβ_eq]
              _ = ((ω : O) ^ c * 1 + (ω : O) ^ c * (n : O)) + r := by rw [mul_one, add_assoc]
              _ = (ω : O) ^ c * (1 + (n : O)) + r := by rw [← mul_add]
              _ = (ω : O) ^ c * ((n + 1 : ℕ) : O) + r := by rw [h1n]
          have hge : (ω : O) ^ c * ((n + 1 : ℕ) : O) ≤ β := by
            rw [← hadd_eq, hsucc_eq]; exact le_self_add
          have hlt_n1 : β < (ω : O) ^ c * ((n + 1 : ℕ) : O) := by
            rw [hβ_eq, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
            exact (add_lt_add_iff_left _).2
              (Ordinal.mod_lt β (Ordinal.opow_pos c Ordinal.omega0_pos).ne')
          exact hlt_n1.not_ge hge
        have hpow_lh : relLh ρ (relKappa ρ ((ω : O) ^ c)) < M * (ω : O) ^ (β - α) := by
          rcases hα_le_c.lt_or_eq with hαc | rfl
          · have hα_lt_pow : α < (ω : O) ^ c := by
              rw [← hαep]; exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hαc
            have hih_pow := ih ((ω : O) ^ c) hpow_lt_β hα_lt_pow (hpow_lt_β.trans hβE)
            have hsub_le : (ω : O) ^ c - α ≤ β - α :=
              (sub_lt_sub_of_lt hα_lt_pow.le hpow_lt_β).le
            exact hih_pow.1.trans_le
              (mul_le_mul_right ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone hsub_le) M)
          · rw [hαep]; exact hM_lt_target
        have Hc : HasRelKappa ρ ((ω : O) ^ c) := has_before_indexCut p (hpow_lt_β.trans hβcut)
        have Bc : BoundedReach (rel1 ρ) (relKappa ρ ((ω : O) ^ c)) :=
          boundedReach_of_lt_hasRelKappa (kappa_indexCut_eq_chainCut p).1 (hpow_lt_β.trans hβcut)
        rcases lt_trichotomy b ρ with hbρ | rfl | hρb
        · -- `b < ρ`: cell interior
          have hint := relKappa_cell_interior p Hc Bc b hb_pos hbρ
          calc relLh ρ (relKappa ρ β)
              = relLh ρ (relKappa ρ ((ω : O) ^ c + b)) := by rw [hβ_decomp]
            _ = relLh ρ (relKappa ρ ((ω : O) ^ c)) + b := by
                rw [hint.2.1, relLh_eq_of_isLh hint.2.2.2.1]
            _ < M * (ω : O) ^ (β - α) := hpr_target hpow_lh (hbρ.trans hρ_lt_target)
        · -- `b = ρ`: cell endpoint
          have hend := relKappa_cell_endpoint p Hc Bc
          calc relLh b (relKappa b β)
              = relLh b (relKappa b ((ω : O) ^ c + b)) := by rw [hβ_decomp]
            _ = relLh b (relKappa b ((ω : O) ^ c)) + b := by
                rw [hend.2.1, relLh_eq_of_isLh hend.2.2.2.1]
            _ < M * (ω : O) ^ (β - α) := hpr_target hpow_lh hρ_lt_target
        · -- `ρ < b`: divisible hard wall at `ω ^ c + ρ` plus `b' = b - ρ`
          set b' := b - ρ
          have hb'_pos : 0 < b' := sub_pos_of_lt hρb
          have hb'_le_b : b' ≤ b := Ordinal.sub_le_self b ρ
          have hb'_lt_β : b' < β := hb'_le_b.trans_lt hb_lt_β
          have hb_eq : ρ + b' = b := Ordinal.add_sub_cancel_of_le hρb.le
          have hβ_eq' : ((ω : O) ^ c + ρ) + b' = β := by rw [add_assoc, hb_eq, hβ_decomp]
          have hend := relKappa_cell_endpoint p Hc Bc
          have Hcρ := hend.1
          have hLhcρ : relLh ρ (relKappa ρ ((ω : O) ^ c + ρ)) =
              relLh ρ (relKappa ρ ((ω : O) ^ c)) + ρ := by
            rw [hend.2.1]; exact relLh_eq_of_isLh hend.2.2.2.1
          have Bcρ : BoundedReach (rel1 ρ) (relKappa ρ ((ω : O) ^ c + ρ)) := by
            rw [hend.2.1]; exact hend.2.2.2.1.boundedReach (DotAnswerCoreWall.rel1_laws p.pos)
          have hDvd_cρ : ρ ∣ relLh ρ (relKappa ρ ((ω : O) ^ c + ρ)) := by
            rw [hLhcρ]; exact hend.2.2.1
          have Hb' : HasRelKappa ρ b' := has_before_indexCut p (hb'_lt_β.trans hβcut)
          have Bb' : BoundedReach (rel1 ρ) (relKappa ρ b') :=
            boundedReach_of_lt_hasRelKappa (kappa_indexCut_eq_chainCut p).1 (hb'_lt_β.trans hβcut)
          have hlh_b' : relLh ρ (relKappa ρ b') < M * (ω : O) ^ (β - α) := by
            rcases le_or_gt b' α with hb'α | hαb'
            · have hle : relLh ρ (relKappa ρ b') ≤ M := by
                rcases hb'α.lt_or_eq with hlt | rfl
                · exact (relLh_lt_relKappa_of_lt p.pos Hα hlt).le.trans
                    (relKappa_le_relLh p.pos Bα)
                · exact le_rfl
              exact hle.trans_lt hM_lt_target
            · have hih_b' := ih b' hb'_lt_β hαb' (hb'_lt_β.trans hβE)
              have hsub_le : b' - α ≤ β - α := (sub_lt_sub_of_lt hαb'.le hb'_lt_β).le
              exact hih_b'.1.trans_le
                (mul_le_mul_right ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone hsub_le) M)
          calc relLh ρ (relKappa ρ β)
              = relLh ρ (relKappa ρ (((ω : O) ^ c + ρ) + b')) := by rw [hβ_eq']
            _ = (relLh ρ (relKappa ρ ((ω : O) ^ c)) + ρ) + relLh ρ (relKappa ρ b') := by
                rw [relLh_add_of_dvd_wall p.pos Hcρ Bcρ hDvd_cρ hb'_pos Hb' Bb', hLhcρ]
            _ < M * (ω : O) ^ (β - α) := hpr_target (hpr_target hpow_lh hρ_lt_target) hlh_b'
    -- Part B: `relKappa ρ (ω ^ β) = M * ω ^ (β - α)`
    have hB : relKappa ρ ((ω : O) ^ β) = M * (ω : O) ^ (β - α) := by
      have hlim_pow : IsSuccLimit ((ω : O) ^ β) := isSuccLimit_omega0_opow (hαpos.trans hαβ)
      have Hpow_below : ∀ ζ < (ω : O) ^ β, HasRelKappa ρ ζ :=
        fun ζ hζ => has_before_indexCut p (hζ.trans hpowcut)
      have Hpow : HasRelKappa ρ ((ω : O) ^ β) := has_before_indexCut p hpowcut
      refine le_antisymm ?_ ?_
      · -- Upper bound via `relKappa_limit_eq_iSup_lh`
        rw [relKappa_limit_eq_iSup_lh p.pos hlim_pow Hpow_below]
        refine Ordinal.iSup_le fun ζ => ?_
        obtain ⟨γ, hγβ, n, hζ⟩ := (Ordinal.lt_omega0_opow (hαpos.trans hαβ).ne').1 ζ.2
        have hγpow_lt : (ω : O) ^ γ < (ω : O) ^ β :=
          (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hγβ
        have hγn_lt : (ω : O) ^ γ * ((n + 1 : ℕ) : O) < (ω : O) ^ β :=
          Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 (n + 1)) hγβ
        have hζ_lt_n1 : ζ.1 < (ω : O) ^ γ * ((n + 1 : ℕ) : O) :=
          hζ.trans_le (mul_le_mul_right (by exact_mod_cast Nat.le_succ n) _)
        have hγpow_cut : (ω : O) ^ γ < indexCut ρ p := hγpow_lt.trans hpowcut
        have hγn_cut : (ω : O) ^ γ * ((n + 1 : ℕ) : O) < indexCut ρ p := hγn_lt.trans hpowcut
        have hstep : relLh ρ (relKappa ρ ζ.1) ≤
            relLh ρ (relKappa ρ ((ω : O) ^ γ * ((n + 1 : ℕ) : O))) :=
          (relLh_lt_relKappa_of_lt p.pos (has_before_indexCut p hγn_cut) hζ_lt_n1).le.trans
            (relKappa_le_relLh p.pos
              (boundedReach_of_lt_hasRelKappa (kappa_indexCut_eq_chainCut p).1 hγn_cut))
        rcases le_or_gt γ α with hγα | hαγ
        · have hγn_le : (ω : O) ^ γ * ((n + 1 : ℕ) : O) ≤ α * ((n + 1 : ℕ) : O) := by
            apply mul_le_mul_left
            rw [← hαep]
            exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone hγα
          have hαn_cut : α * ((n + 1 : ℕ) : O) < indexCut ρ p := by
            have h1 : α * ((n + 1 : ℕ) : O) < (ω : O) ^ β := by
              rw [← hαep]; exact Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 (n + 1)) hαβ
            exact h1.trans hpowcut
          have hle_αn : relLh ρ (relKappa ρ ζ.1) ≤ relLh ρ (relKappa ρ (α * ((n + 1 : ℕ) : O))) := by
            have hζ_lt_αn : ζ.1 < α * ((n + 1 : ℕ) : O) := hζ_lt_n1.trans_le hγn_le
            exact (relLh_lt_relKappa_of_lt p.pos (has_before_indexCut p hαn_cut) hζ_lt_αn).le.trans
              (relKappa_le_relLh p.pos
                (boundedReach_of_lt_hasRelKappa (kappa_indexCut_eq_chainCut p).1 hαn_cut))
          have hbd := (relLh_opow_mul_nat_bounds p hρα hαep le_rfl (hαep.symm ▸ hαcut)
            (n + 1) (Nat.succ_pos n)).2
          rw [hαep] at hbd
          have hMρ_le : M + ρ ≤ M * (2 : O) := by
            rw [show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]
            exact (add_le_add_iff_left M).2 hρ_lt_M.le
          calc relLh ρ (relKappa ρ ζ.1)
              ≤ relLh ρ (relKappa ρ (α * ((n + 1 : ℕ) : O))) + ρ := hle_αn.trans le_self_add
            _ ≤ (M + ρ) * ((n + 1 : ℕ) : O) := hbd
            _ ≤ (M * (2 : O)) * ((n + 1 : ℕ) : O) := mul_le_mul_left hMρ_le _
            _ = M * ((2 * (n + 1) : ℕ) : O) := by
                rw [Ordinal.natCast_mul, Nat.cast_ofNat, mul_assoc]
            _ ≤ M * ω := mul_le_mul_right (Ordinal.natCast_lt_omega0 (2 * (n + 1))).le M
            _ = M * (ω : O) ^ (1 : O) := by rw [Ordinal.opow_one]
            _ ≤ M * (ω : O) ^ (β - α) :=
                mul_le_mul_right ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
                  (Order.one_le_iff_pos.2 hdpos)) M
        · have hih_γ := ih γ hγβ hαγ (hγβ.trans hβE)
          have hrec_γ := (recData_of_lt_indexCut p hγpow_cut).2.2.2.2 γ
            (rho_mul_opow_eq_self p hρα hαep hαγ.le).symm
          have hsec_γ : relLh ρ (relKappa ρ ((ω : O) ^ γ)) =
              M * (ω : O) ^ (γ - α) + relLh ρ (relKappa ρ γ) := by rw [hrec_γ, hih_γ.2]
          have hρ_le_pow : ρ ≤ M * (ω : O) ^ (γ - α) := by
            have h1 : (1 : O) ≤ (ω : O) ^ (γ - α) :=
              Order.one_le_iff_pos.2 (Ordinal.opow_pos _ Ordinal.omega0_pos)
            exact hρ_lt_M.le.trans (by simpa using mul_le_mul_right h1 M)
          have hlt3 : relLh ρ (relKappa ρ ((ω : O) ^ γ)) + ρ ≤
              M * ((ω : O) ^ (γ - α) * (3 : O)) := by
            calc relLh ρ (relKappa ρ ((ω : O) ^ γ)) + ρ
                = (M * (ω : O) ^ (γ - α) + relLh ρ (relKappa ρ γ)) + ρ := by rw [hsec_γ]
              _ ≤ (M * (ω : O) ^ (γ - α) + M * (ω : O) ^ (γ - α)) + M * (ω : O) ^ (γ - α) :=
                  add_le_add ((add_le_add_iff_left _).2 hih_γ.1.le) hρ_le_pow
              _ = M * ((ω : O) ^ (γ - α) * (3 : O)) := by
                  rw [show (3 : O) = 1 + 1 + 1 by norm_num, mul_add, mul_add, mul_one,
                    mul_add, mul_add]
                  simp only [mul_one]
          have hbd := (relLh_opow_mul_nat_bounds p hρα hαep hαγ.le hγpow_cut
            (n + 1) (Nat.succ_pos n)).2
          have hsub_lt : γ - α < β - α := sub_lt_sub_of_lt hαγ.le hγβ
          have hsucc_le : (γ - α) + 1 ≤ β - α := Order.add_one_le_of_lt hsub_lt
          calc relLh ρ (relKappa ρ ζ.1)
              ≤ relLh ρ (relKappa ρ ((ω : O) ^ γ * ((n + 1 : ℕ) : O))) + ρ :=
                hstep.trans le_self_add
            _ ≤ (relLh ρ (relKappa ρ ((ω : O) ^ γ)) + ρ) * ((n + 1 : ℕ) : O) := hbd
            _ ≤ (M * ((ω : O) ^ (γ - α) * (3 : O))) * ((n + 1 : ℕ) : O) :=
                mul_le_mul_left hlt3 _
            _ = M * ((ω : O) ^ (γ - α) * ((3 * (n + 1) : ℕ) : O)) := by
                rw [Ordinal.natCast_mul, Nat.cast_ofNat, mul_assoc, mul_assoc]
            _ ≤ M * ((ω : O) ^ (γ - α) * ω) :=
                mul_le_mul_right (mul_le_mul_right (Ordinal.natCast_lt_omega0 (3 * (n + 1))).le _) M
            _ = M * (ω : O) ^ ((γ - α) + 1) := by rw [Ordinal.opow_add, Ordinal.opow_one]
            _ ≤ M * (ω : O) ^ (β - α) :=
                mul_le_mul_right ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone hsucc_le) M
      · -- Lower bound: split on limit vs successor `β`
        by_cases hlimβ : IsSuccLimit β
        · have hlim_sub : IsSuccLimit (β - α) := sub_isSuccLimit_of_isSuccLimit hαβ hlimβ
          have hnorm := (Ordinal.isNormal_mul_right hMpos).comp
            (Ordinal.isNormal_opow Ordinal.one_lt_omega0)
          refine le_of_forall_lt fun z hz => ?_
          obtain ⟨d, hd, hzd⟩ := (hnorm.lt_iff_exists_lt hlim_sub).1 hz
          rcases eq_zero_or_pos d with rfl | hd0
          · simp only [Function.comp_apply, Ordinal.opow_zero, mul_one] at hzd
            have hα_lt_pow : α < (ω : O) ^ β := by
              rw [← hαep]; exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hαβ
            exact hzd.trans (relLh_lt_relKappa_of_lt p.pos Hpow hα_lt_pow)
          · have hαd_lt_β : α + d < β := by
              calc α + d < α + (β - α) := (add_lt_add_iff_left α).2 hd
                _ = β := Ordinal.add_sub_cancel_of_le hαβ.le
            have hα_lt_αd : α < α + d := by simpa using (add_lt_add_iff_left α).2 hd0
            have hih_d := ih (α + d) hαd_lt_β hα_lt_αd (hαd_lt_β.trans hβE)
            rw [Ordinal.add_sub_cancel] at hih_d
            have hpow_lt : (ω : O) ^ (α + d) < (ω : O) ^ β :=
              (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hαd_lt_β
            have hκ_lt : M * (ω : O) ^ d < relKappa ρ ((ω : O) ^ β) := by
              rw [← hih_d.2]; exact relKappa_strictMono Hpow hpow_lt
            exact hzd.trans hκ_lt
        · have hβne0 : β ≠ 0 := (hαpos.trans hαβ).ne'
          obtain ⟨γ, hγcov⟩ : ∃ γ, γ ⋖ β := by
            rw [Ordinal.isSuccLimit_iff, Order.IsSuccPrelimit] at hlimβ
            push Not at hlimβ
            exact hlimβ hβne0
          have hβeq : γ + 1 = β := by simpa [Order.succ_eq_add_one] using hγcov.succ_eq
          subst hβeq
          have hαγ : α ≤ γ := Order.le_of_lt_add_one hαβ
          have hsub_succ : (γ + 1) - α = (γ - α) + 1 := by
            apply (add_right_inj α).1
            rw [Ordinal.add_sub_cancel_of_le hαβ.le, ← add_assoc,
              Ordinal.add_sub_cancel_of_le hαγ]
          rw [hsub_succ, Ordinal.opow_add, Ordinal.opow_one, ← mul_assoc,
            Ordinal.opow_add, Ordinal.opow_one]
          have hpowγ_cut : (ω : O) ^ γ < indexCut ρ p :=
            ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (lt_add_one γ)).trans hpowcut
          have hpowω_cut : (ω : O) ^ γ * ω < indexCut ρ p := by
            simpa [Ordinal.opow_add, Ordinal.opow_one] using hpowcut
          have hmul_le := relLh_opow_mul_omega_le_relKappa p hρα hαep hαγ hpowω_cut
          refine le_trans ?_ hmul_le
          rcases hαγ.lt_or_eq with hα_lt_γ | rfl
          · have hih_γ := ih γ (lt_add_one γ) hα_lt_γ ((lt_add_one γ).trans hβE)
            have hle : M * (ω : O) ^ (γ - α) ≤ relLh ρ (relKappa ρ ((ω : O) ^ γ)) := by
              rw [← hih_γ.2]
              exact relKappa_le_relLh p.pos
                (boundedReach_of_lt_hasRelKappa (kappa_indexCut_eq_chainCut p).1 hpowγ_cut)
            exact mul_le_mul_left hle ω
          · rw [Ordinal.sub_self, Ordinal.opow_zero, mul_one, hαep]
    exact ⟨hA, hB⟩

/-- **Exact non-epsilon `ω`-power `relKappa` band law (all `AddIndec ρ`):**
for every epsilon `α` with `ρ < α < indexCut ρ p` and every `β ∈ (α, nextEps α)`,
`relKappa ρ (ω ^ β) = relLh ρ (relKappa ρ α) * ω ^ (β - α)`. -/
theorem relKappa_opow_eq_relLh_mul_opow_sub {ρ α β : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαcut : α < indexCut ρ p) (hαep : (ω : O) ^ α = α)
    (hαβ : α < β) (hβE : β < nextEps α) :
    relKappa ρ ((ω : O) ^ β) = relLh ρ (relKappa ρ α) * (ω : O) ^ (β - α) :=
  (rel_band_power_law_joint p hρα hαcut hαep β hαβ hβE).2

/-- **Exact non-epsilon `ω`-power `relLh` band law (all `AddIndec ρ`):** -/
theorem relLh_opow_eq_relLh_mul_opow_sub_add {ρ α β : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαcut : α < indexCut ρ p) (hαep : (ω : O) ^ α = α)
    (hαβ : α < β) (hβE : β < nextEps α) :
    relLh ρ (relKappa ρ ((ω : O) ^ β)) =
      relLh ρ (relKappa ρ α) * (ω : O) ^ (β - α) + relLh ρ (relKappa ρ β) := by
  have hpow_cut : (ω : O) ^ β < indexCut ρ p :=
    (opow_lt_nextEps hβE).trans (nextEps_lt_indexCut p hαcut)
  have hrec := (recData_of_lt_indexCut p hpow_cut).2.2.2.2 β
    (rho_mul_opow_eq_self p hρα hαep hαβ.le).symm
  rw [hrec, relKappa_opow_eq_relLh_mul_opow_sub p hρα hαcut hαep hαβ hβE]

/-- **Unconditional all-base multiplicative `nextEps` law:**
for every `AddIndec ρ` and every epsilon `α` with `ρ < α < indexCut ρ p`,
`relKappa ρ (nextEps α) = relLh ρ (relKappa ρ α) * nextEps α
  = (nextEps α) ^ (Ordinal.log (nextEps α) (relLh ρ (relKappa ρ α)) + 1)`. -/
theorem relKappa_nextEps_eq_relLh_mul_nextEps {ρ α : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαcut : α < indexCut ρ p) (hαep : (ω : O) ^ α = α) :
    relKappa ρ (nextEps α) = relLh ρ (relKappa ρ α) * nextEps α ∧
      relKappa ρ (nextEps α) =
        (nextEps α) ^ (Ordinal.log (nextEps α) (relLh ρ (relKappa ρ α)) + 1) := by
  set E := nextEps α
  set M := relLh ρ (relKappa ρ α)
  have hEep : (ω : O) ^ E = E := nextEps_isEps α
  have hElim : IsSuccLimit E := eps_isSuccLimit hEep
  have hEcut : E < indexCut ρ p := nextEps_lt_indexCut p hαcut
  have hαE : α < E := lt_nextEps α
  have hMpos : 0 < M :=
    (eps_pos hαep).trans_le
      ((le_relKappa (has_before_indexCut p hαcut)).trans
        (relKappa_le_relLh p.pos
          (boundedReach_of_lt_hasRelKappa (kappa_indexCut_eq_chainCut p).1 hαcut)))
  have hbelow : ∀ η < E, HasRelKappa ρ η := fun η hη => has_before_indexCut p (hη.trans hEcut)
  have hmul_eq : relKappa ρ E = M * E := by
    rw [relKappa_limit hElim hbelow]
    refine le_antisymm ?_ ?_
    · refine Ordinal.iSup_le fun η => ?_
      have hβ : max α η.1 + 1 < E := hElim.add_one_lt (max_lt hαE η.2)
      have hαβ : α < max α η.1 + 1 := (le_max_left α η.1).trans_lt (lt_add_one _)
      have hη_le_pow : η.1 ≤ (ω : O) ^ (max α η.1 + 1) :=
        (le_max_right α η.1).trans
          ((le_self_add).trans (Ordinal.right_le_opow _ Ordinal.one_lt_omega0))
      have hpow_lt_E : (ω : O) ^ (max α η.1 + 1) < E := opow_lt_nextEps hβ
      calc relKappa ρ η.1
          ≤ relKappa ρ ((ω : O) ^ (max α η.1 + 1)) :=
            relKappa_mono (hbelow _ hpow_lt_E) hη_le_pow
        _ = M * (ω : O) ^ ((max α η.1 + 1) - α) :=
            relKappa_opow_eq_relLh_mul_opow_sub p hρα hαcut hαep hαβ hβ
        _ ≤ M * E := by
            apply mul_le_mul_right _ M
            have hsub_lt : (max α η.1 + 1) - α < E :=
              (Ordinal.sub_le_self _ α).trans_lt hβ
            exact ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hsub_lt).le.trans_eq hEep
    · refine le_of_forall_lt fun z hz => ?_
      obtain ⟨d, hdE, hzd⟩ := ((Ordinal.isNormal_mul_right hMpos).lt_iff_exists_lt hElim).1 hz
      have hd1 : d + 1 < E := hElim.add_one_lt hdE
      have hβ_lt : α + (d + 1) < E := eps_isPrincipal_add hEep hαE hd1
      have hαβ : α < α + (d + 1) := lt_add_of_pos_right α (by positivity)
      have hpow_lt : (ω : O) ^ (α + (d + 1)) < E := opow_lt_nextEps hβ_lt
      have hκ_eq := relKappa_opow_eq_relLh_mul_opow_sub p hρα hαcut hαep hαβ hβ_lt
      rw [Ordinal.add_sub_cancel] at hκ_eq
      have hd_le_pow : d ≤ (ω : O) ^ (d + 1) :=
        (le_self_add).trans (Ordinal.right_le_opow (d + 1) Ordinal.one_lt_omega0)
      calc z < M * d := hzd
        _ ≤ M * (ω : O) ^ (d + 1) := mul_le_mul_right hd_le_pow M
        _ = relKappa ρ ((ω : O) ^ (α + (d + 1))) := hκ_eq.symm
        _ ≤ ⨆ η : Set.Iio E, relKappa ρ η.1 :=
            Ordinal.le_iSup (fun η : Set.Iio E => relKappa ρ η.1) ⟨_, hpow_lt⟩
  exact ⟨hmul_eq, hmul_eq.trans (mul_eps_eq_opow_succ_log hEep hMpos)⟩

/-- **Unconditional all-base successor-epsilon rigidity:**
for every `AddIndec ρ` and every epsilon `α` with `ρ < α < indexCut ρ p`,
`relKappa ρ (nextEps α)` is an epsilon ordinal iff `relKappa ρ (nextEps α) = nextEps α`
iff `relLh ρ (relKappa ρ α) < nextEps α` iff `Ordinal.log (nextEps α) (relLh ρ (relKappa ρ α)) = 0`.
In particular, no successor epsilon `< indexCut ρ p` maps to a strictly larger epsilon ordinal. -/
theorem relKappa_nextEps_isEps_iff {ρ α : O} (p : AddIndec ρ)
    (hρα : ρ < α) (hαcut : α < indexCut ρ p) (hαep : (ω : O) ^ α = α) :
    let E := nextEps α
    ((ω : O) ^ (relKappa ρ E) = relKappa ρ E ↔ relKappa ρ E = E) ∧
    (relKappa ρ E = E ↔ relLh ρ (relKappa ρ α) < E) ∧
    (relLh ρ (relKappa ρ α) < E ↔ Ordinal.log E (relLh ρ (relKappa ρ α)) = 0) := by
  let E := nextEps α
  let M := relLh ρ (relKappa ρ α)
  let q := Ordinal.log E M
  have hEep : (ω : O) ^ E = E := nextEps_isEps α
  have hE1 : (1 : O) < E := eps_one_lt hEep
  have hEcut : E < indexCut ρ p := nextEps_lt_indexCut p hαcut
  have HE : HasRelKappa ρ E := has_before_indexCut p hEcut
  have hMpos : 0 < M :=
    (eps_pos hαep).trans_le
      ((le_relKappa (has_before_indexCut p hαcut)).trans
        (relKappa_le_relLh p.pos
          (boundedReach_of_lt_hasRelKappa (kappa_indexCut_eq_chainCut p).1 hαcut)))
  obtain ⟨hmul, hopow⟩ := relKappa_nextEps_eq_relLh_mul_nextEps p hρα hαcut hαep
  have hlog_iff : M < E ↔ q = 0 := by
    constructor
    · intro hME
      exact Ordinal.log_eq_zero hME
    · intro hq0
      have hlt := Ordinal.lt_opow_succ_log_self hE1 M
      simpa [q, hq0] using hlt
  have hfix_iff : relKappa ρ E = E ↔ M < E := by
    rw [hlog_iff]
    constructor
    · intro hfix
      by_contra hqne
      have hqpos : 0 < q := pos_iff_ne_zero.2 hqne
      have h1lt : (1 : O) < q + 1 := (Order.one_le_iff_pos.2 hqpos).trans_lt (lt_add_one q)
      have hElt : E < E ^ (q + 1) := by
        calc E = E ^ (1 : O) := (Ordinal.opow_one E).symm
          _ < E ^ (q + 1) := (Ordinal.isNormal_opow hE1).strictMono h1lt
      exact hElt.ne (hfix.symm.trans hopow)
    · intro hq0
      rw [hopow]
      change E ^ (q + 1) = E
      rw [hq0, zero_add, Ordinal.opow_one]
  refine ⟨⟨?_, fun heq => by rw [heq]; exact hEep⟩, hfix_iff, hlog_iff⟩
  intro hKep
  by_contra hne
  have hElt : E < relKappa ρ E := (le_relKappa HE).lt_of_ne (Ne.symm hne)
  have hq_le_M : E ^ q ≤ M := Ordinal.opow_log_le_self E hMpos.ne'
  have hM_lt_K : M < relKappa ρ E := relLh_lt_relKappa_of_lt p.pos HE (lt_nextEps α)
  have hq_lt_K : E ^ q < relKappa ρ E := hq_le_M.trans_lt hM_lt_K
  have hmul_eq : E ^ q * E = relKappa ρ E := by
    rw [hopow, Ordinal.opow_add, Ordinal.opow_one]
  exact (eps_isPrincipal_mul hKep hq_lt_K hElt).ne hmul_eq

end RelBandPowerLaw

/-! ### 3. Unconditional All-Base Relative Epsilon-Preimage Rigidity and Preimage Dichotomy -/

section RelEpsPreimageRigidity

/-- **Unconditional all-base relative epsilon-preimage rigidity:**
for every `AddIndec ρ` and every `ξ < indexCut ρ p`, if `relKappa ρ ξ` is an epsilon ordinal
(`ω ^ (relKappa ρ ξ) = relKappa ρ ξ`), then `ξ` itself MUST be an epsilon ordinal (`ω ^ ξ = ξ`). -/
theorem relEps_preimage_isEps {ρ ξ : O} (p : AddIndec ρ)
    (hξcut : ξ < indexCut ρ p)
    (hE : (ω : O) ^ (relKappa ρ ξ) = relKappa ρ ξ) :
    (ω : O) ^ ξ = ξ := by
  set E := relKappa ρ ξ
  have hEadd : IsPrincipal (· + ·) E := eps_isPrincipal_add hE
  have hEmul : IsPrincipal (· * ·) E := eps_isPrincipal_mul hE
  have hξ0 : 0 < ξ := by
    by_contra h0
    have hξz : ξ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    have hEz : E = 0 := by dsimp only [E]; rw [hξz, relKappa_zero]
    exact (eps_pos hE).ne' hEz
  have hξpr : IsPrincipal (· + ·) ξ := relAddPrincipal_preimage p hξcut hEadd
  obtain ⟨β, hξpow0⟩ := (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hξpr).resolve_left hξ0.ne'
  have hξpow : ξ = (ω : O) ^ β := hξpow0.symm
  have hβ_le_ξ : β ≤ ξ := by
    rw [hξpow]; exact Ordinal.right_le_opow β Ordinal.one_lt_omega0
  rcases hβ_le_ξ.eq_or_lt with hβeq | hβlt
  · rw [← hβeq] at hξpow ⊢; exact hξpow.symm
  · -- Contradiction: `ξ = ω ^ β` with `β < ξ`
    exfalso
    set d₀ := nextEps ρ
    have hd₀_fix : HasRelKappa ρ d₀ ∧ relKappa ρ d₀ = d₀ :=
      relKappa_nextEps p (nextEps_spec ρ)
    rcases lt_trichotomy ξ d₀ with hξd₀ | hξd₀ | hd₀ξ
    · -- `ξ < nextEps ρ`: then `E = relKappa ρ ξ < d₀`, so `E ≤ ρ`, so `ξ ≤ ρ`, so `ξ = E`!
      have hElt : E < d₀ := by
        dsimp only [E]
        rw [← hd₀_fix.2]
        exact relKappa_strictMono hd₀_fix.1 hξd₀
      have hE_le_ρ : E ≤ ρ := by
        by_contra hgt
        exact (nextEps_le_of_lt_eps (lt_of_not_ge hgt) hE).not_gt hElt
      have hξ_le_ρ : ξ ≤ ρ := (le_relKappa (has_before_indexCut p hξcut)).trans hE_le_ρ
      have hξeqE : ξ = E := by
        dsimp only [E]
        rcases hξ_le_ρ.lt_or_eq with hlt | rfl
        · exact (relKappa_of_lt_rho p hlt).2.1.symm
        · exact (relKappa_rho p).2.1.symm
      rw [← hξeqE] at hE
      have hβeq : β = ξ :=
        (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.injective (hξpow.symm.trans hE.symm)
      exact hβlt.ne hβeq
    · -- `ξ = nextEps ρ`: already an epsilon ordinal
      have hξep : (ω : O) ^ ξ = ξ := hξd₀ ▸ nextEps_isEps ρ
      have hβeq : β = ξ :=
        (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.injective (hξpow.symm.trans hξep.symm)
      exact hβlt.ne hβeq
    · -- `nextEps ρ < ξ`: take the largest epsilon ordinal `α ≤ β`
      have hd₀_le_β : d₀ ≤ β := by
        by_contra hlt
        have hd₀_ep : (ω : O) ^ d₀ = d₀ := nextEps_isEps ρ
        have hξ_lt : ξ < d₀ := by
          rw [hξpow, ← hd₀_ep]
          exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (lt_of_not_ge hlt)
        exact hd₀ξ.not_gt hξ_lt
      let S : Set O := {e : O | e ≤ β ∧ (ω : O) ^ e = e}
      have hne : S.Nonempty := ⟨d₀, hd₀_le_β, nextEps_isEps ρ⟩
      have hbdd : BddAbove S := ⟨β, fun _ h => h.1⟩
      let α : O := sSup S
      have hα_le_β : α ≤ β := csSup_le hne fun _ h => h.1
      have hd₀_le_α : d₀ ≤ α := le_csSup hbdd ⟨hd₀_le_β, nextEps_isEps ρ⟩
      have hρα : ρ < α := (lt_nextEps ρ).trans_le hd₀_le_α
      have hαep : (ω : O) ^ α = α := isEps_sSup hne hbdd fun _ h => h.2
      have hα_lt_β : α < β := hα_le_β.lt_of_ne fun heq => by
        have hξ_eq : ξ = β := by rw [hξpow, ← heq, hαep]
        exact hβlt.ne hξ_eq.symm
      have hβ_lt_next : β < nextEps α := by
        by_contra hge
        have hmem : nextEps α ∈ S := ⟨le_of_not_gt hge, nextEps_isEps α⟩
        exact (lt_nextEps α).not_ge (le_csSup hbdd hmem)
      have hα_lt_ξ : α < ξ := hα_lt_β.trans hβlt
      have hαcut : α < indexCut ρ p := hα_lt_ξ.trans hξcut
      have hκ_eq : E = relLh ρ (relKappa ρ α) * (ω : O) ^ (β - α) := by
        dsimp only [E]
        rw [hξpow]
        exact relKappa_opow_eq_relLh_mul_opow_sub p hρα hαcut hαep hα_lt_β hβ_lt_next
      have hlh_lt_E : relLh ρ (relKappa ρ α) < E :=
        relLh_lt_relKappa_of_lt p.pos (has_before_indexCut p hξcut) hα_lt_ξ
      have hsub_lt_E : β - α < E :=
        ((Ordinal.sub_le_self β α).trans_lt hβlt).trans_le
          (le_relKappa (has_before_indexCut p hξcut))
      have hpow_lt_E : (ω : O) ^ (β - α) < E := by
        rw [← hE]; exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hsub_lt_E
      exact (hEmul hlh_lt_E hpow_lt_E).ne hκ_eq.symm

/-- Contrapositive: `relKappa ρ` never maps a non-epsilon ordinal `< indexCut ρ p`
to an epsilon ordinal. -/
theorem relKappa_not_isEps_of_not_isEps {ρ ξ : O} (p : AddIndec ρ)
    (hξcut : ξ < indexCut ρ p) (hne : (ω : O) ^ ξ ≠ ξ) :
    (ω : O) ^ (relKappa ρ ξ) ≠ relKappa ρ ξ :=
  fun hE => hne (relEps_preimage_isEps p hξcut hE)

/-- Helper: every epsilon ordinal `ξ > nextEps ρ` is either `nextEps α` for some epsilon `α`
with `ρ < α < ξ`, or a limit of epsilon ordinals (`IsEpsLimit ξ`). -/
private theorem eps_succ_or_isEpsLimit_of_gt_nextEps {ρ ξ : O}
    (hξep : (ω : O) ^ ξ = ξ) (hgt : nextEps ρ < ξ) :
    (∃ α : O, ρ < α ∧ α < ξ ∧ (ω : O) ^ α = α ∧ ξ = nextEps α) ∨ IsEpsLimit ξ := by
  by_cases hlim : ∀ α < ξ, nextEps α < ξ
  · exact Or.inr ⟨hξep, hlim⟩
  · left
    push Not at hlim
    obtain ⟨η, hηξ, hηge⟩ := hlim
    let S : Set O := {e : O | e < ξ ∧ (ω : O) ^ e = e}
    have hne : S.Nonempty := ⟨nextEps ρ, hgt, nextEps_isEps ρ⟩
    have hbdd : BddAbove S := ⟨ξ, fun _ h => h.1.le⟩
    let α : O := sSup S
    have hα_le_η : α ≤ η := csSup_le hne fun e he => not_lt.1 fun hηe =>
      (nextEps_le_of_lt_eps hηe he.2).not_gt (he.1.trans_le hηge)
    have hαξ : α < ξ := hα_le_η.trans_lt hηξ
    have hd₀_le_α : nextEps ρ ≤ α := le_csSup hbdd ⟨hgt, nextEps_isEps ρ⟩
    have hρα : ρ < α := (lt_nextEps ρ).trans_le hd₀_le_α
    have hαep : (ω : O) ^ α = α := isEps_sSup hne hbdd fun _ h => h.2
    have hnext_le : nextEps α ≤ ξ := nextEps_le_of_lt_eps hαξ hξep
    have hnext_eq : nextEps α = ξ := hnext_le.eq_or_lt.resolve_right fun hlt =>
      (lt_nextEps α).not_ge (le_csSup hbdd ⟨hlt, nextEps_isEps α⟩)
    exact ⟨α, hρα, hαξ, hαep, hnext_eq.symm⟩

/-- **Unconditional all-base relative epsilon-preimage dichotomy:**
for every `AddIndec ρ`, every `ξ < indexCut ρ p`, and every epsilon ordinal `E` with
`relKappa ρ ξ = E`, either:
1. `ξ = E` (so `E < indexCut ρ p` and `relKappa ρ E = E`), or
2. `ξ < E`, `IsEpsLimit ξ`, and `nextEps ρ < ξ`. -/
theorem relEps_preimage_dichotomy {ρ ξ E : O} (p : AddIndec ρ)
    (hξcut : ξ < indexCut ρ p) (hEep : (ω : O) ^ E = E) (hκ : relKappa ρ ξ = E) :
    (ξ = E ∧ E < indexCut ρ p ∧ relKappa ρ E = E) ∨
      (ξ < E ∧ IsEpsLimit ξ ∧ nextEps ρ < ξ) := by
  have hξep : (ω : O) ^ ξ = ξ := relEps_preimage_isEps p hξcut (hκ.symm ▸ hEep)
  have hξ_le_E : ξ ≤ E := (le_relKappa (has_before_indexCut p hξcut)).trans_eq hκ
  rcases hξ_le_E.eq_or_lt with rfl | hξE
  · exact Or.inl ⟨rfl, hξcut, hκ⟩
  · right
    have hd₀_lt_ξ : nextEps ρ < ξ := by
      rcases lt_trichotomy ξ (nextEps ρ) with hlt | rfl | hgt
      · exfalso
        have hξ_le_ρ : ξ ≤ ρ := by
          by_contra hnot
          exact (nextEps_le_of_lt_eps (lt_of_not_ge hnot) hξep).not_gt hlt
        have hfix : relKappa ρ ξ = ξ := by
          rcases hξ_le_ρ.lt_or_eq with h1 | rfl
          · exact (relKappa_of_lt_rho p h1).2.1
          · exact (relKappa_rho p).2.1
        exact hξE.ne (hfix.symm.trans hκ)
      · exfalso
        have hfix : relKappa ρ (nextEps ρ) = nextEps ρ :=
          (relKappa_nextEps p (nextEps_spec ρ)).2
        exact hξE.ne (hfix.symm.trans hκ)
      · exact hgt
    rcases eps_succ_or_isEpsLimit_of_gt_nextEps hξep hd₀_lt_ξ with
        ⟨α, hρα, hαξ, hαep, hξnext⟩ | hEpsLim
    · exfalso
      have hαcut : α < indexCut ρ p := hαξ.trans hξcut
      have hrig := (relKappa_nextEps_isEps_iff p hρα hαcut hαep).1
      have hfix : relKappa ρ ξ = ξ := by
        rw [hξnext]; exact hrig.1 (by rw [← hξnext, hκ]; exact hEep)
      exact hξE.ne (hfix.symm.trans hκ)
    · exact ⟨hξE, hEpsLim, hd₀_lt_ξ⟩

end RelEpsPreimageRigidity

/-! ### 4. Exact 3-Way `RelStops` Epsilon Classification Below `chainCut` and Closing Caveat 2 -/

section RelStopsClassification

/-- **Exact `RelStops ρ` classification on `[0, chainCut ρ]`:**
for every `AddIndec ρ` and every `L ≤ chainCut ρ`,
`RelStops ρ L ↔ L = 0 ∨ L = chainCut ρ ∨ ∃! ξ, ξ < indexCut ρ p ∧ IsSuccLimit ξ ∧ relKappa ρ ξ = L`. -/
theorem relStops_le_chainCut_iff {ρ L : O} (p : AddIndec ρ) (hL : L ≤ chainCut ρ) :
    RelStops ρ L ↔
      L = 0 ∨ L = chainCut ρ ∨
        ∃! ξ : O, ξ < indexCut ρ p ∧ IsSuccLimit ξ ∧ relKappa ρ ξ = L := by
  have hcut := kappa_indexCut_eq_chainCut p
  rcases eq_zero_or_pos L with rfl | hLpos
  · exact iff_of_true (relStops_zero ρ) (Or.inl rfl)
  · rcases hL.eq_or_lt with rfl | hLlt
    · have hS : RelStops ρ (chainCut ρ) := by
        rw [← hcut.2]
        exact (relStops_relKappa_of_isSuccLimit (indexCut_isSuccLimit p)
          (fun η hη => has_before_indexCut p hη)).2.2.2
      exact iff_of_true hS (Or.inr (Or.inl rfl))
    · have hiff := relStops_pos_lt_relKappa_iff_omega_mul p.pos hcut.1 hLpos (hcut.2.symm ▸ hLlt)
      rw [hiff]
      constructor
      · rintro ⟨η, ⟨hηpos, hηcut, hKη⟩, huniq⟩
        refine Or.inr (Or.inr ⟨ω * η,
          ⟨hηcut, Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hηpos, hKη⟩, ?_⟩)
        rintro ξ' ⟨hξ'cut, _, hKξ'⟩
        rcases lt_trichotomy ξ' (ω * η) with h1 | rfl | h2
        · exact ((relKappa_strictMono (has_before_indexCut p hηcut) h1).ne
            (hKξ'.trans hKη.symm)).elim
        · rfl
        · exact ((relKappa_strictMono (has_before_indexCut p hξ'cut) h2).ne
            (hKη.trans hKξ'.symm)).elim
      · rintro (h0 | heq | ⟨ξ, ⟨hξcut, hlimξ, hKξ⟩, _⟩)
        · exact (hLpos.ne' h0).elim
        · exact (hLlt.ne heq).elim
        · have hdiv := Ordinal.div_add_mod ξ ω
          have hrem_lt : ξ % ω < ω := Ordinal.mod_lt ξ Ordinal.omega0_pos.ne'
          obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hrem_lt
          cases k with
          | succ m =>
            exfalso
            have heq' : ξ = Order.succ (ω * (ξ / ω) + (m : O)) := by
              rw [Order.succ_eq_add_one, add_assoc, ← Nat.cast_succ, ← hk, hdiv]
            exact (Order.not_isSuccLimit_succ _) (heq' ▸ hlimξ)
          | zero =>
            have hrem0 : ξ % ω = 0 := by simpa using hk
            rw [hrem0, add_zero] at hdiv
            have hηpos : 0 < ξ / ω := by
              rcases eq_zero_or_pos (ξ / ω) with hz | hp
              · rw [hz, mul_zero] at hdiv; exact (hlimξ.bot_lt.ne hdiv).elim
              · exact hp
            refine ⟨ξ / ω, ⟨hηpos, hdiv.symm ▸ hξcut, hdiv.symm ▸ hKξ⟩, ?_⟩
            rintro η' ⟨_, hη'cut, hKη'⟩
            have hmul_eq : ω * η' = ω * (ξ / ω) := by
              rcases lt_trichotomy (ω * η') (ω * (ξ / ω)) with h1 | heq' | h2
              · exact ((relKappa_strictMono (has_before_indexCut p (hdiv.symm ▸ hξcut)) h1).ne
                  (hKη'.trans (hdiv.symm ▸ hKξ).symm)).elim
              · exact heq'
              · exact ((relKappa_strictMono (has_before_indexCut p hη'cut) h2).ne
                  ((hdiv.symm ▸ hKξ).trans hKη'.symm)).elim
            exact (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono.injective hmul_eq

/-- **Exact 3-way `RelStops ρ` classification for every epsilon ordinal `E ≤ chainCut ρ`:**
for every `AddIndec ρ` and every epsilon ordinal `E ≤ chainCut ρ`, `RelStops ρ E` holds iff:
1. `E = chainCut ρ`, OR
2. `E < indexCut ρ p ∧ relKappa ρ E = E`, OR
3. `∃! ξ, ξ < min E (indexCut ρ p) ∧ IsEpsLimit ξ ∧ nextEps ρ < ξ ∧ relKappa ρ ξ = E`. -/
theorem relStops_eps_iff {ρ E : O} (p : AddIndec ρ)
    (hEep : (ω : O) ^ E = E) (hEcut : E ≤ chainCut ρ) :
    RelStops ρ E ↔
      E = chainCut ρ ∨
      (E < indexCut ρ p ∧ relKappa ρ E = E) ∨
      ∃! ξ : O, ξ < min E (indexCut ρ p) ∧ IsEpsLimit ξ ∧ nextEps ρ < ξ ∧ relKappa ρ ξ = E := by
  rw [relStops_le_chainCut_iff p hEcut]
  constructor
  · rintro (h0 | rfl | ⟨ξ, ⟨hξcut, _, hKξ⟩, huniq⟩)
    · exact ((eps_pos hEep).ne' h0).elim
    · exact Or.inl rfl
    · rcases relEps_preimage_dichotomy p hξcut hEep hKξ with
          ⟨rfl, hEidx, hfix⟩ | ⟨hξE, hEpsLim, hd₀ξ⟩
      · exact Or.inr (Or.inl ⟨hEidx, hfix⟩)
      · refine Or.inr (Or.inr ⟨ξ, ⟨lt_min hξE hξcut, hEpsLim, hd₀ξ, hKξ⟩, ?_⟩)
        rintro ξ' ⟨hξ'min, hEpsLim', _, hKξ'⟩
        exact huniq ξ' ⟨(lt_min_iff.1 hξ'min).2, eps_isSuccLimit hEpsLim'.1, hKξ'⟩
  · rintro (rfl | ⟨hEidx, hfix⟩ | ⟨ξ, ⟨hξmin, hEpsLim, _, hKξ⟩, _⟩)
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨E, ⟨hEidx, eps_isSuccLimit hEep, hfix⟩, ?_⟩)
      rintro ξ' ⟨hξ'cut, _, hKξ'⟩
      rcases lt_trichotomy ξ' E with h1 | rfl | h2
      · exact ((relKappa_strictMono (has_before_indexCut p hEidx) h1).ne
          (hKξ'.trans hfix.symm)).elim
      · rfl
      · exact ((relKappa_strictMono (has_before_indexCut p hξ'cut) h2).ne
          (hfix.trans hKξ'.symm)).elim
    · have hξcut : ξ < indexCut ρ p := (lt_min_iff.1 hξmin).2
      refine Or.inr (Or.inr ⟨ξ, ⟨hξcut, eps_isSuccLimit hEpsLim.1, hKξ⟩, ?_⟩)
      rintro ξ' ⟨hξ'cut, _, hKξ'⟩
      rcases lt_trichotomy ξ' ξ with h1 | rfl | h2
      · exact ((relKappa_strictMono (has_before_indexCut p hξcut) h1).ne
          (hKξ'.trans hKξ.symm)).elim
      · rfl
      · exact ((relKappa_strictMono (has_before_indexCut p hξ'cut) h2).ne
          (hKξ.trans hKξ'.symm)).elim

/-- Mutual exclusivity of the three branches of `relStops_eps_iff`. -/
theorem relStops_eps_mutually_exclusive {ρ E : O} (p : AddIndec ρ) :
    (E = chainCut ρ → ¬ (E < indexCut ρ p ∧ relKappa ρ E = E)) ∧
    (E = chainCut ρ →
      ¬ ∃ ξ : O, ξ < min E (indexCut ρ p) ∧ IsEpsLimit ξ ∧ nextEps ρ < ξ ∧ relKappa ρ ξ = E) ∧
    ((E < indexCut ρ p ∧ relKappa ρ E = E) →
      ¬ ∃ ξ : O, ξ < min E (indexCut ρ p) ∧ IsEpsLimit ξ ∧ nextEps ρ < ξ ∧ relKappa ρ ξ = E) := by
  have hcut := kappa_indexCut_eq_chainCut p
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl ⟨hEidx, hfix⟩
    exact (relKappa_strictMono hcut.1 hEidx).ne (hfix.trans hcut.2.symm)
  · rintro rfl ⟨ξ, hξmin, _, _, hKξ⟩
    exact (relKappa_strictMono hcut.1 (lt_min_iff.1 hξmin).2).ne (hKξ.trans hcut.2.symm)
  · rintro ⟨hEidx, hfix⟩ ⟨ξ, hξmin, _, _, hKξ⟩
    exact (relKappa_strictMono (has_before_indexCut p hEidx) (lt_min_iff.1 hξmin).1).ne
      (hKξ.trans hfix.symm)

/-- **Cofinal-`RelStops` characterization for every epsilon ordinal `E ≤ chainCut ρ`:**
for every `AddIndec ρ` and every epsilon ordinal `E ≤ chainCut ρ`,
`RelStops ρ E ↔ ∀ x < E, ∃ L, x < L ∧ L < E ∧ RelStops ρ L`.
(Contrast with arbitrary limit ordinals such as `relKappa ρ ω`, which satisfy `RelStops ρ`
with no strictly smaller positive `RelStops ρ` points.) -/
theorem relStops_eps_iff_cofinal_relStops {ρ E : O} (p : AddIndec ρ)
    (hEep : (ω : O) ^ E = E) (hEcut : E ≤ chainCut ρ) :
    RelStops ρ E ↔ ∀ x < E, ∃ L : O, x < L ∧ L < E ∧ RelStops ρ L := by
  have hcut := kappa_indexCut_eq_chainCut p
  have hcut_ep : (ω : O) ^ (indexCut ρ p) = indexCut ρ p := indexCut_epsilon p
  have hω_lt_of_ep : ∀ {α : O}, (ω : O) ^ α = α → (ω : O) < α := fun h => by
    have hlt := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (eps_one_lt h)
    rwa [Ordinal.opow_one, h] at hlt
  constructor
  · intro hS x hxE
    rw [relStops_eps_iff p hEep hEcut] at hS
    rcases hS with rfl | ⟨hEidx, hfix⟩ | ⟨ξ, ⟨hξmin, hEpsLim, _, hKξ⟩, _⟩
    · -- Case 1: `E = chainCut ρ = relKappa ρ (indexCut ρ p)`
      rw [← hcut.2, relKappa_limit (indexCut_isSuccLimit p)
        (fun η hη => has_before_indexCut p hη)] at hxE
      obtain ⟨⟨η, hηcut⟩, hxη⟩ := Ordinal.lt_iSup_iff.1 hxE
      have hηω_cut : η + ω < indexCut ρ p :=
        eps_isPrincipal_add hcut_ep hηcut (hω_lt_of_ep hcut_ep)
      have hlim : IsSuccLimit (η + ω) := Ordinal.isSuccLimit_add η Ordinal.isSuccLimit_omega0
      have hL_S : RelStops ρ (relKappa ρ (η + ω)) :=
        (relStops_relKappa_of_isSuccLimit hlim
          (fun γ hγ => has_before_indexCut p (hγ.trans hηω_cut))).2.2.2
      refine ⟨relKappa ρ (η + ω),
        hxη.trans (relKappa_strictMono (has_before_indexCut p hηω_cut)
          (lt_add_of_pos_right η Ordinal.omega0_pos)),
        (relKappa_strictMono hcut.1 hηω_cut).trans_eq hcut.2, hL_S⟩
    · -- Case 2: `E < indexCut ρ p ∧ relKappa ρ E = E`
      have hxω_E : x + ω < E := eps_isPrincipal_add hEep hxE (hω_lt_of_ep hEep)
      have hlim : IsSuccLimit (x + ω) := Ordinal.isSuccLimit_add x Ordinal.isSuccLimit_omega0
      have hL_S : RelStops ρ (relKappa ρ (x + ω)) :=
        (relStops_relKappa_of_isSuccLimit hlim
          (fun γ hγ => has_before_indexCut p (hγ.trans (hxω_E.trans hEidx)))).2.2.2
      refine ⟨relKappa ρ (x + ω),
        (lt_add_of_pos_right x Ordinal.omega0_pos).trans_le
          (le_relKappa (has_before_indexCut p (hxω_E.trans hEidx))),
        (relKappa_strictMono (has_before_indexCut p hEidx) hxω_E).trans_eq hfix, hL_S⟩
    · -- Case 3: `relKappa ρ ξ = E` with `IsEpsLimit ξ` and `ξ < indexCut ρ p`
      have hξcut : ξ < indexCut ρ p := (lt_min_iff.1 hξmin).2
      have hξep : (ω : O) ^ ξ = ξ := hEpsLim.1
      rw [← hKξ, relKappa_limit (eps_isSuccLimit hξep)
        (fun η hη => has_before_indexCut p (hη.trans hξcut))] at hxE
      obtain ⟨⟨η, hηξ⟩, hxη⟩ := Ordinal.lt_iSup_iff.1 hxE
      have hηω_ξ : η + ω < ξ := eps_isPrincipal_add hξep hηξ (hω_lt_of_ep hξep)
      have hlim : IsSuccLimit (η + ω) := Ordinal.isSuccLimit_add η Ordinal.isSuccLimit_omega0
      have hL_S : RelStops ρ (relKappa ρ (η + ω)) :=
        (relStops_relKappa_of_isSuccLimit hlim
          (fun γ hγ => has_before_indexCut p (hγ.trans (hηω_ξ.trans hξcut)))).2.2.2
      refine ⟨relKappa ρ (η + ω),
        hxη.trans (relKappa_strictMono (has_before_indexCut p (hηω_ξ.trans hξcut))
          (lt_add_of_pos_right η Ordinal.omega0_pos)),
        (relKappa_strictMono (has_before_indexCut p hξcut) hηω_ξ).trans_eq hKξ, hL_S⟩
  · intro hcof x hxE
    obtain ⟨L, hxL, hLE, hLS⟩ := hcof x hxE
    exact ⟨L, hxL, hLE, fun hr => min1_of_relStops hLS x hxL hr⟩

/-- **Sharpened `RelStops ρ` classification at `indexCut ρ p`:**
`RelStops ρ (indexCut ρ p)` iff either `indexCut ρ p = chainCut ρ` or there exists a unique
epsilon limit `ξ` with `nextEps ρ < ξ < indexCut ρ p` and `relKappa ρ ξ = indexCut ρ p`. -/
theorem relStops_indexCut_iff {ρ : O} (p : AddIndec ρ) :
    RelStops ρ (indexCut ρ p) ↔
      indexCut ρ p = chainCut ρ ∨
      ∃! ξ : O, ξ < indexCut ρ p ∧ IsEpsLimit ξ ∧ nextEps ρ < ξ ∧
        relKappa ρ ξ = indexCut ρ p := by
  rw [relStops_eps_iff p (indexCut_epsilon p) (indexCut_le_chainCut p)]
  simp only [lt_self_iff_false, false_and, false_or, min_self]

/-- **Exact 3-way `RelStops τ` classification at every positive Wilken tower level
`relTowerID τ (m + 1) ≤ chainCut τ`** (for any Wilken base `τ ∈ E₁`, `p : AddIndec τ`). -/
theorem relStops_relTowerID_succ_classification {τ : O} (hτ : IsE1 τ) (p : AddIndec τ)
    (m : ℕ) (hle : relTowerID τ (m + 1) ≤ chainCut τ) :
    RelStops τ (relTowerID τ (m + 1)) ↔
      relTowerID τ (m + 1) = chainCut τ ∨
      (relTowerID τ (m + 1) < indexCut τ p ∧
        relKappa τ (relTowerID τ (m + 1)) = relTowerID τ (m + 1)) ∨
      ∃! ξ : O, ξ < min (relTowerID τ (m + 1)) (indexCut τ p) ∧ IsEpsLimit ξ ∧
        nextEps τ < ξ ∧ relKappa τ ξ = relTowerID τ (m + 1) :=
  relStops_eps_iff p (isEps_relTowerID hτ (m + 1)) hle

/-- **Closing Caveat 2 of `HeightRelStopsChainCut`:**
for every Wilken base `τ ∈ E₁` (`p : AddIndec τ`) with `infOp τ ≤ chainCut τ`,
`RelStops τ (infOp τ)` holds iff strictly above every tower level `relTowerID τ m` and below
`infOp τ` there is a genuine **`RelStops τ`** ordinal (upgrading `Min1 (rel1 τ)` witnesses to
`RelStops τ` witnesses). -/
theorem relStops_infOp_iff_forall_m_exists_relStops_gt_relTowerID {τ : O} (hτ : IsE1 τ)
    (p : AddIndec τ) (hle : infOp τ ≤ chainCut τ) :
    RelStops τ (infOp τ) ↔
      ∀ m : ℕ, ∃ L : O, relTowerID τ m < L ∧ L < infOp τ ∧ RelStops τ L := by
  rw [relStops_eps_iff_cofinal_relStops p (isEps_infOp hτ) hle]
  constructor
  · intro hcof m
    exact hcof (relTowerID τ m) (relTowerID_lt_infOp hτ m)
  · intro hforall x hx
    rw [← iSup_relTowerID_eq_infOp τ] at hx
    obtain ⟨m, hxm⟩ := Ordinal.lt_iSup_iff.1 hx
    obtain ⟨L, hmL, hLinf, hLS⟩ := hforall m
    exact ⟨L, hxm.trans hmL, hLinf, hLS⟩

end RelStopsClassification

/-! ### 5. `R1Calculator` `< ε₀` Kernel Checks (`by decide`) and `#print axioms` -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nFour : NONote := ⟨.oadd .zero 4 .zero, by decide⟩
private def nOmegaSq : NONote := ⟨.oadd nTwo.val 1 .zero, by decide⟩
private def nOmegaSqEnd : NONote := ⟨.oadd nTwo.val 1 nTwo.val, by decide⟩
private def nOmegaSqPast : NONote := ⟨.oadd nTwo.val 1 nThree.val, by decide⟩
private def nOmegaCube : NONote := ⟨.oadd nThree.val 1 .zero, by decide⟩
private def nOmegaCubeEnd : NONote := ⟨.oadd nThree.val 1 nThree.val, by decide⟩
private def nOmegaCubePast : NONote := ⟨.oadd nThree.val 1 nFour.val, by decide⟩

theorem r1_check_omega_sq_endpoint :
    endpoint nOmegaSq.val = nOmegaSqEnd.val := by decide

theorem r1_check_omega_sq_interval :
    intervalCheck nOmegaSq nOmegaSqEnd = true := by decide

theorem r1_check_omega_sq_past :
    intervalCheck nOmegaSq nOmegaSqPast = false := by decide

theorem r1_check_omega_cube_endpoint :
    endpoint nOmegaCube.val = nOmegaCubeEnd.val := by decide

theorem r1_check_omega_cube_interval :
    intervalCheck nOmegaCube nOmegaCubeEnd = true := by decide

theorem r1_check_omega_cube_past :
    intervalCheck nOmegaCube nOmegaCubePast = false := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity

#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.boundedExceptions_of_lt_indexCut
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.recData_of_lt_indexCut
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.nextEps_lt_indexCut
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.relAddPrincipal_preimage
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.rel_band_power_law_joint
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.relKappa_opow_eq_relLh_mul_opow_sub
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.relLh_opow_eq_relLh_mul_opow_sub_add
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.relKappa_nextEps_eq_relLh_mul_nextEps
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.relKappa_nextEps_isEps_iff
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.relEps_preimage_isEps
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.relKappa_not_isEps_of_not_isEps
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.relEps_preimage_dichotomy
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.relStops_le_chainCut_iff
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.relStops_eps_iff
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.relStops_eps_mutually_exclusive
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.relStops_eps_iff_cofinal_relStops
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.relStops_indexCut_iff
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.relStops_relTowerID_succ_classification
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.relStops_infOp_iff_forall_m_exists_relStops_gt_relTowerID
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.r1_check_omega_sq_endpoint
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.r1_check_omega_sq_interval
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.r1_check_omega_sq_past
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.r1_check_omega_cube_endpoint
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.r1_check_omega_cube_interval
#print axioms LogicUnity.CrossRepo.HeightRelStopsEpsPreimageRigidity.r1_check_omega_cube_past
