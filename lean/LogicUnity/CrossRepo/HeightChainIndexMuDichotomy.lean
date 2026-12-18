import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import LogicUnity.CrossRepo.HeightStopsTerminalCaps
import LogicUnity.CrossRepo.HeightRichTowerBands
import LogicUnity.CrossRepo.HeightThetaSvo
import LogicUnity.CrossRepo.HeightTowerLocChains
import R1Calculator

/-!
# HEIGHT: All-Level `α⁺ ≤ μ_α` at `nativeChainIndex (d + 1)`, Upgraded `A = C` Crossing Barrier,
and Unconditional `Stops`-vs-`chainValue 3 < E` Dichotomy on Wilken's Tower

Advances `ROADMAP.md` Queue Target 1 (**HEIGHT**: `coreBound = Wilken2021.oneInf stdΩ`,
both `Stops` and `Rich` directions, plus the `A = C` crossing barrier), building unconditionally
on `NativeMuFirstLevelFinal`, `DotWilkenHeightTerminalChainRecursion`, `HeightStopsTerminalCaps`,
`HeightThetaSvo`, and `HeightTowerLocChains`:

1. **All-level `α⁺ ≤ μ_α` along the canonical finite-chain index sequence (`d : ℕ`):**
   - `nextEps_le_mu_nativeChainIndex_succ`: for every `d : ℕ`,
     `nextEps (nativeChainIndex (d + 1)) ≤ muVal R (nativeChainIndex (d + 1))`
     (generalizing `NativeMuFirstLevel.nextEps_le_mu_nativeChainIndex_one`, which was `d = 0`).
   - `nextEps_le_lhVal_nativeChainIndex_succ` and `kappaVal_nextEps_nativeChainIndex_succ_ne_self`:
     for every `d : ℕ`, `E_d := nextEps (nativeChainIndex (d + 1))` is an epsilon ordinal `< A`
     satisfying `E_d ≤ lhVal (nativeChainIndex (d + 1))` and `kappaVal R E_d ≠ E_d`, producing
     infinitely many explicit non-`κ`-fixed epsilon ordinals below `A`.
   - `nativeChainIndex_two_ge_nextEps_nextEps_of_mu_lt`: if `muVal R α₁⁺ < α₁⁺⁺`, then
     `chainValue 3 < α₁⁺⁺ ≤ nativeChainIndex 2`.

2. **Uniform `TerminalCapClosed` / `Stops` below `nativeChainIndex 1` and upgraded `A = C` crossing barrier:**
   - `terminalCapClosed_of_eps_le_nativeChainIndex_one` and
     `stops_and_walls_of_eps_le_nativeChainIndex_one`: every epsilon ordinal `E ≤ nativeChainIndex 1`
     unconditionally satisfies `E < A`, `TerminalCapClosed R E`, `kappaVal R E = E`,
     `Min1 (R 1) E`, `OpenWall R E`, `RoadmapHeight.Stops R E`, and `E ≤ coreBound`.
   - `lhVal_lt_nativeChainIndex_one`, `lhVal_lt_A_of_lt_nativeChainIndex_one`,
     `nativeChainIndex_one_le_of_A_le_lhVal`, `crossing_requires_nextEps_le_mu`:
     no `s < nativeChainIndex 1` can cross `nativeChainIndex 1` (hence no `s < nativeChainIndex 1`
     can cross `A`); any witness `s < A` to `A ≤ lhVal s` satisfies `nativeChainIndex 1 ≤ s`
     and dominates an epsilon ordinal `α ≤ s` with `nextEps α ≤ muVal R α`.

3. **Epsilon-limit ordinals (`IsEpsLimit`) and elimination of `nextEps` in `chainValue 3 < E`:**
   - `IsEpsLimit E := (ω : O) ^ E = E ∧ ∀ α < E, nextEps α < E`.
   - `isEpsLimit_smallVeblenOrdinal`, `isEpsLimit_towerID_succ` (`∀ m, IsEpsLimit (towerID (m + 1))`),
     `isEpsLimit_oneInf`, and `isEpsLimit_A`.
   - `chainValue_three_lt_eps_iff`: for any epsilon `E`,
     `chainValue 3 < E ↔ nextEps (nativeChainIndex 1) < E`.
   - `chainValue_three_lt_epsLimit_iff`: for any `IsEpsLimit E`,
     `chainValue 3 < E ↔ nativeChainIndex 1 < E` (eliminating `nextEps` from
     `NativeMuFirstLevel.chainValue_three_lt_thetaSup` at `smallVeblenOrdinal`,
     every `towerID (m + 1) = thetaSup stdΩ (m + 2) 0`, and `oneInf stdΩ`).

4. **Unconditional `Stops`-vs-`chainValue 3 < E` dichotomy on Wilken's tower:**
   - `stops_or_chainValue_three_lt_of_epsLimit`: for every `IsEpsLimit E`, either
     `E ≤ nativeChainIndex 1` (yielding `E < A`, `TerminalCapClosed R E`, `kappaVal R E = E`,
     `Min1 (R 1) E`, `OpenWall R E`, `Stops R E`, and `E ≤ coreBound`), or
     `nativeChainIndex 1 < E` (yielding `chainValue 3 < E` and `nextEps (nativeChainIndex 1) < E`).
   - Explicit instances at `smallVeblenOrdinal`, every `towerID (m + 1)` (with `κ`-agreement
     with `paperGlobalPrincipal`), `thetaSup stdΩ 3 0`, and `oneInf stdΩ` (`W`).

5. **`R1Calculator` kernel checks (`by decide`)** for concrete ordinals below `ε₀`.
-/

namespace LogicUnity.CrossRepo.HeightChainIndexMuDichotomy

open Classical Ordinal OriginalProblems.Patterns Set
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon rel2)
open LogicUnity.CrossRepo.DotWilkenHeight
open LogicUnity.CrossRepo.NativeMuFirstLevel
open LogicUnity.CrossRepo.HeightStopsTerminalCaps
open LogicUnity.CrossRepo.HeightTowerLocChains (isEps_thetaSup)
open LogicUnity.CrossRepo.HeightThetaSvo (one_lt_Ω₁ Ω₁_pos Ω₁_principal_add
  mul_omega_le_of_principal_add theta_std_two_zero_opow_nat theta_std_two_zero_opow_omega)
open LogicUnity.CrossRepo.Wilken2021W84CorrectedGlobalKappaDepth (paperGlobalPrincipal)
open LogicUnity.CrossRepo.RnKappaIndex (Min1)
open LogicUnity.CrossRepo.RnKappaRecursion (kappaVal lhVal lhVal_strictMono)
open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal nuVal lh2)
open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue chainCanon)
open LogicUnity.CrossRepo.RnCanonicalValueLimit (valueIndex_lt_iff)
open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)
open LogicUnity.CrossRepo.RoadmapHeight (Stops)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open LogicUnity.CrossRepo.FiniteArityVeblen (svoStep svo_eq_iSup V_lt_svo)

local notation "Ω₁" => stdΩ 1

/-! ### 0. Small helper lemmas on `nextEps` and `nativeChainIndex` -/

section Helpers

theorem nextEps_mono {α β : O} (h : α ≤ β) : nextEps α ≤ nextEps β :=
  nextEps_le_of_lt_eps (h.trans_lt (lt_nextEps β)) (nextEps_isEps β)

theorem nativeChainIndex_strictMono : StrictMono nativeChainIndex := by
  intro m n hmn
  unfold nativeChainIndex
  rw [valueIndex_lt_iff]
  induction hmn with
  | refl => exact HeightChainReachUpsilon.chainValue_lt_succ m
  | @step k _ ih => exact ih.trans (HeightChainReachUpsilon.chainValue_lt_succ k)

theorem nativeChainIndex_succ_isEps {R : Rows} (hR : presents (· ≤ 2) false R) (d : ℕ) :
    (ω : O) ^ nativeChainIndex (d + 1) = nativeChainIndex (d + 1) :=
  (terminal_data_for_native_chain hR d).1

end Helpers

/-! ### 1. All-level `nextEps ≤ muVal` at `nativeChainIndex (d + 1)` -/

section AllLevelMu

/-- Any relative `(d + 2)`-chain restricts on its first two elements to a relative pair (`d = 0`)
whose top is bounded by the original top. -/
theorem relativeChainTop_pair_of_any {ρ t : O} {d : ℕ} (F : RelativeChainTop ρ d t) :
    ∃ t' ≤ t, RelativeChainTop ρ 0 t' := by
  rcases F with ⟨f, hS, hE, hlast⟩
  let i0 : Fin (d + 2) := ⟨0, by omega⟩
  let i1 : Fin (d + 2) := ⟨1, by omega⟩
  refine ⟨f i1, ?_, fun j => if j.1 = 0 then f i0 else f i1, ?_, ?_, rfl⟩
  · rw [← hlast]
    exact hS.monotone (nativeChain_le_last i1)
  · intro a b hab
    have ha : a.1 = 0 := by omega
    have hb : b.1 = 1 := by omega
    simp only [ha, hb, ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false]
    exact hS (show i0 < i1 by simp [i0, i1])
  · intro a b hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · simp only [ha, hb, ite_true]
      exact hE i0 i0 le_rfl
    · simp only [ha, hb, ite_true, ite_false]
      exact hE i0 i1 (show i0 ≤ i1 by simp [i0, i1])
    · omega
    · simp only [ha, hb, ite_false]
      exact hE i1 i1 le_rfl

/-- **All-level `α⁺ ≤ μ_α` at canonical chain indices (unconditional):**
for every `d : ℕ`, `nextEps (nativeChainIndex (d + 1)) ≤ muVal R (nativeChainIndex (d + 1))`,
generalizing `NativeMuFirstLevel.nextEps_le_mu_nativeChainIndex_one` (`d = 0`). -/
theorem nextEps_le_mu_nativeChainIndex_succ {R : Rows} (hR : presents (· ≤ 2) false R) (d : ℕ) :
    nextEps (nativeChainIndex (d + 1)) ≤ muVal R (nativeChainIndex (d + 1)) := by
  obtain ⟨⟨aa, ep, t, F, cap⟩, -⟩ := native_chain_first_terminal_host hR d
  obtain ⟨t', ht't, F0⟩ := relativeChainTop_pair_of_any F
  have cap0 : liftChart R (nativeChainIndex (d + 1))
      (nuVal R (nativeChainIndex (d + 1)) (muVal R (nativeChainIndex (d + 1)))) t' ≤
      lh2 R (nuVal R (nativeChainIndex (d + 1)) (muVal R (nativeChainIndex (d + 1)))) :=
    ((chart_strictMono (v := nuVal R (nativeChainIndex (d + 1)) (muVal R (nativeChainIndex (d + 1))))
      hR aa ep).monotone ht't).trans cap
  exact next_le_mu_of_terminal_host' hR aa ep F0 cap0

private theorem le_nuVal {R : Rows} (hR : presents (· ≤ 2) false R) {α : O}
    (h1α : 1 < α) (hα : α < A) (hInd : RnCarlsonRecurrence.AddIndecomp α) :
    ∀ ξ ≤ muVal R α, ξ ≤ nuVal R α ξ := by
  intro ξ
  induction ξ using Ordinal.lt_wf.induction with
  | h ξ ih =>
    intro hξ
    refine le_of_forall_lt fun y hy => ?_
    exact (ih y hy (hy.le.trans hξ)).trans_lt
      ((RnCarlsonRow2Recurrence.nuVal_lt_nuVal_iff hR h1α hα hInd (hy.le.trans hξ) hξ).2 hy)

/-- At every canonical chain index `α = nativeChainIndex (d + 1)`, `nextEps α ≤ lhVal α`. -/
theorem nextEps_le_lhVal_nativeChainIndex_succ {R : Rows} (hR : presents (· ≤ 2) false R) (d : ℕ) :
    nextEps (nativeChainIndex (d + 1)) ≤ lhVal (nativeChainIndex (d + 1)) := by
  let α := nativeChainIndex (d + 1)
  have aa : α < A := nativeChainIndex_lt_A (d + 1)
  have ep : (ω : O) ^ α = α := nativeChainIndex_succ_isEps hR d
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have hmu : nextEps α ≤ muVal R α := nextEps_le_mu_nativeChainIndex_succ hR d
  have hle_nu : muVal R α ≤ nuVal R α (muVal R α) := le_nuVal hR a1 aa ai (muVal R α) le_rfl
  have hlh := RnCarlsonRow2Recurrence.nuVal_le_lh2_le_lhVal hR a1 aa ai (le_rfl : muVal R α ≤ muVal R α)
  exact hmu.trans (hle_nu.trans (hlh.1.trans hlh.2.1))

/-- **Infinitely many explicit non-`κ`-fixed epsilon ordinals below `A`:**
for every `d : ℕ`, `E := nextEps (nativeChainIndex (d + 1))` satisfies `E < A`,
`ω ^ E = E`, and `kappaVal R E ≠ E` (since `lhVal (nativeChainIndex (d + 1)) ≥ E`). -/
theorem kappaVal_nextEps_nativeChainIndex_succ_ne_self {R : Rows}
    (hR : presents (· ≤ 2) false R) (d : ℕ) :
    let E := nextEps (nativeChainIndex (d + 1))
    E < A ∧ (ω : O) ^ E = E ∧ kappaVal R E ≠ E := by
  let α := nativeChainIndex (d + 1)
  let E := nextEps α
  have hlt_next : α < nativeChainIndex (d + 2) :=
    nativeChainIndex_strictMono (by omega)
  have hE_le : E ≤ nativeChainIndex (d + 2) :=
    nextEps_le_of_lt_eps hlt_next (nativeChainIndex_succ_isEps hR (d + 1))
  have hEA : E < A := hE_le.trans_lt (nativeChainIndex_lt_A (d + 2))
  have hEep : (ω : O) ^ E = E := nextEps_isEps α
  refine ⟨hEA, hEep, ?_⟩
  intro hfix
  have hcap : TerminalCapClosed R E :=
    (kappaVal_eq_self_iff_terminalCapClosed hR hEA hEep).1 hfix
  have hlh_lt : lhVal α < E :=
    lhVal_lt_of_terminalCapClosed hR hEA.le hEep hcap α (lt_nextEps α)
  exact hlh_lt.not_ge (nextEps_le_lhVal_nativeChainIndex_succ hR d)

/-- Conditional step separation at level 2: if `muVal R α₁⁺ < α₁⁺⁺`, then `nativeChainIndex 2`
cannot equal `α₁⁺`, hence `chainValue 3 < α₁⁺⁺ ≤ nativeChainIndex 2`. -/
theorem nativeChainIndex_two_ge_nextEps_nextEps_of_mu_lt {R : Rows}
    (hR : presents (· ≤ 2) false R)
    (hmu : muVal R (nextEps (nativeChainIndex 1)) < nextEps (nextEps (nativeChainIndex 1))) :
    chainValue 3 < nextEps (nextEps (nativeChainIndex 1)) ∧
      nextEps (nextEps (nativeChainIndex 1)) ≤ nativeChainIndex 2 := by
  let α₁ := nativeChainIndex 1
  let L₁ := nextEps α₁
  let L₂ := nextEps L₁
  have hcv3 : chainValue 3 < L₂ :=
    (NativeMuFirstLevel.chainValue_three_lt_eps_iff hR (pairUpTo_all _) (nextEps_isEps L₁)).2
      (lt_nextEps L₁)
  refine ⟨hcv3, ?_⟩
  have h12 : α₁ < nativeChainIndex 2 := nativeChainIndex_strictMono (by omega)
  have hep2 : (ω : O) ^ nativeChainIndex 2 = nativeChainIndex 2 :=
    nativeChainIndex_succ_isEps hR 1
  have hL1_le : L₁ ≤ nativeChainIndex 2 := nextEps_le_of_lt_eps h12 hep2
  rcases hL1_le.eq_or_lt with hEq | hLt
  · exfalso
    have hge : nextEps (nativeChainIndex 2) ≤ muVal R (nativeChainIndex 2) :=
      nextEps_le_mu_nativeChainIndex_succ hR 1
    rw [← hEq] at hge
    exact hmu.not_ge hge
  · exact nextEps_le_of_lt_eps hLt hep2

end AllLevelMu

/-! ### 2. Uniform `Stops` below `nativeChainIndex 1` and upgraded `A = C` crossing barrier -/

section BelowNativeChainIndexOne

/-- Every epsilon ordinal `E ≤ nativeChainIndex 1` is `TerminalCapClosed R E` unconditionally. -/
theorem terminalCapClosed_of_eps_le_nativeChainIndex_one {R : Rows}
    (hR : presents (· ≤ 2) false R) {E : O}
    (hE : E ≤ nativeChainIndex 1) (hEep : (ω : O) ^ E = E) :
    TerminalCapClosed R E := by
  have hLeast := nativeChainIndex_one_isLeast_mu hR
  have hEA : E < A := hE.trans_lt (nativeChainIndex_lt_A 1)
  have hmu_lt : ∀ α < E, (ω : O) ^ α = α → muVal R α < nextEps α := by
    intro α hαE hαep
    by_contra! hge
    have hmem : α ∈ {β : O | β < A ∧ (ω : O) ^ β = β ∧ nextEps β ≤ muVal R β} :=
      ⟨hαE.trans hEA, hαep, hge⟩
    exact (hαE.trans_le hE).not_ge (hLeast.2 hmem)
  intro s hsE
  by_cases hex : ∃ α ≤ s, (ω : O) ^ α = α
  · -- Take the largest epsilon ordinal `γ ≤ s`.
    let S : Set O := {α : O | α ≤ s ∧ (ω : O) ^ α = α}
    have hne : S.Nonempty := hex
    have hbdd : BddAbove S := ⟨s, fun _ h => h.1⟩
    let γ := sSup S
    have hγ_le_s : γ ≤ s := csSup_le hne (fun _ h => h.1)
    have hγ_lt_E : γ < E := hγ_le_s.trans_lt hsE
    have hγ_ep : (ω : O) ^ γ = γ := by
      apply le_antisymm
      · rcases Ordinal.zero_or_succ_or_isSuccLimit γ with h0 | ⟨z, hz⟩ | hlim
        · obtain ⟨α₀, hα₀⟩ := hne
          have hγ_pos : 0 < γ :=
            (zero_lt_one.trans (admissible_epsilon hα₀.2).1).trans_le (le_csSup hbdd hα₀)
          exact absurd h0 hγ_pos.ne'
        · have hzlt : z < γ := hz ▸ lt_add_one z
          obtain ⟨α, hαS, hzα⟩ := (lt_csSup_iff hbdd hne).1 hzlt
          have hα_eq : α = γ := le_antisymm (le_csSup hbdd hαS)
            (hz.symm ▸ Order.add_one_le_of_lt hzα)
          exact hα_eq ▸ hαS.2.le
        · rw [(Ordinal.isNormal_opow Ordinal.one_lt_omega0).apply_of_isSuccLimit hlim]
          refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
          obtain ⟨α, hαS, hxα⟩ := (lt_csSup_iff hbdd hne).1 hx
          calc (ω : O) ^ x ≤ (ω : O) ^ α := Ordinal.opow_le_opow_right Ordinal.omega0_pos hxα.le
            _ = α := hαS.2
            _ ≤ γ := le_csSup hbdd hαS
      · exact Ordinal.right_le_opow γ Ordinal.one_lt_omega0
    have hnext_le_E : nextEps γ ≤ E := nextEps_le_of_lt_eps hγ_lt_E hEep
    have hγ_lim : Order.IsSuccLimit (nextEps γ) :=
      (nextEps_isEps γ) ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow
        (zero_lt_one.trans (admissible_epsilon (nextEps_isEps γ)).1)
    -- Bound the terminal cap at `γ` itself if `muVal R γ` is a power of `ω`.
    by_cases hηex : ∃ η : O, (ω : O) ^ η = muVal R γ
    · obtain ⟨η₀, hη₀⟩ := hηex
      have hη₀_lt : η₀ < nextEps γ :=
        (Ordinal.right_le_opow η₀ Ordinal.one_lt_omega0).trans_lt
          (hη₀.symm ▸ hmu_lt γ hγ_lt_E hγ_ep)
      have hcapγ : terminalCap R γ η₀ < nextEps γ :=
        terminalCap_lt_next_of_mu_lt' hR (hγ_lt_E.trans hEA) hγ_ep hη₀ hη₀_lt
      let M := max (γ + 1) (terminalCap R γ η₀ + 1)
      have hM_lt : M < E := by
        refine (max_lt ?_ ?_).trans_le hnext_le_E
        · exact hγ_lim.add_one_lt (lt_nextEps γ)
        · exact hγ_lim.add_one_lt hcapγ
      refine ⟨M, hM_lt, ?_⟩
      intro α hαs hαep η hη
      have hα_le_γ : α ≤ γ := le_csSup hbdd ⟨hαs, hαep⟩
      rcases hα_le_γ.eq_or_lt with rfl | hα_lt_γ
      · have hηeq : η = η₀ :=
          (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.injective (hη.trans hη₀.symm)
        rw [hηeq]
        exact (lt_add_one _).trans_le (le_max_right _ _)
      · have hη_lt : η < nextEps α :=
          (Ordinal.right_le_opow η Ordinal.one_lt_omega0).trans_lt
            (hη.symm ▸ hmu_lt α (hα_lt_γ.trans hγ_lt_E) hαep)
        have hcapα : terminalCap R α η < nextEps α :=
          terminalCap_lt_next_of_mu_lt' hR ((hα_lt_γ.trans hγ_lt_E).trans hEA) hαep hη hη_lt
        exact hcapα.trans_le ((nextEps_le_of_lt_eps hα_lt_γ hγ_ep).trans
          ((lt_add_one γ).le.trans (le_max_left _ _)))
    · refine ⟨γ + 1, (hγ_lim.add_one_lt (lt_nextEps γ)).trans_le hnext_le_E, ?_⟩
      intro α hαs hαep η hη
      have hα_le_γ : α ≤ γ := le_csSup hbdd ⟨hαs, hαep⟩
      rcases hα_le_γ.eq_or_lt with rfl | hα_lt_γ
      · exact absurd ⟨η, hη⟩ hηex
      · have hη_lt : η < nextEps α :=
          (Ordinal.right_le_opow η Ordinal.one_lt_omega0).trans_lt
            (hη.symm ▸ hmu_lt α (hα_lt_γ.trans hγ_lt_E) hαep)
        have hcapα : terminalCap R α η < nextEps α :=
          terminalCap_lt_next_of_mu_lt' hR ((hα_lt_γ.trans hγ_lt_E).trans hEA) hαep hη hη_lt
        exact hcapα.trans_le ((nextEps_le_of_lt_eps hα_lt_γ hγ_ep).trans (lt_add_one γ).le)
  · refine ⟨1, (admissible_epsilon hEep).1, ?_⟩
    intro α hαs hαep _ _
    exact absurd ⟨α, hαs, hαep⟩ hex

/-- **Full unconditional `Stops` / `OpenWall` / `κ`-fixity package for every epsilon ordinal
`E ≤ nativeChainIndex 1`.** -/
theorem stops_and_walls_of_eps_le_nativeChainIndex_one {R : Rows}
    (hR : presents (· ≤ 2) false R) {E : O}
    (hE : E ≤ nativeChainIndex 1) (hEep : (ω : O) ^ E = E) :
    E < A ∧ TerminalCapClosed R E ∧ kappaVal R E = E ∧
      Min1 (R 1) E ∧ OpenWall R E ∧ Stops R E ∧ E ≤ coreBound := by
  have hEA : E < A := hE.trans_lt (nativeChainIndex_lt_A 1)
  have hcap : TerminalCapClosed R E := terminalCapClosed_of_eps_le_nativeChainIndex_one hR hE hEep
  have hkap : kappaVal R E = E := (kappaVal_eq_self_iff_terminalCapClosed hR hEA hEep).2 hcap
  obtain ⟨hStops, hMin, hOpen, hC⟩ :=
    stops_and_walls_of_terminalCapClosed_le hR hEA.le hEep hcap
  exact ⟨hEA, hcap, hkap, hMin, hOpen, hStops, hC⟩

/-- `lhVal` maps every `s < nativeChainIndex 1` strictly below `nativeChainIndex 1`. -/
theorem lhVal_lt_nativeChainIndex_one {R : Rows} (hR : presents (· ≤ 2) false R)
    {s : O} (hs : s < nativeChainIndex 1) :
    lhVal s < nativeChainIndex 1 := by
  have hep := nativeChainIndex_succ_isEps hR 0
  have hcap := terminalCapClosed_of_eps_le_nativeChainIndex_one hR le_rfl hep
  exact lhVal_lt_of_terminalCapClosed hR (nativeChainIndex_lt_A 1).le hep hcap s hs

/-- **Upgraded `A = C` crossing barrier (part 1):** no `s < nativeChainIndex 1` can cross `A`. -/
theorem lhVal_lt_A_of_lt_nativeChainIndex_one {R : Rows} (hR : presents (· ≤ 2) false R)
    {s : O} (hs : s < nativeChainIndex 1) :
    lhVal s < A :=
  (lhVal_lt_nativeChainIndex_one hR hs).trans (nativeChainIndex_lt_A 1)

/-- **Upgraded `A = C` crossing barrier (part 2):** any `s < A` with `A ≤ lhVal s` satisfies
`nativeChainIndex 1 ≤ s`. -/
theorem nativeChainIndex_one_le_of_A_le_lhVal {R : Rows} (hR : presents (· ≤ 2) false R)
    {s : O} (_hsA : s < A) (hcross : A ≤ lhVal s) :
    nativeChainIndex 1 ≤ s :=
  le_of_not_gt fun hlt => (lhVal_lt_A_of_lt_nativeChainIndex_one hR hlt).not_ge hcross

/-- **Upgraded `A = C` crossing barrier (part 3):** any crossing `A ≤ lhVal s` (`s < A`)
dominates an epsilon ordinal `α ≤ s` with `nextEps α ≤ muVal R α`. -/
theorem crossing_requires_nextEps_le_mu {R : Rows} (hR : presents (· ≤ 2) false R)
    {s : O} (hsA : s < A) (hcross : A ≤ lhVal s) :
    ∃ α ≤ s, (ω : O) ^ α = α ∧ nextEps α ≤ muVal R α :=
  ⟨nativeChainIndex 1, nativeChainIndex_one_le_of_A_le_lhVal hR hsA hcross,
    nativeChainIndex_succ_isEps hR 0, nextEps_le_mu_nativeChainIndex_succ hR 0⟩

end BelowNativeChainIndexOne

/-! ### 3. Limit-of-epsilon ordinals (`IsEpsLimit`) and `chainValue 3 < E ↔ nativeChainIndex 1 < E` -/

section EpsLimit

/-- An ordinal `E` is a **limit of epsilon ordinals** if `ω ^ E = E` and every `α < E` has
`nextEps α < E` (equivalently, `E` is a limit of strictly smaller epsilon ordinals). -/
def IsEpsLimit (E : O) : Prop :=
  (ω : O) ^ E = E ∧ ∀ α < E, nextEps α < E

/-- Any countable supremum of strictly smaller epsilon ordinals is an `IsEpsLimit`. -/
theorem isEpsLimit_iSup {f : ℕ → O}
    (hEp : ∀ i, (ω : O) ^ f i = f i)
    (hLt : ∀ i, f i < ⨆ j, f j) :
    IsEpsLimit (⨆ j, f j) := by
  have hnext : ∀ α < ⨆ j, f j, nextEps α < ⨆ j, f j := by
    intro α hα
    obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.1 hα
    exact (nextEps_le_of_lt_eps hi (hEp i)).trans_lt (hLt i)
  refine ⟨?_, hnext⟩
  apply le_antisymm
  · have hlim : Order.IsSuccLimit (⨆ j, f j) := by
      rw [Ordinal.isSuccLimit_iff]
      refine ⟨((zero_lt_one.trans (admissible_epsilon (hEp 0)).1).trans (hLt 0)).ne', ?_⟩
      intro x hx
      obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.1 hx.lt
      have hlim_i : Order.IsSuccLimit (f i) :=
        (hEp i) ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow
          (zero_lt_one.trans (admissible_epsilon (hEp i)).1)
      exact hx.2 (lt_add_one x) ((hlim_i.add_one_lt hi).trans (hLt i))
    rw [(Ordinal.isNormal_opow Ordinal.one_lt_omega0).apply_of_isSuccLimit hlim]
    refine Ordinal.iSup_le fun ⟨x, hx⟩ => ?_
    obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.1 hx
    calc (ω : O) ^ x ≤ (ω : O) ^ f i := Ordinal.opow_le_opow_right Ordinal.omega0_pos hi.le
      _ = f i := hEp i
      _ ≤ ⨆ j, f j := Ordinal.le_iSup f i
  · exact Ordinal.right_le_opow _ Ordinal.one_lt_omega0

/-- Any `theta stdΩ n 0 ξ` (`n ≥ 1`) with `Ω₁ ≤ ξ` and `theta stdΩ n 0 ξ < Ω₁`
is an epsilon ordinal. -/
theorem isEps_theta_of_Omega1_le {n : ℕ} (hn : 0 < n) {ξ : O}
    (hΩ : Ω₁ ≤ ξ) (hth_lt : theta stdΩ n 0 ξ < Ω₁) :
    (ω : O) ^ theta stdΩ n 0 ξ = theta stdΩ n 0 ξ := by
  have hth_pos : (0 : O) < theta stdΩ n 0 ξ :=
    zero_lt_one.trans_le (by simpa [stdΩ] using Omega_le_theta hn stdLadder (α := ξ))
  have h1_lt : (1 : O) < theta stdΩ n 0 ξ := by
    have h0_eq : theta stdΩ n 0 0 = 1 := theta_zero hn stdLadder
    rw [← h0_eq]
    exact theta_lt_theta hn (Ω₁_pos.trans_le hΩ) hth_lt (Hull.lowβ hth_pos)
      (h0_eq ▸ HeightThetaSvo.one_lt_Ω₁)
  have hlim : Order.IsSuccLimit (theta stdΩ n 0 ξ) := by
    have hP := theta_principal hn stdLadder (m := 0) (α := ξ)
    rw [Ordinal.isSuccLimit_iff]
    refine ⟨hth_pos.ne', fun x hx => ?_⟩
    exact hx.2 (lt_add_one x) (hP hx.lt h1_lt)
  apply le_antisymm
  · rw [(Ordinal.isNormal_opow Ordinal.one_lt_omega0).apply_of_isSuccLimit hlim]
    refine Ordinal.iSup_le fun ⟨y, hy⟩ => ?_
    have hy1 : y < Ω₁ := hy.trans hth_lt
    have hyξ : y < ξ := hy1.trans_le hΩ
    have hth_y_lt : theta stdΩ n 0 y < Ω₁ :=
      theta_lt_of_lt (m := 0) hn stdLadder hy1
    have hlt : theta stdΩ n 0 y < theta stdΩ n 0 ξ :=
      theta_lt_theta hn hyξ hth_lt (Hull.lowβ hy) hth_y_lt
    exact (opow_le_theta (m := 0) hn stdLadder hy1).trans hlt.le
  · exact Ordinal.right_le_opow _ Ordinal.one_lt_omega0

/-- `smallVeblenOrdinal` is a limit of epsilon ordinals. -/
theorem isEpsLimit_smallVeblenOrdinal : IsEpsLimit smallVeblenOrdinal := by
  have h1_lt : (1 : O) < smallVeblenOrdinal :=
    (FiniteArityVeblen.one_lt_svoStep 0).trans_le (svo_eq_iSup ▸ Ordinal.le_iSup svoStep 0)
  have hlt_svo : ∀ d : ℕ, svoStep d < smallVeblenOrdinal := by
    intro d
    unfold svoStep
    refine V_lt_svo _ _ ?_ (zero_lt_one.trans h1_lt)
    intro c hc
    rcases (by simpa [List.mem_cons, List.mem_replicate] using hc :
      c = 1 ∨ d ≠ 0 ∧ c = 0) with rfl | ⟨_, rfl⟩
    · exact h1_lt
    · exact zero_lt_one.trans h1_lt
  rw [svo_eq_iSup]
  refine isEpsLimit_iSup (fun d => ?_) (fun d => ?_)
  · have hth_lt : theta stdΩ 2 0 (Ω₁ ^ ((d + 1 : ℕ) : O)) < Ω₁ := by
      rw [theta_std_two_zero_opow_nat d]
      exact (hlt_svo d).trans (HeightThetaSvo.svo_lt_oneInf.trans (oneInf_lt stdLadder))
    rw [← theta_std_two_zero_opow_nat d]
    have hΩ : Ω₁ ≤ Ω₁ ^ ((d + 1 : ℕ) : O) := by
      simpa using (Ordinal.isNormal_opow one_lt_Ω₁).monotone
        (show (1 : O) ≤ ((d + 1 : ℕ) : O) by norm_cast; omega)
    exact isEps_theta_of_Omega1_le (by omega) hΩ hth_lt
  · rw [← svo_eq_iSup]
    exact hlt_svo d

/-- Every Wilken tower level `towerID (m + 1) = thetaSup stdΩ (m + 2) 0` (`m : ℕ`)
is a limit of epsilon ordinals. -/
theorem isEpsLimit_towerID_succ (m : ℕ) : IsEpsLimit (towerID (m + 1)) := by
  rw [towerID_eq_thetaSup]
  have hsup : thetaSup stdΩ (m + 2) 0 = ⨆ k : ℕ, bigTheta stdΩ (m + 2) (k + 1) 0 := by
    apply le_antisymm
    · refine Ordinal.iSup_le fun k => ?_
      cases k with
      | zero =>
        have h01 : bigTheta stdΩ (m + 2) 0 0 ≤ bigTheta stdΩ (m + 2) 1 0 :=
          (bigTheta_strictMono stdLadder (by omega) (show (0 : ℕ) < 1 by omega)).le
        exact h01.trans (Ordinal.le_iSup (fun j : ℕ => bigTheta stdΩ (m + 2) (j + 1) 0) 0)
      | succ k => exact Ordinal.le_iSup (fun j : ℕ => bigTheta stdΩ (m + 2) (j + 1) 0) k
    · exact Ordinal.iSup_le fun k => Ordinal.le_iSup (fun j : ℕ => bigTheta stdΩ (m + 2) j 0) (k + 1)
  rw [hsup]
  refine isEpsLimit_iSup (fun k => ?_) (fun k => ?_)
  · have hth_lt : bigTheta stdΩ (m + 2) (k + 1) 0 < Ω₁ :=
      (bigTheta_collapse (n := m + 2) (j := 0) stdLadder (by omega) (k + 1)).1
    rw [bigTheta_of_lt (by omega : 0 + 1 < m + 2)] at hth_lt ⊢
    have hΩ : Ω₁ ≤ bigTheta stdΩ (m + 2) (k + 1) 1 := by
      cases m with
      | zero =>
        rw [bigTheta_top (by omega : ¬ (1 + 1 < 2)), Function.iterate_succ_apply']
        exact Omega_le_theta (n := 2) (m := 1) (by omega) stdLadder
      | succ m' =>
        rw [bigTheta_of_lt (by omega : 1 + 1 < m' + 1 + 2)]
        exact Omega_le_theta (n := m' + 1 + 2) (m := 1) (by omega) stdLadder
    exact isEps_theta_of_Omega1_le (by omega) hΩ hth_lt
  · rw [← hsup]
    exact lt_thetaSup stdLadder (by omega) (k + 1)

/-- `oneInf stdΩ` (`W`) is a limit of epsilon ordinals. -/
theorem isEpsLimit_oneInf : IsEpsLimit (oneInf stdΩ) := by
  rw [← iSup_towerID]
  exact isEpsLimit_iSup (fun n => (towerID_eq_thetaSup n) ▸ isEps_thetaSup n)
    (fun n => (iSup_towerID).symm ▸ towerID_lt_W n)

/-- `A = canonicalAnswer 2` is a limit of epsilon ordinals. -/
theorem isEpsLimit_A {R : Rows} (hR : presents (· ≤ 2) false R) : IsEpsLimit A := by
  have hsup : A = ⨆ d : ℕ, nativeChainIndex (d + 1) := by
    rw [← iSup_nativeChainIndex]
    apply le_antisymm
    · refine Ordinal.iSup_le fun n => ?_
      cases n with
      | zero =>
        exact (nativeChainIndex_strictMono (show (0 : ℕ) < 1 by omega)).le.trans
          (Ordinal.le_iSup (fun d : ℕ => nativeChainIndex (d + 1)) 0)
      | succ d => exact Ordinal.le_iSup (fun k : ℕ => nativeChainIndex (k + 1)) d
    · exact Ordinal.iSup_le fun d => Ordinal.le_iSup nativeChainIndex (d + 1)
  rw [hsup]
  refine isEpsLimit_iSup (fun d => nativeChainIndex_succ_isEps hR d) (fun d => ?_)
  rw [← hsup]
  exact nativeChainIndex_lt_A (d + 1)

/-- Unconditional form of `NativeMuFirstLevel.chainValue_three_lt_eps_iff`:
for any epsilon ordinal `E`, `chainValue 3 < E ↔ nextEps (nativeChainIndex 1) < E`. -/
theorem chainValue_three_lt_eps_iff_uncond {R : Rows} (hR : presents (· ≤ 2) false R)
    {E : O} (hEep : (ω : O) ^ E = E) :
    chainValue 3 < E ↔ nextEps (nativeChainIndex 1) < E :=
  NativeMuFirstLevel.chainValue_three_lt_eps_iff hR (pairUpTo_all _) hEep

/-- **Elimination of `nextEps` at every epsilon-limit `E`:**
if `IsEpsLimit E`, then `chainValue 3 < E ↔ nativeChainIndex 1 < E`. -/
theorem chainValue_three_lt_epsLimit_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    {E : O} (hE : IsEpsLimit E) :
    chainValue 3 < E ↔ nativeChainIndex 1 < E := by
  rw [chainValue_three_lt_eps_iff_uncond hR hE.1]
  exact ⟨fun h => (lt_nextEps (nativeChainIndex 1)).trans h, fun h => hE.2 _ h⟩

/-- Exact reduction at `smallVeblenOrdinal`:
`chainValue 3 < smallVeblenOrdinal ↔ nativeChainIndex 1 < smallVeblenOrdinal`. -/
theorem chainValue_three_lt_svo_iff {R : Rows} (hR : presents (· ≤ 2) false R) :
    chainValue 3 < smallVeblenOrdinal ↔ nativeChainIndex 1 < smallVeblenOrdinal :=
  chainValue_three_lt_epsLimit_iff hR isEpsLimit_smallVeblenOrdinal

/-- Exact reduction at every Wilken tower level `towerID (m + 1) = thetaSup stdΩ (m + 2) 0`:
`chainValue 3 < towerID (m + 1) ↔ nativeChainIndex 1 < towerID (m + 1)`. -/
theorem chainValue_three_lt_towerID_succ_iff {R : Rows} (hR : presents (· ≤ 2) false R) (m : ℕ) :
    chainValue 3 < towerID (m + 1) ↔ nativeChainIndex 1 < towerID (m + 1) :=
  chainValue_three_lt_epsLimit_iff hR (isEpsLimit_towerID_succ m)

/-- Sharpens `NativeMuFirstLevel.chainValue_three_lt_thetaSup` by removing `nextEps`:
`chainValue 3 < thetaSup stdΩ 3 0 ↔ nativeChainIndex 1 < thetaSup stdΩ 3 0`. -/
theorem chainValue_three_lt_thetaSup_three_iff {R : Rows} (hR : presents (· ≤ 2) false R) :
    chainValue 3 < thetaSup stdΩ 3 0 ↔ nativeChainIndex 1 < thetaSup stdΩ 3 0 := by
  simpa only [towerID_eq_thetaSup] using chainValue_three_lt_towerID_succ_iff hR 1

/-- Exact reduction at `oneInf stdΩ` (`W`):
`chainValue 3 < oneInf stdΩ ↔ nativeChainIndex 1 < oneInf stdΩ`. -/
theorem chainValue_three_lt_oneInf_iff {R : Rows} (hR : presents (· ≤ 2) false R) :
    chainValue 3 < oneInf stdΩ ↔ nativeChainIndex 1 < oneInf stdΩ :=
  chainValue_three_lt_epsLimit_iff hR isEpsLimit_oneInf

end EpsLimit

/-! ### 4. Unconditional `Stops`-vs-`chainValue 3 < E` dichotomy on Wilken's tower -/

section TowerDichotomy

/-- **Master unconditional dichotomy at any epsilon-limit ordinal `E`:**
either `E ≤ nativeChainIndex 1` (giving `E < A`, `TerminalCapClosed R E`, `kappaVal R E = E`,
`Min1 (R 1) E`, `OpenWall R E`, `Stops R E`, and `E ≤ coreBound`),
or `nativeChainIndex 1 < E` (giving `chainValue 3 < E` and `nextEps (nativeChainIndex 1) < E`). -/
theorem stops_or_chainValue_three_lt_of_epsLimit {R : Rows}
    (hR : presents (· ≤ 2) false R) {E : O} (hE : IsEpsLimit E) :
    (E ≤ nativeChainIndex 1 ∧ E < A ∧ TerminalCapClosed R E ∧ kappaVal R E = E ∧
      Min1 (R 1) E ∧ OpenWall R E ∧ Stops R E ∧ E ≤ coreBound) ∨
    (nativeChainIndex 1 < E ∧ nextEps (nativeChainIndex 1) < E ∧ chainValue 3 < E) := by
  rcases le_or_gt E (nativeChainIndex 1) with hle | hlt
  · left
    obtain ⟨hA, hcap, hkap, hmin, hopen, hstops, hC⟩ :=
      stops_and_walls_of_eps_le_nativeChainIndex_one hR hle hE.1
    exact ⟨hle, hA, hcap, hkap, hmin, hopen, hstops, hC⟩
  · right
    exact ⟨hlt, hE.2 _ hlt, (chainValue_three_lt_epsLimit_iff hR hE).2 hlt⟩

/-- Unconditional dichotomy at `smallVeblenOrdinal`:
either `Stops R smallVeblenOrdinal` with `kappaVal R smallVeblenOrdinal = smallVeblenOrdinal`
(and `smallVeblenOrdinal ≤ nativeChainIndex 1`), or `chainValue 3 < smallVeblenOrdinal`. -/
theorem stops_or_chainValue_three_lt_smallVeblenOrdinal {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    (smallVeblenOrdinal ≤ nativeChainIndex 1 ∧ smallVeblenOrdinal < A ∧
      kappaVal R smallVeblenOrdinal = smallVeblenOrdinal ∧
      Min1 (R 1) smallVeblenOrdinal ∧ OpenWall R smallVeblenOrdinal ∧
      Stops R smallVeblenOrdinal ∧ smallVeblenOrdinal ≤ coreBound) ∨
    (nativeChainIndex 1 < smallVeblenOrdinal ∧ chainValue 3 < smallVeblenOrdinal) := by
  rcases stops_or_chainValue_three_lt_of_epsLimit hR isEpsLimit_smallVeblenOrdinal with h | h
  · left; exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · right; exact ⟨h.1, h.2.2⟩

/-- Unconditional dichotomy at every Wilken tower level `towerID (m + 1) = thetaSup stdΩ (m + 2) 0`
(including `towerID 1 = thetaSup stdΩ 2 0` and `towerID 2 = thetaSup stdΩ 3 0`):
either `towerID (m + 1) ≤ nativeChainIndex 1` (delivering `Stops`, `OpenWall`, `Min1`,
`towerID (m + 1) ≤ coreBound`, and exact native-vs-Wilken `κ`-agreement),
or `chainValue 3 < towerID (m + 1)`. -/
theorem stops_or_chainValue_three_lt_towerID_succ {R : Rows}
    (hR : presents (· ≤ 2) false R) (m : ℕ) :
    (towerID (m + 1) ≤ nativeChainIndex 1 ∧ towerID (m + 1) < A ∧
      kappaVal R (towerID (m + 1)) = towerID (m + 1) ∧
      kappaVal R (towerID (m + 1)) = paperGlobalPrincipal (towerID (m + 1)) ∧
      Min1 (R 1) (towerID (m + 1)) ∧ OpenWall R (towerID (m + 1)) ∧
      Stops R (towerID (m + 1)) ∧ towerID (m + 1) ≤ coreBound) ∨
    (nativeChainIndex 1 < towerID (m + 1) ∧ chainValue 3 < towerID (m + 1)) := by
  rcases stops_or_chainValue_three_lt_of_epsLimit hR (isEpsLimit_towerID_succ m) with h | h
  · left
    have hagree : kappaVal R (towerID (m + 1)) = paperGlobalPrincipal (towerID (m + 1)) :=
      (towerID_kappa_agreement_iff_terminalCapClosed hR h.2.1).2 h.2.2.1
    exact ⟨h.1, h.2.1, h.2.2.2.1, hagree, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · right; exact ⟨h.1, h.2.2⟩

/-- **Unconditional dichotomy at `oneInf stdΩ` (`W`, the full `HEIGHT` target):**
either `oneInf stdΩ ≤ nativeChainIndex 1` (which settles the entire `Stops` half of `HEIGHT`:
`Stops R (oneInf stdΩ) ∧ oneInf stdΩ ≤ coreBound`, together with `oneInf stdΩ < A`,
`TerminalCapClosed R (oneInf stdΩ)`, `Min1`, and `OpenWall`),
or `nativeChainIndex 1 < oneInf stdΩ` and `chainValue 3 < oneInf stdΩ`. -/
theorem stops_or_chainValue_three_lt_oneInf {R : Rows}
    (hR : presents (· ≤ 2) false R) :
    (oneInf stdΩ ≤ nativeChainIndex 1 ∧ oneInf stdΩ < A ∧
      TerminalCapClosed R (oneInf stdΩ) ∧ kappaVal R (oneInf stdΩ) = oneInf stdΩ ∧
      Min1 (R 1) (oneInf stdΩ) ∧ OpenWall R (oneInf stdΩ) ∧
      Stops R (oneInf stdΩ) ∧ oneInf stdΩ ≤ coreBound) ∨
    (nativeChainIndex 1 < oneInf stdΩ ∧ chainValue 3 < oneInf stdΩ) := by
  rcases stops_or_chainValue_three_lt_of_epsLimit hR isEpsLimit_oneInf with h | h
  · left; exact h
  · right; exact ⟨h.1, h.2.2⟩

end TowerDichotomy

/-! ### 5. `R1Calculator` kernel checks (`by decide`) below `ε₀` -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nThree : NONote := ⟨.oadd .zero 3 .zero, by decide⟩
private def nOmegaSqPlusOmegaPlus1 : NONote :=
  ⟨.oadd nTwo.val 1 (.oadd nOne.val 1 nOne.val), by decide⟩
private def nOmegaPowOmegaSqPlusOmegaPlus1 : NONote :=
  ⟨.oadd nOmegaSqPlusOmegaPlus1.val 1 .zero, by decide⟩
private def nOmegaPowOmegaPlus1 : NONote := ⟨.oadd (.oadd nOne.val 1 nOne.val) 1 .zero, by decide⟩

/-- Below `ε₀`: `endpoint (ω^(ω² + ω + 1)) = ω^(ω² + ω + 1) + ω² + ω + 2`. -/
theorem r1calc_endpoint_pow_omegaSq_plus_omega_plus_one :
    endpoint nOmegaPowOmegaSqPlusOmegaPlus1.val =
      .oadd nOmegaSqPlusOmegaPlus1.val 1 (.oadd nTwo.val 1 (.oadd nOne.val 1 nTwo.val)) :=
  by decide

theorem r1calc_interval_pow_omegaSq_plus_omega_plus_one :
    intervalCheck nOmegaPowOmegaSqPlusOmegaPlus1
      ⟨.oadd nOmegaSqPlusOmegaPlus1.val 1 (.oadd nTwo.val 1 (.oadd nOne.val 1 nTwo.val)),
        by decide⟩ = true := by decide

theorem r1calc_interval_pow_omegaSq_plus_omega_plus_one_past_wall :
    intervalCheck nOmegaPowOmegaSqPlusOmegaPlus1
      ⟨.oadd nOmegaSqPlusOmegaPlus1.val 1 (.oadd nTwo.val 1 (.oadd nOne.val 1 nThree.val)),
        by decide⟩ = false := by decide

/-- Below `ε₀`: `endpoint (ω^(ω + 1)) = ω^(ω + 1) + ω + 2`. -/
theorem r1calc_endpoint_pow_omegaPlus1 :
    endpoint nOmegaPowOmegaPlus1.val =
      .oadd (.oadd nOne.val 1 nOne.val) 1 (.oadd nOne.val 1 nTwo.val) := by decide

theorem r1calc_interval_pow_omegaPlus1 :
    intervalCheck nOmegaPowOmegaPlus1
      ⟨.oadd (.oadd nOne.val 1 nOne.val) 1 (.oadd nOne.val 1 nTwo.val), by decide⟩ = true := by
  decide

theorem r1calc_interval_pow_omegaPlus1_past_wall :
    intervalCheck nOmegaPowOmegaPlus1
      ⟨.oadd (.oadd nOne.val 1 nOne.val) 1 (.oadd nOne.val 1 nThree.val), by decide⟩ = false := by
  decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.HeightChainIndexMuDichotomy

#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.nextEps_le_mu_nativeChainIndex_succ
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.nextEps_le_lhVal_nativeChainIndex_succ
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.kappaVal_nextEps_nativeChainIndex_succ_ne_self
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.nativeChainIndex_two_ge_nextEps_nextEps_of_mu_lt
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.terminalCapClosed_of_eps_le_nativeChainIndex_one
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.stops_and_walls_of_eps_le_nativeChainIndex_one
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.lhVal_lt_nativeChainIndex_one
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.lhVal_lt_A_of_lt_nativeChainIndex_one
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.nativeChainIndex_one_le_of_A_le_lhVal
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.crossing_requires_nextEps_le_mu
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.isEpsLimit_smallVeblenOrdinal
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.isEpsLimit_towerID_succ
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.isEpsLimit_oneInf
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.isEpsLimit_A
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.chainValue_three_lt_epsLimit_iff
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.chainValue_three_lt_thetaSup_three_iff
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.chainValue_three_lt_oneInf_iff
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.stops_or_chainValue_three_lt_of_epsLimit
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.stops_or_chainValue_three_lt_smallVeblenOrdinal
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.stops_or_chainValue_three_lt_towerID_succ
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.stops_or_chainValue_three_lt_oneInf
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.r1calc_endpoint_pow_omegaSq_plus_omega_plus_one
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.r1calc_interval_pow_omegaSq_plus_omega_plus_one
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.r1calc_interval_pow_omegaSq_plus_omega_plus_one_past_wall
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.r1calc_endpoint_pow_omegaPlus1
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.r1calc_interval_pow_omegaPlus1
#print axioms LogicUnity.CrossRepo.HeightChainIndexMuDichotomy.r1calc_interval_pow_omegaPlus1_past_wall
