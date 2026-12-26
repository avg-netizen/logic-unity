-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightChainIndexMuDichotomy; 100 of 699 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.NativeMuFirstLevelFinal

/-! # HeightChainIndexMuDichotomy

2 of the 44 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightChainIndexMuDichotomy:
`stops_and_walls_of_eps_le_nativeChainIndex_one`.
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

open LogicUnity.CrossRepo.RnKappaIndex (Min1)

open LogicUnity.CrossRepo.RnKappaRecursion (kappaVal lhVal lhVal_strictMono)

open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal nuVal lh2)

open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue chainCanon)

open LogicUnity.CrossRepo.RnCanonicalValueLimit (valueIndex_lt_iff)

open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)

open LogicUnity.CrossRepo.RoadmapHeight (Stops)

local notation "Ω₁" => stdΩ 1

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

end BelowNativeChainIndexOne

end LogicUnity.CrossRepo.HeightChainIndexMuDichotomy
