import LogicUnity.CrossRepo.NativeMuFirstLevelFinal
import LogicUnity.CrossRepo.DotWilkenBridgePowerStarts

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeCover
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open HeightStopsTerminalCaps (nextEps)
open NativeMuFirstLevel RelativeBelowEpsilonCaps RnCarlsonRecurrence
open Wilken2021

theorem native_nextEps_admitted_iff_row_one {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A)
    (ep : (ω:O)^a=a) (K : kappaVal R a=a) :
    nextEps a≤muVal R a ↔ R 1 a (nextEps a) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have L := nextEps_spec a
  have W := (kappaVal_spec hR aA).2.1
  constructor
  · intro M
    have G := DotWilkenBridgePowerStarts.nuVal_grid_lower hR aA ep M
    have Eql : a * nextEps a = nextEps a :=
      NativeMuFirstLevel.mul_absorb ep L.2.1 L.1
    rw [K, Eql] at G
    have H := (nuVal_mem_nuSet hR a1 aA ai M).1.2
    have E := (RnKappaIndex.laws hR).between W.1 (by simpa only [K] using L.1.le) (G.trans H)
    simpa only [K] using E
  · intro E
    by_contra! M
    have T := wall_lt_eps_of_mu_lt_nextEps hR aA ep L M L.2.1 (by simpa only [K] using L.1)
    have E' : R 1 (kappaVal R a) (nextEps a) := by simpa only [K] using E
    exact T.not_ge (W.2 E')

theorem first_native_three_chain_host_iff_covers {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (ep : (ω:O)^a=a) :
    nativeChainIndex 1=a ↔
      (∀ b<a, (ω:O)^b=b → muVal R b<nextEps b) ∧ R 1 a (nextEps a) := by
  have H := nativeChainIndex_one_isLeast_mu hR
  constructor
  · intro E
    have K := kappa_nativeChainIndex_one_fixed hR
    rw [E] at K
    constructor
    · intro b ba eb
      by_contra! M
      have C : nativeChainIndex 1 ≤ b := H.2 ⟨ba.trans aA,eb,M⟩
      exact ba.not_ge (by simpa only [E] using C)
    · apply (native_nextEps_admitted_iff_row_one hR aA ep K).1
      have M := H.1.2.2
      simpa only [E] using M
  · rintro ⟨earlier, C⟩
    have K := kappa_fixed_of_charts_below_nextEps hR aA ep (by
      intro b ba eb l L
      have le := HeightStopsTerminalCaps.nextEps_le_of_lt_eps L.1 L.2.1
      exact (earlier b ba eb).trans_le le)
    have M := (native_nextEps_admitted_iff_row_one hR aA ep K).2 C
    apply le_antisymm (H.2 ⟨aA,ep,M⟩)
    by_contra! E
    exact (earlier _ E H.1.2.1).not_ge H.1.2.2

/-- The first threshold may be found using the native row-one
relation alone, with no access to native or arithmetic ν/μ. -/
theorem native_three_chain_host_is_least_epsilon_cover {R : Rows}
    (hR : presents (·≤2) false R) :
    IsLeast {a : O | a < A ∧ (ω:O)^a=a ∧ R 1 a (nextEps a)} (nativeChainIndex 1) := by
  let h := nativeChainIndex 1
  have H : h < A ∧ (ω:O)^h=h ∧ nextEps h ≤ muVal R h :=
    (nativeChainIndex_one_isLeast_mu hR).1
  obtain ⟨early, cover⟩ :=
    (first_native_three_chain_host_iff_covers hR H.1 H.2.1).1 rfl
  refine ⟨⟨H.1,H.2.1,cover⟩, ?_⟩
  intro b B
  by_contra! bh
  have K := kappa_fixed_of_charts_below_nextEps hR B.1 B.2.1 (by
    intro d db ed l L
    exact (early d (db.trans bh) ed).trans_le
      (HeightStopsTerminalCaps.nextEps_le_of_lt_eps L.1 L.2.1))
  exact (early b bh B.2.1).not_ge
    ((native_nextEps_admitted_iff_row_one hR B.1 B.2.1 K).2 B.2.2)

#print axioms native_three_chain_host_is_least_epsilon_cover
#print axioms native_nextEps_admitted_iff_row_one
#print axioms first_native_three_chain_host_iff_covers
end LogicUnity.CrossRepo.DotWilkenBridgeNativeCover
