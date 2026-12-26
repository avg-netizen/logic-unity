-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenBridgeNativeMu; 53 of 135 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus
import LogicUnity.CrossRepo.NativeMuFirstLevelDischarge
import LogicUnity.CrossRepo.RelativeEdgeStopsMu
import LogicUnity.CrossRepo.RelativeEdgeStopsPure

/-! # DotWilkenBridgeNativeMu

4 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeMu:
`pureMu_eq_omega_at_nextEps`.
-/

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeMu

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open Alexander313.Carlson (coreBound)

open DotAnswerCoreWall (O A rel1 rel2 admissible_epsilon)

open RnCarlson2016Part1Sec2 (AddIndec)

open RnKappaRecursion RelativeKappaWallRecurrence RelativeEdgeStops

open RelativeRowTwoSkeleton RelativeRowTwoLaws

open RnCarlsonRow2Recurrence

open HeightStopsTerminalCaps

open NativeMuFirstLevel (nextEps_spec)

open RelativeChartHypBounded

open Wilken2021

theorem relLh_one_eq {R : Rows} (hR : presents (· ≤ 2) false R) {α : O} (aA : α < A) :
    relLh 1 (relKappa 1 α) = lhVal α := by
  apply le_antisymm _ (lhVal_le_relLh_one hR aA)
  have As := HeightStopsKappaOrbits.answer_isSuccLimit.add_one_lt aA
  have bdd := boundedReach_one hR aA
  have bd := relLh_lt_relKappa_of_lt zero_lt_one ⟨_, isKappaIndex_one hR As⟩ (lt_add_one α)
  rw [relKappa_one_eq hR As] at bd
  have W := (relLh_spec zero_lt_one bdd).1
  have W' : rel1 1 (kappaVal R α) (relLh 1 (relKappa 1 α)) := by
    rw [← relKappa_one_eq hR aA]
    exact W
  exact (kappaVal_spec hR aA).2.1.2
    ((DotWilkenHeightPure.native_pure hR (by decide) le_rfl
      (kappaVal_lt_coreBound hR aA) (bd.trans (kappaVal_lt_coreBound hR As))).1.1 W')

theorem relNuSet_one_eq {R : Rows} (hR : presents (· ≤ 2) false R) {α : O} (aA : α < A) :
    RelNuSet 1 (relKappa 1 α) (relLh 1 (relKappa 1 α)) = NuSet R α := by
  rw [relLh_one_eq hR aA, relKappa_one_eq hR aA]
  ext v
  constructor
  · intro ⟨W, D, M⟩
    refine ⟨W,D,?_⟩
    intro u uv r
    have vc := W.2.trans_lt (lhVal_lt_coreBound aA)
    exact M u uv ((DotWilkenHeightPure.native_pure hR (by decide) (by decide)
      (uv.trans vc) vc).2.2 r)
  · intro ⟨W,D,M⟩
    refine ⟨W,D,?_⟩
    intro u uv r
    have vc := W.2.trans_lt (lhVal_lt_coreBound aA)
    exact M u uv ((DotWilkenHeightPure.native_pure hR (by decide) (by decide)
      (uv.trans vc) vc).2.1 r)

theorem relMu_one_eq {R : Rows} (hR : presents (· ≤ 2) false R) {α : O} (aA : α < A) :
    relMuVal 1 (relKappa 1 α) (relLh 1 (relKappa 1 α)) = muVal R α := by
  have eq := relNuSet_one_eq hR aA
  apply Ordinal.lift_inj.{1,0}.1
  let T (Z : Set O) := Ordinal.type ((· < ·) :
    {v : O // v ∈ Z ∧ v < sSup Z} → {v : O // v ∈ Z ∧ v < sSup Z} → Prop)
  have spec (Z : Set O) (H : ∃ a : O, Ordinal.lift.{1,0} a = T Z) :
      Ordinal.lift.{1,0} (Classical.choose H) = T Z :=
    Classical.choose_spec H
  exact (spec _ _).trans ((congrArg T eq).trans (spec _ _).symm)

theorem pureMu_eq_omega_at_nextEps {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (aA : α < A) : muVal R (nextEps α) = ω := by
  have iA := HeightStopsExactKappaAlpha1Plus.nextEps_lt_A hR aA
  have ep := nextEps_isEps α
  have top : ∀ η < nextEps α, (1 : O)*(ω:O)^η=η → η≤α := by
    intro η ηi ex
    rw [one_mul] at ex
    exact le_of_not_gt fun z => (nextEps_spec α).2.2 η z ηi ex
  have upper := mu_le_omega addIndec_one (admissible_epsilon ep).1 ep
    (boundedExceptions_one hR iA) (lt_nextEps α) top
  rw [relMu_one_eq hR iA] at upper
  exact le_antisymm upper (omega0_le_muVal hR iA ep)

end LogicUnity.CrossRepo.DotWilkenBridgeNativeMu
