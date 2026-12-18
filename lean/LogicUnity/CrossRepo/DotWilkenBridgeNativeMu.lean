import LogicUnity.CrossRepo.RelativeEdgeStopsPure
import LogicUnity.CrossRepo.DotWilkenBridgeArithmetic
import LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand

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

/-- Compare Wilken's notation argument to the native component's
index, not the actual ordinal of the minimum. The domain below
Wilken's oneInf is required separately, not inferred from A = C. -/
def PureMuBridge (R : Rows) : Prop :=
  ∀ α : O, α < A → α < infOp 1 → (ω : O)^α = α → muVal R α = muBase 1 α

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

theorem pureMuBridge_eps0 {R : Rows} (hR : presents (· ≤ 2) false R) :
    muVal R (ε_ (0:O)) = muBase 1 (ε_ (0:O)) :=
  (eps0_row2_calibration hR).1.trans (Wilken2021W28FirstEpsilonBand.mu_band 0 zero_le).symm

theorem nextEps_eps_succ (δ : O) : nextEps (ε_ δ) = ε_ (δ+1) := by
  apply le_antisymm
  · exact nextEps_le_of_lt_eps ((veblen_right_strictMono 1) (lt_add_one δ)) (omega0_opow_epsilon _)
  · have m : nextEps (ε_ δ) ∈ Set.range (veblen 1) := by
      rw [mem_range_veblen one_ne_zero]
      intro b hb
      have eb : b=0 := Order.lt_one_iff.mp hb
      subst b
      simpa [veblen_zero] using nextEps_isEps (ε_ δ)
    obtain ⟨ζ, eq⟩ := m
    change ε_ ζ = nextEps (ε_ δ) at eq
    symm at eq
    have lt : ε_ δ < ε_ ζ := eq ▸ lt_nextEps (ε_ δ)
    exact eq.symm ▸ (veblen_right_strictMono 1).monotone (Order.add_one_le_of_lt
      ((veblen_right_strictMono 1).lt_iff_lt.1 lt))

theorem finite_eps_lt_A {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    (ε_ (n:O) : O) < A := by
  induction n with
  | zero => simpa using (lt_canonicalAnswer_of_le_eps0 le_rfl)
  | succ n ih =>
    rw [Nat.cast_succ,← nextEps_eps_succ]
    exact HeightStopsExactKappaAlpha1Plus.nextEps_lt_A hR ih

theorem pureMuBridge_finite_eps {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    muVal R (ε_ (n:O)) = muBase 1 (ε_ (n:O)) := by
  cases n with
  | zero => simpa using pureMuBridge_eps0 hR
  | succ n =>
    have e : muVal R (ε_ ((n+1:ℕ):O)) = ω := by
      rw [Nat.cast_succ,← nextEps_eps_succ]
      exact pureMu_eq_omega_at_nextEps hR (finite_eps_lt_A hR n)
    exact e.trans (Wilken2021W28FirstEpsilonBand.mu_band _ (natCast_lt_omega0 _).le).symm

/-- The native and Wilken definitions agree on every ordinary
successor epsilon in the stated comparison domain. -/
theorem pureMuBridge_nextEps {R : Rows} (hR : presents (· ≤ 2) false R) {β : O}
    (aA : β < A) (aW : β < infOp 1) :
    muVal R (nextEps β) = muBase 1 (nextEps β) :=
  (pureMu_eq_omega_at_nextEps hR aA).trans
    (DotWilkenBridgeArithmetic.muBase_one_nextEps aW).symm

#print axioms pureMuBridge_nextEps
#print axioms pureMuBridge_finite_eps
#print axioms relLh_one_eq
#print axioms relNuSet_one_eq
#print axioms relMu_one_eq
#print axioms pureMu_eq_omega_at_nextEps
#print axioms pureMuBridge_eps0
end LogicUnity.CrossRepo.DotWilkenBridgeNativeMu
