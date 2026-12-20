import LogicUnity.CrossRepo.JointPinsClosureFrontier

/-!
# Location of a parameter failure above a quiet cut

Any failed parameter before the next level lies at or beyond a
point whose reach contains every finite successor. Below that
point the jointly tested endpoints are cofinal and all parameters
are fixed.
-/
namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsFiniteGapRigidity
open JointPinsSlideOneMarkAndMotionBridge (reachMaxE reachMaxE_isGreatest)

theorem failure_after_cut (D : NoCross q) (Q : Quiet q S)
    (V : FixedParam S q) (g : q < a) (U : EndAt q t) (v : a ≤ t)
    (B : ¬FixedParam S a) :
    ∃ d, Frontier q d t ∧ d ≤ a ∧
      (∀ z < d, FixedParam S z) ∧
      (∀ n z, IterSucc n d z → z < reachMaxE hreg d ∧ Reach d z) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have k := g.trans_le v
  have L := (cut_cases hreg D).resolve_left
    (fun h => k.not_ge (U.2.2 _ h le_rfl))
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder q
  obtain ⟨nz,T⟩ := start_of_quiet hreg L Q w U k
  have J (b) (l : q < b) (j : b ≤ t) (Y : AllTests q b) :=
    T.fixed_tested hreg L Q nz V Y l j
  obtain ⟨d,H⟩ := frontier_exists hreg k (fun h => B ((J t k le_rfl h).mono_left v))
  have Z (z) (u : z < d) : FixedParam S z := by
    obtain ⟨b,m,l,h,A⟩ := H.net z u
    exact (J b h (l.le.trans H.high) A).mono_left m.le
  refine ⟨d,H,le_of_not_gt (fun h => B (Z _ h)),Z,?_⟩
  intro n z I
  have m := H.long hreg T L Q nz I
  have W := reachMaxE_isGreatest hreg (H.high.trans_lt (U.below hreg))
  exact ⟨m,Reach.lower W.1 (iterSucc_le I) m.le⟩

theorem no_long_inside (D : NoCross q) (Q : Quiet q S)
    (V : FixedParam S q) (g : q < a) (U : EndAt q t) (v : a ≤ t)
    (B : ∀ d, q < d → d ≤ a → ∃ n z, IterSucc n d z ∧ ¬ Reach d z) :
    FixedParam S a := by
  by_contra h
  obtain ⟨d,F,j,_,A⟩ := failure_after_cut hreg D Q V g U v h
  obtain ⟨n,z,I,N⟩ := B _ F.low j
  exact N (A n z I).2

theorem quiet_gap (gap : S < C) (D : NoCross q) (Q : Quiet q S)
    (g : q < leastFailParam hreg gap) (U : EndAt q t)
    (v : leastFailParam hreg gap ≤ t) :
    ∃ d, Frontier q d t ∧ d ≤ leastFailParam hreg gap ∧
      ∀ n z, IterSucc n d z → z < reachMaxE hreg d ∧ Reach d z := by
  obtain ⟨d,H,k,_,R⟩ := failure_after_cut hreg D Q
    (fixedParam_of_lt_leastFailParam hreg gap g) g U v
    (leastFailParam_not_fixedParam hreg gap)
  exact ⟨d,H,k,R⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.failure_after_cut
#print axioms LogicUnity.CrossRepo.JointPinsClosure.no_long_inside
#print axioms LogicUnity.CrossRepo.JointPinsClosure.quiet_gap
