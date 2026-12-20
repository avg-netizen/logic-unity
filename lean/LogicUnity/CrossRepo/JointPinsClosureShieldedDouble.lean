import LogicUnity.CrossRepo.JointPinsClosureShieldedPair
import LogicUnity.CrossRepo.JointPinsClosureOverlapWide

/-!
# The first failure of an immediate double passage has a longer double passage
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}

open JointPinsClosureOverlapWide (WideDoublePassage WideDoubled)

theorem ShieldedExit.wide_double {edge : Ω}
    (D : ShieldedExit hreg q d a p c t δ b r u w t u' w' edge) :
    WideDoublePassage d u w' t δ := by
  have P := D.end_passage hreg rfl
  refine ⟨D.motion.1.le,P.restart,?_,fun _ _ _ e h v _ j =>
    D.quiet_end hreg rfl e h v j⟩
  intro z g h R
  obtain rfl := D.end_gap hreg rfl g h R
  exact ⟨P,fun _ j => D.no_age hreg j⟩

theorem ShieldedExit.same_double (D : ShieldedExit hreg q d a p c t δ b r u w t u w) :
    Doubled d t δ := by
  have P := D.wide_double hreg
  refine ⟨u,w,P.le,P.restart,?_,P.quiet⟩
  intro z g h R
  have H := P.middle _ g h R
  exact ⟨H.1,D.step,H.2⟩

theorem ProperBand.paired_top (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorDoubles q d t δ)
    (N : ¬Doubled d t δ) :
    c = t ∧ ∃ b r u w u' w', ShieldedExit hreg q d a p c t δ b r u w t u' w' ∧
      Overlap hreg q d a p c t δ u w u' w' := by
  have Z : SpacedInputs hreg d a c := B.spaced hreg U M K
  obtain ⟨b,r,u,w,v,D,A⟩ := B.greatest_window hreg U M J (Z.unique hreg M.1) (fun H => N (.of_passable H))
  have H {i j} (V : ShieldedExit hreg q d a p c t δ b r u w v i j) : v = t := by
    refine (V.upper hreg).eq_or_lt.resolve_right ?_
    intro l
    obtain ⟨_,_,_,R,_⟩ := V.early hreg l A
    exact N ⟨_,_,R.double⟩
  rcases D.exit hreg K with T|⟨u',w',T,O'⟩
  · obtain rfl := H T
    exact (N (T.same_double hreg)).elim
  obtain rfl := H T
  exact ⟨le_antisymm B.high T.inside,_,_,_,_,_,_,T,O'⟩

include hreg in
theorem QuietObstruction.wide_of_prior (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (K : PriorDoubles q d t δ) : WideDoubled d t δ := by
  by_cases N : Doubled d t δ
  · exact JointPinsClosureOverlapWide.wideDoubled_of_double N
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨_,_,_,_,_,_,_,T,_⟩ := B.paired_top hreg U M J K N
  exact ⟨_,_,T.wide_double hreg⟩

theorem paired_top_in_gap (gap : S < C) :
    ∃ q d a p t δ b r u w u' w', δ ≤ S ∧ LeastObstructionBound δ ∧ ¬Doubled d t δ ∧
      ShieldedExit hreg q d a p t t δ b r u w t u' w' ∧
      Overlap hreg q d a p t t δ u w u' w' ∧
      IsGreatest {z | Reach u z} t ∧ w' < t ∧
      TopPassage d a u w' t δ ∧ WideDoublePassage d u w' t δ := by
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base,fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_,_,_,_,e,s,v,j,g,l,u⟩ := X.witness
  obtain ⟨d,U,_,K,N⟩ := V.minimal.first_undoubled hreg V.base e s v j g l u
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨rfl,_,_,_,_,_,_,T,O'⟩ := B.paired_top hreg U M J K N
  have R := T.wide_double hreg
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,J,N,T,O',R.restart.top,R.restart.upper,
    T.top_passage hreg rfl,R⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.wide_double
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.same_double
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.paired_top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.QuietObstruction.wide_of_prior
#print axioms LogicUnity.CrossRepo.JointPinsClosure.paired_top_in_gap
