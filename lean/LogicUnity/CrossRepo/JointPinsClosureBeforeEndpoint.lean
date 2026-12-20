import LogicUnity.CrossRepo.JointPinsClosureBeforeSplit

/-!
# The endpoint alternatives at the first failure of closed control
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



variable (D : BeforeCap hreg q d a p c t δ b r u w v)
include D

theorem BeforeCap.open_actions : OpenActions a v := (D.closed hreg).open_actions D.age

theorem BeforeCap.nontrivial (N : ¬Passable ClosedActions d t δ) :
    w < v ∧ Reach u v := by
  have g := D.age.le.lt_of_ne (by
    intro e
    rcases D.upper.eq_or_lt with h|h
    · exact e.not_lt (D.at_end hreg h).1
    exact N ⟨_,_,(D.early hreg h).2,.inr (e ▸ D.closed hreg)⟩)
  exact ⟨g,((D.interval hreg).top hreg g).1⟩

omit D in
theorem MovingInterval.high_pair (D : MovingInterval hreg q d a p c t δ b r u w v) (H : v = t) (wide : w < v) (W : v ⋖ l) : ∃ x y, u < x ∧ HighPair a v l x y := by
  have G := D.stuck.moving
  unfold FixedBetween at G
  push Not at G
  obtain ⟨n,x,y,e,k,p,i,j,L,B,Z⟩ := G
  have T := D.end_passage hreg H wide
  have f := (e.shape.le _ j.le).lt_of_ne Z
  have Y := D.stuck.base.proper _ _ _ e p i j (D.stuck.limit.1.trans L).le B
  have h := (T.restart.upper.trans k).trans_le (e.shape.le _ le_rfl)
  have M := T.over e h p j
    (le_of_not_gt fun A => Z (D.quiet_end hreg H wide e h p j L.le (A.trans (D.start hreg)))) f Y
  have J := T.restart.fixed _ _ _ e p _ j (M.trans f).le Y h
  have P : FixThrough a n x y := by
    intro F low
    obtain ⟨f,H,R⟩ := J F low
    exact ⟨f,H,fun _ i t => R _ i (t.trans (D.start hreg).le)⟩
  have R := P.relative_motion e j ((D.start hreg).trans M) f
  have X := (H.le.trans_lt k).trans_le (e.shape.le _ le_rfl)
  obtain ⟨_,_,Y',A⟩ := D.crossing hreg R (B.trans_eq H.symm) X
  exact ⟨_,_,M,high_shorten R D.level A Y' X W⟩

theorem BeforeCap.high_pair (H : v = t) (W : v ⋖ l) : ∃ x y, u < x ∧ HighPair a v l x y :=
  (D.interval hreg).high_pair hreg H (D.at_end hreg H).1 W

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.open_actions
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.nontrivial
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.high_pair
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.high_pair
