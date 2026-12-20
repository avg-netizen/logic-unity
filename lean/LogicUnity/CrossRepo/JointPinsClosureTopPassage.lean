import LogicUnity.CrossRepo.JointPinsClosureTopRoot

/-!
# Exactly two intermediate starts and an immediate restart at the third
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
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
variable (D : TopRoot hreg q d a p t δ b r u w j k)
include D

theorem TopRoot.last_step : j ⋖ k := D.stuck.immediate hreg D.end_motion

theorem TopRoot.must_reach (V : y n < δ) (z) (h : z < y n) (g : j ≤ z) :
    Reach j z := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s',S'⟩ := exists_covBy_of_noMaxOrder t
  exact D.covers.lower g (S'.le_of_lt
    (h.trans_le (((finite_end_bound hreg D.stuck D.least).2 _ S').le_of_lt V)))

theorem TopRoot.quiet_low (e : E n x y) (K : k < y n) (V : y n < δ)
    (s : i < n) (X : d ≤ x i) (Y : x i < j) : x i = y i :=
  (MovingPoint.guard_low hreg D.toMovingPoint D.earlier (D.last_step hreg) e K V
    (D.must_reach hreg V) s (X.trans (e.shape.le _ s.le))).2 Y

theorem TopRoot.clear_last (h : l < j) : ¬Age u l j := by
  intro A
  obtain ⟨_,p,g,B,_⟩ := D.earlier.cover hreg D.toShieldedWindow D.roof.zero
    D.within A.lo.le h
  exact p.not_ge ((B.level D.motion.1 (A.lo.le.trans g)).blocks A g)

theorem TopRoot.passage : Passage u j k t δ := by
  have T := D.restart_top hreg (D.last_step hreg) D.room D.covers
  refine ⟨D.roof.lt.le,T,?_,?_⟩
  · exact fun _ z h R => D.roof.zero _ z h (R.lower h.le T.lt.le)
  exact fun _ _ _ e K V _ s X => D.quiet_low hreg e K V s (D.motion.1.le.trans X)

theorem TopRoot.starts (L : d < l) (H : l < j) (T : Reach l t) : l = a ∨ l = u := by
  have Y := (D.last_step hreg).lt.trans D.room
  rcases lt_trichotomy l u with z|z|z
  · left
    rcases lt_trichotomy l a with m|m|m
    · exact ((JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg D.band.first D.stuck).zero
        _ L m (T.lower m.le D.band.first.bound.le)).elim
    · exact m
    exact (D.no_age hreg z ((T.lower z.le (D.roof.lt.trans Y).le).param m)).elim
  · exact .inr z
  exact ((D.passage hreg).gap _ z H T).elim

open JointPinsClosureOverlapWide

theorem TopRoot.next_double : WideDoublePassage a j k t δ := by
  refine ⟨(D.start hreg).le.trans D.roof.lt.le,(D.passage hreg).restart,?_,?_⟩
  · intro z g p R
    obtain rfl := (D.starts hreg (D.first.1.trans g) p R).resolve_left g.ne'
    exact ⟨D.passage hreg,fun _ => D.clear_last hreg⟩
  exact fun _ _ _ e K V _ s X => D.quiet_low hreg e K V s (D.first.1.le.trans X)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TopRoot.last_step
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TopRoot.must_reach
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TopRoot.quiet_low
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TopRoot.clear_last
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TopRoot.passage
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TopRoot.starts
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TopRoot.next_double
