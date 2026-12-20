import LogicUnity.CrossRepo.JointPinsClosureIsolatedLaw

/-!
# A limit of reach predecessors in the sliding interval

A successor failure whose predecessor reaches a least top forces
a point in the interval, possibly its left endpoint, with a
cofinal family of strictly earlier reach predecessors. In the
bounded case, one common roof inside the interval works.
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


open JointPinsSuccInsertInduction (leastTrap canSlideUp_stageOne_leastFailParam
  reach_iff_at_leastTrap)
open JointPinsLeastTrapAndHardRowStructure (intervalAt_stageOne_of_succ_leastFailParam)

def ReachCofinal (a b : Ω) := ∀ z < a, ∃ v, z < v ∧ v < a ∧ Reach v b

theorem accumulation (B : (Between q t).Infinite) :
    ∃ h, q < h ∧ h ≤ t ∧ ReachCofinal h t ∧
      ∀ z < h, (Between q t ∩ Set.Iio z).Finite := by
  classical
  let A (h : Ω) := Between q t ∩ Set.Iio h
  have T : (A t).Infinite := B.mono fun _ m => ⟨m,m.2.1⟩
  obtain ⟨h,H,K⟩ := (@wellFounded_lt Ω _ _).has_min {v | (A v).Infinite} ⟨t,T⟩
  have D : (A h).Infinite := H
  obtain ⟨v,M,r⟩ := D.nonempty
  have L (z) (d : z < h) : (A z).Finite := Classical.byContradiction fun j => K _ j d
  refine ⟨h,M.1.trans r,le_of_not_gt (K _ T),?_,L⟩
  intro z d
  by_contra! g
  refine D ((L _ d).insert z |>.subset ?_)
  intro r k
  have u : r ≤ z := le_of_not_gt fun l => g r l k.2 k.1.2.2
  exact u.eq_or_lt.elim (fun e => Or.inl e) (fun l => Or.inr ⟨k.1,l⟩)

include hreg in
theorem ReachCofinal.closed (H : ReachCofinal a b) (l : q < a) (u : a ≤ b) :
    Reach a b := by
  refine reach_of_ages hreg ((botElem_le hreg _).trans_lt l) u ?_
  intro z d
  obtain ⟨v,m,k,R⟩ := H z d
  exact JointPinsLaneThresholds.E1_of_reach m k.le u R

theorem successor_cofinal (gap : S < C) (w : q ⋖ leastFailParam hreg gap)
    (U : q < t) (L : Level t) (R : Reach q t) :
    ReachCofinal q t ∨
    ∃ h r, q < h ∧ h ≤ r ∧ r < leastTrap (leastFailParam_lt_stageOne hreg gap).le ∧
      ReachCofinal h r ∧ Reach h r ∧ Reach q r := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_cases Z : ReachCofinal q q
  · left
    intro z d
    obtain ⟨v,j,k,M⟩ := Z z d
    exact ⟨v,j,k,E.comp M R⟩
  unfold ReachCofinal at Z
  push Not at Z
  obtain ⟨a,d,J⟩ := Z
  have D := bounded_floor_test hreg w (predecessor_rigid hreg gap w) d (by
    intro v m
    exact le_of_not_gt fun u => J _ u m.1 m.2)
  obtain ⟨r,qr,rd,A⟩ := successor_infinite_nested hreg gap w D U L R
  obtain ⟨h,u,k,N,_⟩ := accumulation A
  have ps := (leastFailParam_lt_stageOne hreg gap).le
  have g := canSlideUp_stageOne_leastFailParam hreg gap ((lowerPin_of_covBy w).below (S))
  have V : Reach q (leastTrap ps) := (reach_iff_at_leastTrap ps g w.lt).mp
    (R.lower w.le (le_of_not_gt (w.2 U)))
  exact .inr ⟨h,r,u,k,rd,N,N.closed hreg u k,V.lower qr.le rd.le⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.accumulation
#print axioms LogicUnity.CrossRepo.JointPinsClosure.successor_cofinal
