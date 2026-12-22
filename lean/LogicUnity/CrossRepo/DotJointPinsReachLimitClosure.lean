import LogicUnity.CrossRepo.DotJointPinsReachLimitSource

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitClosure
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d q t δ c j p : Ω}

/-- Close a single pin family using the earlier child proof, without
requiring that all other pin families are disjoint. -/
theorem pin_family_closed (U : QuietObstruction q d t δ)
    (D : EarlierSourceTests (o) d j t δ) (B : j ≤ t)
    (M : AnyMotion (o) d b) (T : InputLimit b c) (C : c < j) :
    PinnedFrom d b c := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,W⟩ := exists_covBy_of_noMaxOrder c
  have L := U.limit.flat (C.le.trans B) U.base.bound (D.quiet hreg U B T M C)
  have g := M.choose_spec.1
  exact ⟨g,T.lt,_,T.pin (fun _ _ _ e X Y _ i a => L _ _ _ e X Y _ i (g.le.trans a)) W⟩

theorem pin_family_last (U : QuietObstruction q d t δ)
    (D : EarlierSourceTests (o) d j t δ) (B : j ≤ t)
    (M : AnyMotion (o) d b) (C : c ≤ j) (N : ¬InputLimit b c) :
    LastAt b c := by
  by_contra Z
  obtain ⟨u,h,T,Y⟩ := input_limit_top Z
  have k := h.lt_of_ne fun e => N (e ▸ T)
  have V := pin_family_closed hreg U D B M T (k.trans_le C)
  exact lt_irrefl _ (Y _ _ T.lt k V.pin.choose_spec)

theorem pin_family_last_succ (U : QuietObstruction q d t δ)
    (D : EarlierSourceTests (o) d j t δ) (B : j ≤ t)
    (M : AnyMotion (o) d b) (K : p ⋖ c) (C : c ≤ j) :
    LastAt b c :=
  pin_family_last hreg U D B M C (fun T => T.no_step ⟨_,K⟩)

theorem pin_family_last_plain (U : QuietObstruction q d t δ)
    (D : EarlierSourceTests (o) d j t δ) (B : j ≤ t)
    (M : AnyMotion (o) d b) (C : c < j) (N : ¬IncomingPin d c) :
    LastAt b c :=
  pin_family_last hreg U D B M C.le (fun T => N ⟨_,pin_family_closed hreg U D B M T C⟩)

#print axioms pin_family_closed
#print axioms pin_family_last_succ
#print axioms pin_family_last_plain

end LogicUnity.CrossRepo.DotJointPinsReachLimitClosure

