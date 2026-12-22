import LogicUnity.CrossRepo.DotJointPinsReachLimitStopFrontier

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitNormalizeStop
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlain DotJointPinsReachLimitPlainTail DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOriginReset
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ l s : Ω} {F : Finset Ω} {f : Ω → Ω}

/-- Once a rising image of d has an actual source row, d can be put
back without requiring an additional point to cross the landing cut. -/
theorem normalize_stop_base (U : QuietObstruction q d t δ)
    (Top : Reach d l) (T : l ≤ t) (P : PosCopy s d F f)
    (O : o ∈ F) (D : d ∈ F) (L : ∀ z ∈ F, z ≤ l) (V : ∀ z ∈ F, f z ≤ l)
    (M : AnyMotion (o) d (f d)) (R : SourceRow (o) d (f d) t δ) :
    PosCopy s d F (restoreThrough d f) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Rise : d < f d := M.choose_spec.1
  have No : ¬AnyMotion (o) d d := fun e => lt_irrefl _ e.choose_spec.1
  have J := (RowGuard.base U).restrict le_rfl Top (T.trans_lt U.base.bound) T (.inl rfl)
    No
  obtain ⟨c,Cc⟩ := exists_covBy_of_noMaxOrder l
  have Fix := J.fix_below hreg U T c (fun _ L => Cc.le_of_lt L)
  refine ⟨restore_order P.mono D Rise.le,fun _ _ p => if_pos p.le,?_,?_⟩
  · intro z m
    rcases le_or_gt z d with E|E
    · exact (show restoreThrough d f z = z from if_pos E).trans_lt
        (E.trans_lt (Rise.trans (P.bound _ D)))
    exact (show restoreThrough d f z = f z from if_neg E.not_ge).trans_lt (P.bound _ m)
  intro n x y e m
  have V' := (m _ le_rfl).2
  exact keep_at_plain_root hreg U J T e m P O D D D Rise.le
    M R (L _ V') (V _ V') ((L _ V').trans_lt Cc.lt) Fix

#print axioms normalize_stop_base
end LogicUnity.CrossRepo.DotJointPinsReachLimitNormalizeStop
