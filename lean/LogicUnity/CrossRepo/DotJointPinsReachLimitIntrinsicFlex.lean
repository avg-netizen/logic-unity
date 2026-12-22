import LogicUnity.CrossRepo.DotJointPinsReachLimitFlexibleInput
import LogicUnity.CrossRepo.DotJointPinsReachLimitStampFrontier

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitIntrinsicFlex
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitFlexibleInput DotJointPinsReachLimitStampFrontier
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b c d k q t δ : Ω}

/-- Flexible short supports refute every fixed-origin stamp
at the site; the stamp abstraction is not automatically true
even when all earlier source-row tests are available. -/
theorem flexible_site_has_no_origin_stamp
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (B : a < t)
    (Earlier : EarlierSourceTests (o) d c t δ) (Ac : a < c)
    (Rows : ∀ z < a, ¬Step z → AnyMotion (o) d z → SourceRow (o) d z t δ)
    (K : a ⋖ k) (Cof : ∀ b, PinnedFrom d b a → LimitInputs b a)
    (Pin : PinnedFrom d b a) :
    ¬PinStamp b a k := by
  classical
  rintro ⟨F,L,Take⟩
  obtain ⟨v,w,f,va,_,_,_,Fa,_,Id,Pos⟩ :=
    flexible_input_cut hreg U M B Earlier Ac Rows K ⟨_,Pin⟩ Cof L
  exact va.not_ge ((Take (Finset.Subset.refl _) Pos (Id _ Pin.lt)).trans_eq Fa)

include hreg in
/-- Exact short-support frontier near a putative first obstruction.
With all earlier stamps, simultaneous failure at every proper origin
is equivalent to simultaneous non-step input cofinality. It cannot
be handled by strengthening the fixed-stamp obligation. -/
theorem all_stamps_fail_iff_all_inputs_cofinal
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (B : c ≤ t)
    (Earlier : EarlierSourceTests (o) d c t δ) (Ac : a < c)
    (Rows : ∀ z < a, ¬Step z → AnyMotion (o) d z → SourceRow (o) d z t δ)
    (K : a ⋖ k)
    (Old : ∀ w < a, ∀ b l, AnyMotion (o) d b → PinnedFrom d b w → w ⋖ l → PinStamp b w l) :
    (∀ b, PinnedFrom d b a → ¬PinStamp b a k) ↔
      ∀ b, PinnedFrom d b a → LimitInputs b a := by
  constructor
  · intro Fail b Pin
    have Mb := Pin.above hreg M
    exact first_bad_fixed_stamp_has_cofinal_inputs hreg U Earlier B Mb Ac Pin K (Fail _ Pin)
      (fun w l bw wa K' P => Old _ wa _ _ Mb ⟨Mb.choose_spec.1,bw,_,P⟩ K')
  · exact fun Cof _ Pin => flexible_site_has_no_origin_stamp hreg
      U M (Ac.trans_le B) Earlier Ac Rows K Cof Pin

#print axioms flexible_site_has_no_origin_stamp
#print axioms all_stamps_fail_iff_all_inputs_cofinal
end LogicUnity.CrossRepo.DotJointPinsReachLimitIntrinsicFlex
