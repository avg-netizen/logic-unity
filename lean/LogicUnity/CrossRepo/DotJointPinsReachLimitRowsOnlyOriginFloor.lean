import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyEscape
import LogicUnity.CrossRepo.DotJointPinsReachLimitAllOriginFloor
import LogicUnity.CrossRepo.DotJointPinsReachLimitGeneralRepair

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyOriginFloor
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitRows DotJointPinsReachLimitMark
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitMultiEscape DotJointPinsReachLimitPivot
open DotJointPinsReachLimitRowsOnlyEscape
open DotJointPinsReachLimitAllOriginFloor
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a d j q t δ : Ω} {n i : ℕ} {x y : ℕ → Ω}

theorem escape_from_first_unmarked_origin_from_rows (U : QuietObstruction q d t δ)
    (Act : AnyMotion (o) d j) (Rows : SourceRowsBefore (o) d j t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (H : ∃ a, PinnedFrom d a j ∧ ¬Marked (Response n x y E E) (y n) a a) :
    SourceEscape (o) d j n x y i := by
  classical
  obtain ⟨a,⟨P,N⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {a | PinnedFrom d a j ∧ ¬Marked (Response n x y E E) (y n) a a} H
  have Ma := P.above hreg Act
  obtain ⟨K,Pin,X⟩ := least_unmarked_exception_from_rows hreg U Ma P.cofinal (Rows P.lt Ma P.reach)
    (fun _ g M R => Rows (g.trans P.lt) M (reach_trans R P.reach)) e V s (reach_trans P.reach R) B M N
    (fun b A => of_not_not fun No => Min _ ⟨pinned_trans hreg A P,No⟩ A.lt)
  exact ⟨K,Pin.active hreg Ma X.motion.1,a,P.lt.le,⟨P.low,X.motion.1,_,Pin⟩,N⟩

#print axioms escape_from_first_unmarked_origin_from_rows
end LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyOriginFloor
