import LogicUnity.CrossRepo.JointPinsClosureRootsBelow

/-!
# All nonsuccessor starts outside earlier reaches become moving inputs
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

theorem FreeStart.no_cluster (T : FreeStart u j) (g : u < j) : ¬ReachCofinal j j := by
  intro C'
  obtain ⟨_,p,h,R⟩ := C' _ g
  exact T _ p h R

variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

theorem RootsBelow.lift (A : RootsBelow hreg q d a p c t δ b r u w v j)
    (Q : NoCluster u j) (Z : FreeStart u j) (V : j ≤ v) (g : u < j) (N : ¬Step j) :
    LiftableRoof u j := by
  refine D.lift_avoiding hreg g V ?_ (A.avoids hreg D Q)
    (fun _ => A.blocks hreg D Q Z V) Z
  intro z h _
  by_contra! W
  exact N ⟨_,h,fun _ b c => c.not_ge (W _ b)⟩

theorem RootsBelow.base (A : RootsBelow hreg q d a p c t δ b r u w v j)
    (Q : NoCluster u j) (V : j ≤ v) (g : u < j) (N : ¬Step j) (M : AnyMotion (o) d j) :
    MovingBase hreg q d a p c t δ b r u w v j := by
  have Z := D.free hreg M g V
  exact ⟨⟨D,V,A.lift hreg D Q Z V g N,M,N⟩,A.avoids hreg D Q,
    fun _ b h => (A.blocks hreg D Q Z V b h).through⟩

theorem ShieldedWindow.roots (V : ActiveTo hreg d u v j)
    (Q : ∀ z, u < z → z < j → ¬ReachCofinal z z) :
    RootsBelow hreg q d a p c t δ b r u w v j := by
  intro z g h
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro N Z
    have A : RootsBelow hreg q d a p c t δ b r u w v z :=
      fun _ i s => ih _ s i (s.trans h)
    obtain ⟨y,p,t',_,M⟩ := V _ g.le h
    have K := p.le.trans t'
    have R := (D.reach hreg).lower (g.le.trans p.le) t'
    have Q' : NoCluster u z := fun _ i s => Q _ i (s.trans_lt h)
    exact A.base hreg D Q' K g N
      (((A.lift hreg D Q' Z K g N).terminal R p.le).pull_motion hreg
        p.le M (D.motion.1.trans g))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FreeStart.no_cluster
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootsBelow.lift
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootsBelow.base
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.roots
