import LogicUnity.CrossRepo.JointPinsClosurePinBuild

/-!
# The endpoint induction below a first blocked path step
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
open JointPinsClosureClusterSite (EarlierEnds)

theorem EarlierEnds.pin_nodes (N : EarlierEnds (o) d j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (B : j ≤ t) : EarlierPinTests (o) d j t δ := by
  intro v K
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro W u L A
    have N' : EarlierEnds (o) d v := fun _ h => N _ (h.trans K)
    have X : EarlierPinTests (o) d v t δ := fun _ h => ih _ h (h.trans K)
    have T : PinWindow (o) d u v t δ := ⟨L,A,K.le.trans B,N',X⟩
    exact T.finish hreg U J W

theorem EarlierEnds.pin_window (N : EarlierEnds (o) d j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (B : j ≤ t) (A : ReachParent p j) (L : ChainActive (o) d p) :
    PinWindow (o) d p j t δ := ⟨L,A,B,N,EarlierEnds.pin_nodes hreg N U J B⟩

theorem PinWindow.high (U : QuietObstruction q d t δ) (D : PinWindow (o) d p j t δ)
    (J : LeastObstructionBound δ) (R : Reach p t)
    (e : E n x y) (h : t < x n) (v : y n < δ) (s : i < n)
    (g : q < x i) (m : x i < y i) (b : y i ≤ t) : j ≤ x i := by
  have X := D.active.quiet hreg U (reach_le R)
  have H := U.minimal.above_quiet hreg U.base e h v s g m b X R
  have Y := (U.minimal.local_lower hreg U.base e h v s g m b).1
  have W := h.trans_le (e.shape.le _ le_rfl)
  have A := D.active.low.trans H.le
  have L := ((U.limit.reach hreg U.lt.le).2.lower A (m.le.trans b))
  have M := (row_system hreg e s ((botElem_le hreg _).trans_lt U.limit.1) L).interior
    hreg (U.limit.rigid hreg U.lt U.base.bound) Y W
  obtain ⟨P,_⟩ := (D.parent_row hreg U e v s (H.trans m).le b
    (R.lower (H.trans m).le b) M).resolve_right (by
      intro X
      have E := b.eq_or_lt.resolve_right fun r => X.step.2 r W
      exact Y.ne E)
  have Z := D.bound.trans_lt W
  exact le_of_not_gt fun k => m.ne ((D.before hreg U J).fixed hreg U e v Z.le
    (.inl Z) s D.active.low H.le k D.bound M P)

theorem PinWindow.strict (U : QuietObstruction q d t δ)
    (D : PinWindow (o) d p j t δ) (J : LeastObstructionBound δ)
    (R : Reach p t) : j < t := by
  obtain ⟨_,_,_,_,e,h,v,s,g,m,b⟩ := QuietObstruction.high_witness U
  exact (D.high hreg U J R e h v s (U.limit.1.trans g) m b).trans_lt (m.trans_le b)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierEnds.pin_nodes
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierEnds.pin_window
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PinWindow.strict
