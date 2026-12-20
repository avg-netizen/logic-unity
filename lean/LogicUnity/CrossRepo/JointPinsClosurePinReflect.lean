import LogicUnity.CrossRepo.JointPinsClosurePinPassage

/-!
# Reflecting a first violation into earlier endpoint pins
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

/-- A first violation of the direct pin bound. The witness l may
initially be any reached point above the roof k. -/
structure EarlyPin (z d j w k l : Ω) : Prop where
  ends : EarlierEnds z d j
  moves : AnyMotion z d j
  lt : j < w
  pin : DirectPin j w k
  reaches : Reach j l
  high : k < l

theorem EarlyPin.up (H : EarlyPin z' d j w k l) : w < k :=
  H.pin.shape.right 0 1 (by decide) le_rfl

theorem EarlyPin.more (H : EarlyPin z' d j w k l) (R : Reach j v) (Y : k < v) :
    EarlyPin z' d j w k v := ⟨H.ends,H.moves,H.lt,H.pin,R,Y⟩

variable (U : QuietObstruction q d t δ) (H : EarlyPin (botElem hreg) d j w k l) (B : j ≤ t)
include hreg U H B

theorem EarlyPin.bound : l ≤ t :=
  U.base.top.2 (reach_trans (Reach.lower U.base.top.1
    (U.limit.1.trans H.moves.choose_spec.1).le B) H.reaches)

/-- Reflection can include any prescribed finite support below l.
The new start is moving and hence satisfies the endpoint bound. -/
theorem EarlyPin.reflect (L : ∀ v ∈ F, v < l) :
    ∃ G f, F ⊆ G ∧ j ∈ G ∧ w ∈ G ∧ k ∈ G ∧ PosCopy j j G f ∧
      AnyMotion (o) d (f j) ∧ EndPin (f j) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have g := H.moves.choose_spec.1
  obtain ⟨a,W⟩ := exists_covBy_of_noMaxOrder j
  have b := le_of_not_gt (W.2 H.lt)
  have y := H.up.trans H.high
  have A := QuietObstruction.direct hreg U (H.moves.choose_spec.trim W)
    (b.trans (y.le.trans (H.bound hreg U B)))
  let G := {d,j,a,w,k} ∪ F
  obtain ⟨f,P⟩ := H.reaches.respond G (by
    intro v r
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at r
    rcases r with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [g.trans (H.lt.trans y),H.lt.trans y,b.trans_lt y,y,H.high,L _ m])
  have D : d ∈ G := by simp [G]
  have Y : j ∈ G := by simp [G]
  have Q : PosCopy j j G f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have X := A.map Q D Y (by simp [G])
  have m := P.mono _ D _ Y g
  rw [Q.fix _ D g] at X m
  have Y' : AnyMotion (o) d (f j) :=
    ⟨_,X.motion ((botElem_le hreg _).trans_lt U.limit.1) m⟩
  exact ⟨G,f,Finset.subset_union_right,Y,by simp [G],by simp [G],Q,Y',
    H.ends _ (Q.bound _ Y) Y'⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlyPin.bound
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlyPin.reflect
