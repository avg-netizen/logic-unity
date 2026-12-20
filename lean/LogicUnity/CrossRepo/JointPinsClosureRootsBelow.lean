import LogicUnity.CrossRepo.JointPinsClosureInnerAvoid
import LogicUnity.CrossRepo.JointPinsClosureInnerBlock
import LogicUnity.CrossRepo.JointPinsClosureFiniteBelow

/-!
# Finite supports below each start outside earlier reaches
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

/-- Outside earlier intervals, require a base only at nonsuccessors. -/
def RootsBelow (q d a p c t δ b r u w v j : Ω) :=
  ∀ z, u < z → z < j → ¬Step z → FreeStart u z →
    MovingBase hreg q d a p c t δ b r u w v z

variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
variable (A : RootsBelow hreg q d a p c t δ b r u w v j)
include A

theorem RootsBelow.lower (h : k ≤ j) : RootsBelow hreg q d a p c t δ b r u w v k :=
  fun _ g v => A _ g (v.trans_le h)

include D in
theorem RootsBelow.lifts (V : j ≤ v) : EarlierLifts hreg d u j := by
  intro z g h M N
  exact (A _ g h N (D.free hreg M g (h.le.trans V))).roof

theorem RootsBelow.split (Q : NoCluster u j) (g : u < k) (h : k < j) (N : ¬Step k) :
    AnyMotion (o) d k ∨ ∃ z, InnerControl z k := by
  obtain ⟨z,b,Y,R⟩ := first_reaching g
  rcases (reach_le R).eq_or_lt with e|e
  · subst z
    exact .inl (A _ b h N Y).active
  have L := A _ b (e.trans h) (no_step_of_reach R e) Y
  exact .inr ⟨_,L.inner hreg e R (Q.sub b.le h.le)⟩

include D in
theorem RootsBelow.avoids (Q : NoCluster u j) : Avoids hreg d a p u w v j :=
  D.avoids_of_inner hreg fun _ => A.split hreg Q

include D in
theorem RootsBelow.blocks (Q : NoCluster u j) (Z : FreeStart u j) (V : j ≤ v)
    (g : u ≤ k) (h : k < j) : BlockBelow d u k j := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    rcases g.eq_or_lt with rfl|g
    · exact ⟨∅,by simp,fun _ _ _ _ _ _ => id⟩
    by_cases H : Step k
    · obtain ⟨_,Y⟩ := H
      exact (ih _ Y.lt (Y.le_of_lt g) (Y.lt.trans h)).next Y h
    obtain ⟨z,b,Y,R⟩ := first_reaching g
    have s := reach_le R
    have p' := s.trans_lt h
    have N := s.eq_or_lt.elim (fun e => e.symm ▸ H) (no_step_of_reach R)
    have L := A _ b p' N Y
    obtain ⟨l,F,B⟩ := L.last_reach hreg
    have U := (A.lower hreg p'.le).lifts hreg D (p'.le.trans V)
    exact (L.inner_block hreg U F B s (B.2 R) (Q.sub b.le h.le)).below (Z.before b p' B.1)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootsBelow.lifts
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootsBelow.split
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootsBelow.avoids
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootsBelow.blocks
