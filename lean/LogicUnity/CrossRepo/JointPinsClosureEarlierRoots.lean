import LogicUnity.CrossRepo.JointPinsClosureRootStop
import LogicUnity.CrossRepo.JointPinsClosureInnerAvoid

/-!
# A finite test against displacement when only the requested output is known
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

def EarlierRoots (q d a p c t δ b r u w v j : Ω) :=
  ∀ z, u < z → z < j → ¬Step z → FreeStart u z →
    ControlledBase hreg q d a p c t δ b r u w v z

theorem FreeStart.minimal (Y : FreeStart u j) (R : Reach j k)
    (g : u < l) (V : Reach l k) : j ≤ l :=
  le_of_not_gt fun h => Y _ g h (V.lower h.le (reach_le R))

variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
variable (A : EarlierRoots hreg q d a p c t δ b r u w v j)
include A

theorem EarlierRoots.lower (h : k ≤ j) : EarlierRoots hreg q d a p c t δ b r u w v k :=
  fun _ g v => A _ g (v.trans_le h)

include D in
theorem EarlierRoots.lifts (V : j ≤ v) : EarlierLifts hreg d u j := by
  intro z g h M N
  exact (A _ g h N (D.free hreg M g (h.le.trans V))).roof

include D in
theorem EarlierRoots.stop (Z : FreeStart u j) (V : j ≤ v)
    (g : u ≤ k) (h : k < j) (s : j ≤ l) (N : j < l ∨ ¬Step j) :
    StopsAt hreg d a p u w k l := by
  classical
  have Triv (Y : FreeStart u k) : StopsAt hreg d a p u w k l := by
    refine ⟨∅,by simp,?_⟩
    intro a' F f _ P O X B _ U W m t R
    have b := (D.skips hreg P O X B U W (m.trans (h.le.trans V)) t).1
    exact Y _ b ((P.mono _ X _ U D.motion.1).trans_le m) R
  rcases g.eq_or_lt with rfl|g
  · exact Triv fun _ p m => (p.asymm m).elim
  obtain ⟨z,b,Y,R⟩ := first_reaching g
  rcases (reach_le R).eq_or_lt with rfl|m
  · exact Triv Y
  have L := A _ b (m.trans h) (no_step_of_reach R m) Y
  obtain ⟨y,G,T⟩ := L.top_reach hreg
  have B := Z.before b (m.trans h) T.1
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r',H⟩ := exists_covBy_of_noMaxOrder y
  have K := le_of_not_gt (H.2 B)
  exact L.stop hreg R (fun _ => Y.minimal R) T G H (K.trans (V.trans (D.upper hreg)))
    (N.elim (fun x => K.trans_lt x)
      (fun n => (K.lt_of_ne fun e => n ⟨_,e ▸ H⟩).trans_le s))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FreeStart.minimal
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierRoots.lower
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierRoots.lifts
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierRoots.stop
