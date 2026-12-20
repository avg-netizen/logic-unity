import LogicUnity.CrossRepo.JointPinsClosureNoCluster

/-!
# A cofinal set of reach predecessors forces a further step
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

theorem ReachCofinal.recurrent (H : ReachCofinal j j) (g : u < j) : Recurrent j := by
  classical
  intro F low
  let B := insert u F
  have I : B.Nonempty := Finset.insert_nonempty _ _
  have Q : B.max' I < j := (Finset.mem_insert.mp (B.max'_mem I)).elim
    (fun e => e.trans_lt g) (low _)
  obtain ⟨x',b,h,R⟩ := H _ Q
  have T (z) (m : z ∈ F) := (B.le_max' _ (Finset.mem_insert_of_mem m)).trans_lt b
  refine ⟨x',h,T,?_⟩
  rintro n x y ⟨e,X,Y,A,i,s,_⟩
  exact shorten_terminal e (Nat.zero_lt_of_lt s) (Y.symm ▸ R)
    (h.le.trans_eq X.symm) (fun _ r => T _ (A _ r).2) le_rfl le_rfl (h.le.trans_eq Y.symm)

theorem ReachCofinal.advance (H : ReachCofinal j j) (g : u < j) (Y : j ⋖ k) :
    Reach j k := (next_iff Y).mpr (H.recurrent g)

include hreg in
theorem ReachCofinal.below_max (H : ReachCofinal j j) (g : u < j)
    (R : Reach u j) (T : IsGreatest {z | Reach u z} l) : j < l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,Y⟩ := exists_covBy_of_noMaxOrder j
  exact Y.lt.trans_le (T.2 (reach_trans R (H.advance g Y)))

theorem ReachCofinal.not_free (H : ReachCofinal j j) (g : u < j) : ¬FreeStart u j :=
  fun Z => Z.no_cluster g H

theorem ShieldedWindow.cluster_lt (D : ShieldedWindow hreg q d a p c t δ b r u w v)
    (H : ReachCofinal j j) (g : u < j) (V : j ≤ v) : j < v := by
  obtain ⟨_,h,k,_⟩ := H _ g
  have W := ((le_of_not_gt (D.step.2 h)).trans_lt k).trans_le V
  exact H.below_max hreg g ((D.reach hreg).lower g.le V) (D.top hreg W)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ReachCofinal.recurrent
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ReachCofinal.advance
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ReachCofinal.below_max
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.cluster_lt
