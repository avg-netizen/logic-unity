import LogicUnity.CrossRepo.JointPinsClosurePinShortWindow

/-!
# A single pinned input under an inner moving start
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
variable (U : QuietObstruction q d t δ) (D : GuardLimit d j t δ)
variable (T : ClusterTests d p j c) (M : AnyMotion (botElem hreg) d j)
include U D T M hreg

/-- For an inner parent j with a single pinned input v, fix the
lower bounds at j and its reach maximum. An image strictly between
j and v would reach v, contrary to the parent relation. -/
theorem ClusterTests.single_child (E : SinglePin j) (P' : DirectPin j v k)
    (h : j < v) (K : v ⋖ k) : AnchoredBefore d p v c := by
  classical
  have X (z) (R : Reach j z) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans D.low).le D.bound) R)
  obtain ⟨l,V⟩ := bounded_reach_top X
  have A := E.parent hreg P' h
  have L := T.low V.1
  have B := V.2 (D.direct_reach hreg U M P' h K)
  obtain ⟨a,W,G,N,Y⟩ := T.unrestricted hreg U D M
  obtain ⟨z,R,H,Q,Z⟩ := T.last hreg U D M V
  let F' := {j,v,k,l} ∪ (G ∪ H)
  apply ClusterBound.anchor _ (K.lt.trans (B.trans_lt L))
  refine ⟨F',?_,?_⟩
  · intro x i
    simp only [F',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with (rfl|rfl|rfl|rfl)|i|i
    exacts [h.trans (K.lt.trans (B.trans_lt L)),K.lt.trans (B.trans_lt L),
      B.trans_lt L,L,(N _ i).trans_lt W,(Q _ i).trans_lt R]
  intro F s f I P fd fp
  apply le_of_not_gt
  intro fv
  have J : j ∈ F := I (by simp [F'])
  have Y' : v ∈ F := I (by simp [F'])
  have L' : l ∈ F := I (by simp [F'])
  have fj := Y (fun _ i => I (by simp [F',i])) P fd fp
  have fl := Z (fun _ i => I (by simp [F',i])) P fd fp
  have g := P.mono _ J _ Y' h
  have Q' : Reach (f j) (f l) := P.keep _ _ _ (show Reach j l from V.1)
    (fun _ _ => ⟨J,L'⟩)
  have T' := P'.map P J Y' (I (by simp [F']))
  rcases fj.eq_or_lt with e|r
  · rw [← e] at T' g
    exact fv.ne (E T' g P' h)
  exact A.gap _ r (g.trans fv) (Q'.lower (g.trans fv).le (K.le.trans (B.trans fl)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ClusterTests.single_child
