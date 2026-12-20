import LogicUnity.CrossRepo.JointPinsClosureChainWindow

/-!
# Composing tests along all earlier moving starts without a length bound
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
variable (U : QuietObstruction q d t δ) (D : ChainWindow (botElem hreg) d p j t δ)
include D

theorem ChainWindow.anchor (G : p ≤ v) (K : v < j)
    (M : ChainActive (o) d v) (N : ¬Step v) : AnchoredBefore d p v j := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases G.eq_or_lt with rfl|g
    · exact ⟨_,K,AnchorTest.base _ _⟩
    have X := M.resolve_left (D.active.low.trans_lt g).ne'
    obtain ⟨u,h,Y,A⟩ := D.predecessor hreg g K X
    obtain ⟨l,B,V⟩ := D.node hreg N K Y A h
    exact (ih _ A.lt h (A.lt.trans K) Y (no_step_of_reach A.reach A.lt)).trans B.test h V

include U in
theorem ChainWindow.stop_active (G : p ≤ v) (K : v < j)
    (M : ChainActive (o) d v) (W : j ≤ c) (Z : j < c ∨ ¬Step j) :
    ChainStop d p v c := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases G.eq_or_lt with rfl|g
    · exact .base _ _ _
    have X := M.resolve_left (D.active.low.trans_lt g).ne'
    obtain ⟨u,h,Y,A⟩ := D.predecessor hreg g K X
    have T := ih _ A.lt h (A.lt.trans K) Y
    by_cases N : Step v
    · exact T.step hreg U Y.low A N K D.bound W Z
    obtain ⟨l,B,V⟩ := D.node hreg N K Y A h
    obtain ⟨k,H,L⟩ := B.guard hreg U Y.low X
    exact T.branch hreg U Y.low A (reach_refl _) B.top V D.bound W Z
      (.of_guard X.choose_spec.1 B.longer.le L H.le)

include U in
/-- Every point has a last moving predecessor. If it is not itself
that predecessor, the next start on its path is nonmoving. -/
theorem ChainWindow.split (G : p ≤ v) (K : v < j) :
    ChainActive (o) d v ∨ ∃ u b, p ≤ u ∧ ChainActive (o) d u ∧ ReachParent u b ∧
      Reach b v ∧ ¬AnyMotion (o) d b := by
  have R := D.parent.reach.lower G K.le
  rcases G.eq_or_lt with rfl|g
  · exact Or.inl D.active
  by_cases N : AnyMotion (o) d v
  · exact Or.inl (Or.inr N)
  have h := D.active.low
  have L := (U.limit.reach hreg U.lt.le).2.lower (h.trans G) (K.le.trans D.bound)
  have nz : o < d := (botElem_le hreg _).trans_lt U.limit.1
  obtain ⟨u,M⟩ := moving_maximum hreg nz L
  have Y : p ≤ u := D.active.elim (fun e => e.le.trans M.lower) (M.greatest _ R)
  have X := (reach_le M.reaches).lt_of_ne fun e => N
    (e ▸ M.moves ((h.trans_lt g).trans_eq e.symm))
  obtain ⟨b,B,F,T⟩ := first_reaching X
  have V : ChainActive (o) d u :=
    M.lower.eq_or_lt.elim (fun r => Or.inl r.symm) (fun r => Or.inr (M.moves r))
  exact Or.inr ⟨u,b,Y,V,⟨B,M.reaches.lower B.le (reach_le T),F⟩,T,
    fun Q => B.not_ge (M.greatest _ T Q)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainWindow.anchor
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainWindow.stop_active
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainWindow.split
