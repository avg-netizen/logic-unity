import LogicUnity.CrossRepo.JointPinsClosureInnerStep

/-!
# Transfinite induction over points with a last reach predecessor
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

/-- Reach predecessors are bounded away from each of the specified points. -/
def NoCluster (j l : Ω) := ∀ t, j < t → t ≤ l → ¬ReachCofinal t t

include hreg in
theorem RootControl.inner (D : RootControl j k l) (R : IsGreatest {z | Reach j z} l)
    (g : j < t) (v : t ≤ l) (N : NoCluster j t) : InnerControl j t := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    have W : AllBefore j t := fun z l' h =>
      ih _ h l' (h.le.trans v) (fun _ a b => N _ a (b.trans h.le))
    obtain ⟨p,w,A⟩ := reach_parent_of_gap hreg (D.reach.lower g.le v) g (N _ g le_rfl)
    have T := W.tests A w
    rcases w.eq_or_lt with rfl|w
    · exact D.next_control hreg R A T le_rfl
    obtain ⟨_,_,_,_,Y,G,_⟩ := W p w A.lt
    exact G.next_control hreg Y A T w.le

theorem relative_from_inner (R : IsGreatest {z | Reach j z} l)
    (h : j ≤ t) (v : t ≤ l)
    (H : ∀ z, j < z → z ≤ t → InnerControl j z) : RelativeBlock j t l := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases h.eq_or_lt with rfl|h
    · exact (RelativeBlock.base _).enlarge v
    obtain ⟨p,r,g,A,Y,_,M⟩ := H _ h le_rfl
    have T := ih _ A.lt g (A.lt.le.trans v) (fun _ a b => H _ a (b.trans A.lt.le))
    have U := (show Reach j l from R.1).lower h.le v
    exact T.trans (M.enlarge (R.2 (reach_trans U Y.1)))

include hreg in
theorem RootControl.test (D : RootControl j k l) (R : IsGreatest {z | Reach j z} l)
    (h : j ≤ t) (v : t ≤ l) (N : NoCluster j t) : RelativeBlock j t l :=
  relative_from_inner R h v fun _ a b =>
    D.inner hreg R a (b.trans v) (fun _ g w => N _ g (w.trans b))

theorem InnerControl.no_move (H : InnerControl j t) (R : Reach t v)
    (M : Motion a p t b) (V : p ≤ v) : False := by
  obtain ⟨_,_,_,_,Y,D,_⟩ := H
  have X := (D.row (i:=1) M.2 (M.1.trans M.hi) (V.trans (Y.2 R))
    (by decide) M.1.le).2 1 (by decide) le_rfl
  exact M.1.ne X

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.inner
#print axioms LogicUnity.CrossRepo.JointPinsClosure.relative_from_inner
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.test
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerControl.no_move
