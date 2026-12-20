import LogicUnity.CrossRepo.JointPinsClosurePinShortBuild

/-!
# A high output keeps the unique pin and all its finite successors fixed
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

theorem ShortPin.finite (X : ShortPin p) (T : DirectPin p v k) (h : p < v)
    (R : Reach p w) (g : v ≤ w) : FiniteLayer v w := by
  induction w using WellFoundedLT.induction with
  | ind w ih =>
    rcases g.eq_or_lt with rfl|g
    · exact .base _
    obtain ⟨b,A⟩ := X T h R g
    have V := A.le_of_lt g
    exact (ih _ A.lt (R.lower (h.le.trans V) A.le) V).next A

include hreg in
/-- The response need not fix the start. Its image reaches the
output, which is enough to keep the pinned input above itself. -/
theorem SinglePin.mark (X : SinglePin p) (T : DirectPin p v k) (h : p < v)
    (K : v ⋖ k) (e : E n x y) (s : i < n) (g : v ≤ x i)
    (R : Reach p (y i)) (W : k < y n) (M : Marked (Response n x y E E) (y n) p p) :
    Marked (Response n x y E E) (y n) v v := by
  classical
  obtain ⟨G,L,Y⟩ := M
  let F' := {p,v,k,y i} ∪ G
  refine ⟨F',?_,?_⟩
  · intro a m
    simp only [F',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m
    exacts [h.trans (K.lt.trans W),K.lt.trans W,W,e.shape.right _ _ s le_rfl,L _ m]
  intro F f P I
  apply le_of_not_gt
  intro fv
  have A := X.parent hreg T h
  have P' : PosCopy (x n) (x 0) F f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have p' : p ∈ F := I (by simp [F'])
  have v' : v ∈ F := I (by simp [F'])
  have i' : y i ∈ F := I (by simp [F'])
  have fp := Y _ _ P (fun _ m => I (by simp [F',m]))
  have fR : Reach (f p) (f (y i)) := P.keep _ _ _ R (fun _ _ => ⟨p',i'⟩)
  rw [P.pin _ s.le i'] at fR
  have H := P.mono _ p' _ v' h
  have U := T.map P' p' v' (I (by simp [F']))
  rcases fp.eq_or_lt with a|a
  · rw [← a] at H U
    exact fv.ne (X U H T h)
  exact A.gap _ a (H.trans fv) (fR.lower (H.trans fv).le g)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShortPin.finite
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SinglePin.mark
