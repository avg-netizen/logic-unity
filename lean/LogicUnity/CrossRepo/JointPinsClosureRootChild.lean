import LogicUnity.CrossRepo.JointPinsClosureRelativeBlock

/-!
# Passing fixation to a direct successor in the reach relation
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

theorem FixThrough.smaller (T : FixThrough b n x y) (h : p ≤ b) : FixThrough p n x y := by
  intro F low
  obtain ⟨f,P,K⟩ := T F low
  exact ⟨f,P,fun _ m h' => K _ m (h'.trans h)⟩

variable (D : RootControl p b t)
include D

theorem RootControl.before (T : TestedBefore p j) (g : b < j)
    (e : E n x y) (Y : j ≤ y n) (V : y n ≤ t) (s : i < n) (h : p ≤ y i) :
    ∀ m ≤ n, x m < j → x m = y m := by
  have W := g.trans_le Y
  have P := (D.fix e W V s h).smaller D.finite.le
  intro m r q
  rcases le_or_gt (x m) b with l|l
  · exact (D.row e W V s h).2 _ r l
  exact T.fixed e P Y r (D.finite.le.trans l.le) q

theorem RootControl.lift_child (A : ReachParent p j) (T : TestedBefore p j)
    (g : b < j) (h : j ≤ t) : LiftableRoof p j := by
  refine ⟨A.lt,?_,A.gap⟩
  intro n x y e Y i s l m q
  have E := (e.shape.le _ q).trans (q.eq_or_lt.elim
    (fun a => (congrArg y a).le) (fun a => (e.shape.right _ _ a le_rfl).le))
  rcases (E.trans_eq Y).eq_or_lt with r|r
  · exact le_antisymm (e.shape.le _ q)
      ((q.eq_or_lt.elim (fun a => (congrArg y a).le)
        (fun a => (e.shape.right _ _ a le_rfl).le)).trans_eq (Y.trans r.symm))
  exact D.before T g e Y.ge (Y.le.trans h) s l _ q r

theorem RootControl.child (A : ReachParent p j) (T : TestedBefore p j)
    (g : b < j) (V : l ≤ t) (R : Reach j l) : RootControl j j l := by
  classical
  refine ⟨.inl rfl,R,?_⟩
  intro n x y i e h v s z
  have C' := D.before T g e h.le (v.trans V) s (A.lt.le.trans z)
  have X := le_of_not_gt fun a => a.not_ge (z.trans_eq (C' _ s.le a).symm)
  have M : Marked (Response n x y E E) (y n) j j := by
    obtain ⟨B,L,Q⟩ := (D.row e (g.trans h) (v.trans V) s (A.lt.le.trans z)).1
    let G := {p,j,y i} ∪ B
    refine ⟨G,?_,?_⟩
    · intro x m
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl)|m
      exacts [A.lt.trans h,h,e.shape.right _ _ s le_rfl,L _ m]
    intro F f P I
    have U : p ∈ F := I (by simp [G])
    have J : j ∈ F := I (by simp [G])
    have K : y i ∈ F := I (by simp [G])
    have H : Reach (f j) (f (y i)) := P.keep _ _ _
      (R.lower z ((e.shape.right _ _ s le_rfl).le.trans v)) (fun _ _ => ⟨J,K⟩)
    rw [P.pin _ s.le K] at H
    have a := (Q _ _ P (fun _ m => I (by simp [G,m]))).trans_lt (P.mono _ U _ J A.lt)
    exact le_of_not_gt fun r => A.gap _ a r (H.lower r.le X)
  refine ⟨M,?_⟩
  intro m r q
  rcases q.eq_or_lt with p|p
  · exact marked_finite e M r (p.symm ▸ FiniteLayer.base j)
  exact C' _ r p

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FixThrough.smaller
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.before
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.lift_child
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.child
