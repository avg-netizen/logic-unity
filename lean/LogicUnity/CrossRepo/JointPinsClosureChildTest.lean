import LogicUnity.CrossRepo.JointPinsClosureRootChild

/-!
# A finite test for a direct child at its own maximum reach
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

variable (D : RootControl j j l)
include D

include hreg in
theorem RootControl.child_keep (R : Reach p j) (Q : LiftableRoof p j)
    (P : PosCopy s' a F f) (B : z' ∈ F) (J : j ∈ F)
    (A : p ≤ z') (G : z' < j) (Z : z' ≤ f z')
    (I : ∀ z ∈ F, z < j → z ≤ z') (W : ∀ z ∈ F, z ≤ l)
    (V : ∀ z ∈ F, f z < j) (e : E n x y) (m : On F n x y) :
    E n (restoreThrough z' f ∘ x) (restoreThrough z' f ∘ y) := by
  rcases lt_or_ge (y n) j with h|h
  · have T (i) (g : i ≤ n) : y i < j := g.eq_or_lt.elim
      (fun t => (congrArg y t).trans_lt h) (fun t => (e.shape.right _ _ t le_rfl).trans h)
    exact e.congr (fun _ g => (show restoreThrough z' f _ = _ from
      if_pos (I _ (m _ g).1 ((e.shape.le _ g).trans_lt (T _ g)))).symm)
      (fun _ g => (show restoreThrough z' f _ = _ from if_pos (I _ (m _ g).2 (T _ g))).symm)
  have Y := W _ (m _ le_rfl).2
  by_cases T : ∃ i < n, j ≤ y i
  · obtain ⟨_,s,v⟩ := T
    exact D.lower_high hreg e m P B G Z Y (v.trans_lt (e.shape.right _ _ s le_rfl)) s v
  push Not at T
  exact lower_unpinned e m P B J A G Z Q R (D.reach.lower h Y) h (V _ (m _ le_rfl).2) I T

include hreg in
theorem RootControl.child_test (A : ReachParent p j) (Q : LiftableRoof p j)
    (T : TestedBefore p j) (R : IsGreatest {z | Reach j z} l) : RelativeBlock p j l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra N
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder l
  apply H.lt.not_ge
  apply R.2
  have r := JointPinsCoreHardWalls.reach_le D.reach
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => r.trans H.le⟩,?_⟩
  intro F low
  let B := insert p (F.filter (· < j))
  have I : B.Nonempty := Finset.insert_nonempty _ _
  let z := B.max' I
  have g : p ≤ z := B.le_max' _ (Finset.mem_insert_self _ _)
  have h : z < j := (Finset.mem_insert.mp (B.max'_mem I)).elim
    (fun e => e.trans_lt A.lt) (fun w => (Finset.mem_filter.mp w).2)
  obtain ⟨_,b,V,L,M⟩ := T _ g h
  let G := {p,z,j,l} ∪ F
  have Y : p ∈ G := by simp [G]
  have B' : z ∈ G := by simp [G]
  have J : j ∈ G := by simp [G]
  have L' : l ∈ G := by simp [G]
  have W : F ⊆ G := fun _ m => by simp [G,m]
  have S₁ (x) (m : x ∈ G) : x ≤ l := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m
    exacts [A.lt.le.trans r,h.le.trans r,r,le_rfl,H.le_of_lt (low _ m)]
  have C' (x) (m : x ∈ G) (a : x < j) : x ≤ z := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m
    exacts [g,le_rfl,(lt_irrefl _ a).elim,(r.not_gt a).elim,
      B.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,a⟩))]
  obtain ⟨s,a,f,P,fp,fj⟩ := relative_lower N (F:=G ∪ V) (fun _ m =>
    (Finset.mem_union.mp m).elim (S₁ _) (fun w => (L _ w).trans (b.le.trans r)))
  have fz := M _ Finset.subset_union_right _ _ _ P fp
  have P' := P.restrict (show G ⊆ G ∪ V from Finset.subset_union_left)
  have m := fp.trans_lt (P'.mono _ Y _ J A.lt)
  have R' : Reach (f j) (f l) := P'.keep _ _ _ D.reach (fun _ _ => ⟨J,L'⟩)
  have fl := lt_of_not_ge fun v => A.gap _ m fj (R'.lower fj.le v)
  have E (x) (i : x ∈ G) : f x < j := (S₁ _ i).eq_or_lt.elim
    (fun e => (congrArg f e).trans_lt fl) (fun w => (P'.mono _ i _ L' w).trans fl)
  refine ⟨restoreThrough z f,fun _ i _ s => restore_order P'.mono B' fz _ (W i) _ (W s),
    fun _ i q => if_pos (C' _ (W i) q),fun _ _ i => (lt_irrefl _ (low _ i)).elim,?_,?_⟩
  · intro x i
    rcases le_or_gt x z with y|y
    · exact (show restoreThrough z f x = x from if_pos y).trans_lt (y.trans_lt h)
    exact (show restoreThrough z f x = f x from if_neg y.not_ge).trans_lt (E _ (W i))
  exact fun _ _ _ e i => D.child_keep hreg A.reach Q P' B' J g h fz C' S₁ E
    e (fun _ w => ⟨W (i _ w).1,W (i _ w).2⟩)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.child_keep
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.child_test
