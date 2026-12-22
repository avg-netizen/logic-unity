import LogicUnity.CrossRepo.JointPinsClosureTwinLower

/-!
# A larger finite test at an accumulation with a reach parent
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

variable (U : QuietObstruction q d t δ) (D : TwinGuard (botElem hreg) d b j k l t δ)
include hreg U D

/-- Lowering j below its last predecessor and all earlier tests is
impossible. Otherwise we could lower arbitrary finite sets through l,
so j would also reach the immediate successor of l. -/
theorem TwinGuard.stamp (R : IsGreatest {v | Reach j v} l) (L : l ≤ c)
    (Y : ∀ x < j, ∃ z, x ≤ z ∧ z < j ∧ LocalStamp b p z c) :
    LocalStamp b p j c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨v,O,A⟩ := reach_parent_of_gap hreg D.pin.reach D.pin.lt D.gap
  by_contra N
  obtain ⟨w,H⟩ := exists_covBy_of_noMaxOrder l
  apply H.lt.not_ge
  apply R.2
  have rL := reach_le D.reach
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => rL.trans H.le⟩,?_⟩
  intro F low
  let B := insert v (F.filter (· < j))
  have I : B.Nonempty := Finset.insert_nonempty _ _
  have m : B.max' I < j := (Finset.mem_insert.mp (B.max'_mem I)).elim
    (fun e => e.trans_lt A.lt) (fun w => (Finset.mem_filter.mp w).2)
  obtain ⟨z,r,h,V,S',M⟩ := Y _ m
  have g := (B.le_max' _ (Finset.mem_insert_self _ _)).trans r
  have b' := O.trans g
  have d' := D.pin.low.le.trans b'
  let G := {d,b,z,j,l} ∪ F
  have Z : z ∈ G := by simp [G]
  have J : j ∈ G := by simp [G]
  have Q : l ∈ G := by simp [G]
  have W : F ⊆ G := Finset.subset_union_right
  have S₁ (x) (i : x ∈ G) : x ≤ l := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with (rfl|rfl|rfl|rfl|rfl)|i
    exacts [d'.trans (h.le.trans rL),b'.trans (h.le.trans rL),h.le.trans rL,
      rL,le_rfl,H.le_of_lt (low _ i)]
  have C' (x) (i : x ∈ G) (a : x < j) : x ≤ z := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with (rfl|rfl|rfl|rfl|rfl)|i
    exacts [d',b',le_rfl,(lt_irrefl _ a).elim,(rL.not_gt a).elim,
      (B.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨i,a⟩))).trans r]
  obtain ⟨s,f,P,fb,fp,fj⟩ := no_local_stamp N (F:=G ∪ V) (fun _ i =>
    (Finset.mem_union.mp i).elim (fun a => (S₁ _ a).trans L) (S' _))
  have fz := M Finset.subset_union_right P fb fp
  have P' := P.restrict (show G ⊆ G ∪ V from Finset.subset_union_left)
  have a := g.trans_lt (fz.trans_lt (P'.mono _ Z _ J h))
  have R' : Reach (f j) (f l) := P'.keep _ _ _ D.reach (fun _ _ => ⟨J,Q⟩)
  have fl := lt_of_not_ge fun v => A.gap _ a fj (R'.lower fj.le v)
  have E (x) (i : x ∈ G) : f x < j := (S₁ _ i).eq_or_lt.elim
    (fun e => (congrArg f e).trans_lt fl) (fun w => (P'.mono _ i _ Q w).trans fl)
  refine ⟨restoreThrough z f,fun _ i _ s => restore_order P'.mono Z fz _ (W i) _ (W s),
    fun _ i q => if_pos (C' _ (W i) q),fun _ _ i => (lt_irrefl _ (low _ i)).elim,?_,?_⟩
  · intro x i
    rcases le_or_gt x z with y|y
    · exact (show restoreThrough z f x = x from if_pos y).trans_lt (y.trans_lt h)
    exact (show restoreThrough z f x = f x from if_neg y.not_ge).trans_lt (E _ (W i))
  exact fun _ _ _ e i => D.lower hreg U P' (by simp [G]) (by simp [G]) fb Z J
    b' h fz C' S₁ E e (fun _ w => ⟨W (i _ w).1,W (i _ w).2⟩)

omit D in
theorem FirstInput.long_test (D : FirstInput (o) d b j) (J : LeastObstructionBound δ)
    (B : j ≤ t) (G : ¬ReachCofinal j j) :
    ∃ l, j < l ∧ IsGreatest {v | Reach j v} l ∧ l ≤ t ∧ LocalStamp b b j l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨v,h,A⟩ := reach_parent_of_gap hreg D.limit.reach D.limit.lt G
  have M := D.limit.predecessor hreg D.moves h A.lt A.reach
  obtain ⟨l,Z⟩ := (D.prior.source_window hreg U J B A (.inr M)).finish hreg U J D.limit.no_step
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder j
  have T := Z.row.twin hreg U D.moves (D.pinned hreg U J B) K
    (le_of_not_gt (K.2 Z.longer)) Z.top.1 Z.bound (D.root hreg U J B) (D.clear hreg U J B) G
  refine ⟨l,Z.longer,Z.top,Z.bound,T.stamp hreg U Z.top le_rfl ?_⟩
  intro x r
  obtain ⟨a,_,u,g,y,Q⟩ := D.limit.near x r
  obtain ⟨c,H⟩ := exists_covBy_of_noMaxOrder a
  have S' := stamp_below hreg (D.prior _ D.limit.lt D.moves) g
    (Q.pull (reach_refl _) y H) y H
  exact ⟨a,u.le,g,S'.local_stamp ((le_of_not_gt (H.2 g)).trans Z.longer.le)⟩

#print axioms TwinGuard.stamp
#print axioms FirstInput.long_test

end LogicUnity.CrossRepo.JointPinsClosure
