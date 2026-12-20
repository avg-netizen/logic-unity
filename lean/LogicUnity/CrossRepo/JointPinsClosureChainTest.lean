import LogicUnity.CrossRepo.JointPinsClosureChainKeep

/-!
# A finite test for every child using the whole reach as support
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

include hreg in
theorem RowGuard.anchor_test (U : QuietObstruction q d t δ) (D : RowGuard d j t δ)
    (A : ReachParent p j) (Yp : RowGuard d p j δ) (d₀ : d ≤ p)
    (T : ChainBefore d p j δ) (Q : LiftableRoof p j)
    (R : IsGreatest {z | Reach j z} l) (w : l ≤ t) : AnchorTest d p j l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra N
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder l
  apply H.lt.not_ge
  apply R.2
  have R₁ : Reach j l := R.1
  have r := reach_le R₁
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => r.trans H.le⟩,?_⟩
  intro F low
  let B := insert p (F.filter (· < j))
  have I : B.Nonempty := Finset.insert_nonempty _ _
  let z₀ := B.max' I
  have g₀ : p ≤ z₀ := B.le_max' _ (Finset.mem_insert_self _ _)
  have h₀ : z₀ < j := (Finset.mem_insert.mp (B.max'_mem I)).elim
    (fun e => e.trans_lt A.lt) (fun w => (Finset.mem_filter.mp w).2)
  obtain ⟨z,r₀,h,⟨_,b,V,L,M⟩,_⟩ := T.cover _ g₀ h₀
  have g := g₀.trans r₀
  let G := {o,d,p,z,j,l} ∪ F
  have Y : p ∈ G := by simp [G]
  have B' : z ∈ G := by simp [G]
  have J : j ∈ G := by simp [G]
  have L' : l ∈ G := by simp [G]
  have W : F ⊆ G := fun _ m => by simp [G,m]
  have S₁ (x) (m : x ∈ G) : x ≤ l := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,d₀.trans (A.lt.le.trans r),A.lt.le.trans r,h.le.trans r,r,le_rfl,H.le_of_lt (low _ m)]
  have C' (x) (m : x ∈ G) (a : x < j) : x ≤ z := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,d₀.trans g,g,le_rfl,(lt_irrefl _ a).elim,(r.not_gt a).elim,
      (B.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,a⟩))).trans r₀]
  obtain ⟨s,f,P,fd,fp,fj⟩ := no_anchor N (F:=G ∪ V) (fun _ m =>
    (Finset.mem_union.mp m).elim (S₁ _) (fun w => (L _ w).trans (b.le.trans r)))
  have fz := M Finset.subset_union_right P fd fp
  have P' := P.restrict (show G ⊆ G ∪ V from Finset.subset_union_left)
  have m := fp.trans_lt (P'.mono _ Y _ J A.lt)
  have R' : Reach (f j) (f l) := P'.keep _ _ _ R₁ (fun _ _ => ⟨J,L'⟩)
  have fl := lt_of_not_ge fun v => A.gap _ m fj (R'.lower fj.le v)
  have E (x) (i : x ∈ G) : f x < j := (S₁ _ i).eq_or_lt.elim
    (fun e => (congrArg f e).trans_lt fl) (fun w => (P'.mono _ i _ L' w).trans fl)
  refine ⟨restoreThrough z f,fun _ i _ s => restore_order P'.mono B' fz _ (W i) _ (W s),
    fun _ i q => if_pos (C' _ (W i) q),fun _ _ i => (lt_irrefl _ (low _ i)).elim,?_,?_⟩
  · intro x i
    rcases le_or_gt x z with y|y
    · exact (show restoreThrough z f x = x from if_pos y).trans_lt (y.trans_lt h)
    exact (show restoreThrough z f x = f x from if_neg y.not_ge).trans_lt (E _ (W i))
  exact fun _ _ _ e i => D.child_keep hreg U A Yp d₀ Q R₁ w P'
    (by simp [G]) (by simp [G]) B' J fd g h fz C' S₁ E
    e (fun _ w => ⟨W (i _ w).1,W (i _ w).2⟩)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RowGuard.anchor_test
