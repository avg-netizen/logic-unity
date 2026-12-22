import LogicUnity.CrossRepo.JointPinsClosureEdgeTest
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitCeilingTest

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

open JointPinsClosure
open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

def AnchorCeilings (d r j : Ω) :=
  ∀ u, r ≤ u → u < j → ∃ z, u ≤ z ∧ z < j ∧ AnchoredBefore d r z j

include hreg in
/-- The anchor-test construction needs only an anchored ceiling
above each finite lower support, not quietness of a whole cover. -/
theorem pivot_band_test_from_ceilings (Y : PivotBand d p j r δ) (U : QuietObstruction q d t δ) (D : RowGuard d j t δ)
    (A : ReachParent p j) (d₀ : d ≤ p)
    (T : AnchorCeilings d r j) (K : ChainStop d p r j) (Q : FlatRoof p j)
    (R : IsGreatest {z | Reach j z} l) (w : l ≤ t) : AnchorTest d r j l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra N
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder l
  apply H.lt.not_ge
  apply R.2
  have R₁ : Reach j l := R.1
  have rL := reach_le R₁
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => rL.trans H.le⟩,?_⟩
  intro F low
  let B := insert r (F.filter (· < j))
  have I : B.Nonempty := Finset.insert_nonempty _ _
  let z₀ := B.max' I
  have g₀ : r ≤ z₀ := B.le_max' _ (Finset.mem_insert_self _ _)
  have h₀ : z₀ < j := (Finset.mem_insert.mp (B.max'_mem I)).elim
    (fun e => e.trans_lt Y.high) (fun w => (Finset.mem_filter.mp w).2)
  obtain ⟨z,rL₀,h,⟨_,b,V,L,M⟩⟩ := T _ g₀ h₀
  have g := g₀.trans rL₀
  let G := {o,d,r,z,j,l} ∪ F
  have r' : r ∈ G := by simp [G]
  have B' : z ∈ G := by simp [G]
  have J : j ∈ G := by simp [G]
  have L' : l ∈ G := by simp [G]
  have W : F ⊆ G := fun _ m => by simp [G,m]
  have S₁ (x) (m : x ∈ G) : x ≤ l := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,d₀.trans (A.lt.le.trans rL),Y.high.le.trans rL,h.le.trans rL,rL,le_rfl,H.le_of_lt (low _ m)]
  have C' (x) (m : x ∈ G) (a : x < j) : x ≤ z := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,d₀.trans (Y.low.trans g),g,le_rfl,(lt_irrefl _ a).elim,(rL.not_gt a).elim,
      (B.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,a⟩))).trans rL₀]
  obtain ⟨C₀,C₁,C₂⟩ := K
  obtain ⟨s,f,P,fd,fr,fj⟩ := no_anchor N (F:=G ∪ (V ∪ C₀)) (fun _ m =>
    (Finset.mem_union.mp m).elim (S₁ _) (fun i => (Finset.mem_union.mp i).elim
      (fun w => (L _ w).trans (b.le.trans rL)) (fun w => (C₁ _ w).le.trans rL)))
  have fz := M (fun _ m => by simp [m]) P fd fr
  have P' := P.restrict (show G ⊆ G ∪ (V ∪ C₀) from Finset.subset_union_left)
  have X : Reach (f d) (f r) := P'.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (d₀.trans Y.low) (Y.high.le.trans (rL.trans w)))
    (fun _ _ => ⟨by simp [G],r'⟩)
  have fd' := C₂ (fun _ m => by simp [m]) P (X.lower fd fr)
  have m := Y.low.trans_lt (fr.trans_lt (P'.mono _ r' _ J Y.high))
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
  exact fun _ _ _ e i => Y.keep hreg U D A d₀ Q R₁ w P'
    (by simp [G]) (by simp [G]) B' J fd' g h fz C' S₁ E
    e (fun _ w => ⟨W (i _ w).1,W (i _ w).2⟩)

#print axioms pivot_band_test_from_ceilings
end LogicUnity.CrossRepo.DotJointPinsReachLimitCeilingTest
