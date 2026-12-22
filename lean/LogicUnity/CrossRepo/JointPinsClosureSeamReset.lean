import LogicUnity.CrossRepo.JointPinsClosureSeamNormalize

/-!
# Repair through every earlier compatible noncofinal source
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
variable {α β χ : Ω}
open DotJointPinsReachLimitEarlyGeometry DotJointPinsReachLimitGeometryWindow
  DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanLower DotJointPinsReachLimitPlanPinnedFix
  DotJointPinsReachLimitRowsOnlyRepair DotJointPinsReachLimitRowsOnlyLeastCase
  DotJointPinsReachLimitAncestralRestore DotJointPinsReachLimitMovingWindow
  DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOriginOrder
  DotJointPinsReachLimitAncestorCatalog DotJointPinsReachLimitRestoreOrigin
  DotJointPinsReachLimitPlanBuild
open DotJointPinsReachLimitHighLanding DotJointPinsReachLimitInputGraphCover
  DotJointPinsReachLimitLandingPrefixRepair DotJointPinsReachLimitOutputHorizon
  DotJointPinsReachLimitCapParameter DotJointPinsReachLimitExactLandingAlternative
  DotJointPinsReachLimitHighParentCopy DotJointPinsReachLimitGeometryOriginCap
open DotJointPinsReachLimitAncestralCase DotJointPinsReachLimitPivot
  DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitStopFrontier
  DotJointPinsReachLimitPlanFixed DotJointPinsReachLimitLocalOriginCap
  DotJointPinsReachLimitAnchorTools DotJointPinsReachLimitRowsOnlyWeakRepair
open DotJointPinsReachLimitNormalizeStop

variable (U : QuietObstruction q d t δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t δ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t δ)
  (H : ActualMove (botElem hreg) d p j t δ n i x y)
  (L : FirstPass d p r n x y)
include hreg U A D B J Early Rows H L

theorem first_pass_reply_at_source (C' : Compatible d u r) (Up' : d < u) (N : ¬ReachCofinal u u)
    (K : u ⋖ k) (R : Reach r l) (T : l ≤ t)
    (End : PassEndpoint j (x i) (y i) (y n) l)
    (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) (FB : ∀ z ∈ F, z ≤ l) :
    ∃ g, Response n x y E E F g ∧ PosCopy (x n) k F g ∧
      (∀ z, z ≤ k → g z = z) ∧ (∀ z ∈ F, g z < l) ∧
      (u < r → p < g r ∧ Reach (g r) (x i) ∧ g r < x i) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have M := surviving_parent_active hreg U A D B J Early Rows H
  have Rp := L.compatible hreg
  have Up := C'.trans Rp
  have dp := M.choose_spec.1
  have Mu := ChainActive.before hreg (.inr M) Up.reach Up'.le
  have Mu' := Mu.resolve_left Up'.ne'
  have PY := H.parent_strict
  have XL : x i ≤ l := by
    rcases End with rfl|⟨_,⟨h,_⟩|h⟩
    exacts [(H.move.trans (H.row.shape.right _ _ H.index le_rfl)).le,h,H.left.le.trans h]
  have PL := PY.trans_le XL
  have UR := reach_trans C'.reach R
  have Uj := Up.le.trans_lt A.lt
  have KN : k < x i := by
    rcases Up.le.eq_or_lt with e|e
    · have Pk : p ⋖ k := e ▸ K
      exact lt_of_not_ge fun X => H.move.ne (marked_finite H.row H.parentMarked.here
        H.index.le (((FiniteLayer.base p).next Pk).lower H.parent X))
    exact (le_of_not_gt (K.2 e)).trans_lt PY
  have KL := KN.trans_le XL
  have KY := KN.trans (H.move.trans (H.row.shape.right _ _ H.index le_rfl))
  have Ur := Rows _ Uj (no_step_of_reach UR (K.lt.trans KL)) Mu'
  obtain ⟨c,W⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨Pack⟩ := repair_from_rows_only hreg U Mu' K KL.le UR T Ur
    (fun _ h => Rows _ (h.trans Uj)) (c:=c) F FB
  let G := {p,u,k} ∪ Pack.test
  have PG : Pack.test ⊆ G := Finset.subset_union_right
  have I := Pack.contains.trans PG
  have pG : p ∈ G := by simp [G]
  have uG : u ∈ G := by simp [G]
  have kG : k ∈ G := by simp [G]
  have Bound (z) (m : z ∈ G) : z < y n ∧ z ≤ l := by
    have Y := PY.trans (H.move.trans (H.row.shape.right _ _ H.index le_rfl))
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [⟨Y,PL.le⟩,⟨K.lt.trans KY,K.le.trans KL.le⟩,⟨KY,KL.le⟩,
      (Pack.test_range _ m).elim (fun h => ⟨FL _ h,FB _ h⟩)
        (fun h => ⟨h.trans_lt KY,h.trans KL.le⟩)]
  obtain ⟨f,Q,P,Eq,Pp,Fr,Fy,Rx,Fx,Small,Marks,Caps⟩ :=
    first_pass_bounded hreg U A D B J Early Rows H L R PL T End G
      (fun _ m => (Bound _ m).1) (fun _ m => (Bound _ m).2)
  have Ku := Marks _ uG Up Mu'
  have Kf := le_of_not_gt (K.2 (Ku.trans_lt (P.mono _ uG _ kG K.lt)))
  have Guard (z) (m : z ∈ Pack.guard) : z ≤ f z := by
    obtain ⟨Q',A'⟩ := Pack.guard_sound _ m
    exact Marks z (PG (Pack.guard_mem m)) (Q'.trans Up) A'
  have Images (z) (m : z ∈ Pack.test) (H' : NeedsPin d u z) :
      z ≤ f z ∧ (z < f z → PinnedFrom d z (f z)) ∧ SourceRow (o) d (f z) t δ := by
    have Pin := H'.resolve_right (fun h => N h.2)
    have Pr := C'.inherit _ Pin
    have Pz := Rp.inherit _ Pr
    have Ml := Marks _ (PG m) (Compatible.origin hreg Pz) (Pz.above hreg M)
    have Cap := Caps _ (PG m) Pr
    have ReachP : Reach (f z) p := (show Reach (f z) (f p) from P.keep _ _ _
      Pz.reach (fun _ _ => ⟨PG m,pG⟩)).lower Cap Pp
    have Zj := Cap.trans_lt A.lt
    have Mz := (ChainActive.before hreg D ReachP (Pz.low.le.trans Ml)).resolve_left
      (Pz.low.trans_le Ml).ne'
    exact ⟨Ml,fun h => Pz.trim hreg h ReachP,
      Rows _ Zj (no_step_of_reach (reach_trans ReachP A.reach) Zj) Mz⟩
  let g := restoreThrough k f
  have fix (z) (h : z ≤ k) : g z = z := if_pos h
  have high (z) (h : k < z) : g z = f z := if_neg h.not_ge
  have Z : PosCopy (x n) k F g := by
    refine ⟨fun _ m _ h => restore_order P.mono kG Kf _ (I m) _ (I h),
      fun _ _ h => fix _ h.le,?_,?_⟩
    · intro z m
      rcases le_or_gt z k with h|h
      · exact (fix _ h).trans_lt (h.trans_lt (Kf.trans_lt (P.bound _ kG)))
      exact (high _ h).trans_lt (P.bound _ (I m))
    intro n x y e On
    exact Pack.preserve (P.restrict PG) (fun _ m => (Small _ (PG m)).le) Eq Guard
      (fun _ m Need => ⟨(Images _ m Need).1,(Images _ m Need).2.1⟩)
      (fun _ m Need => (Images _ m Need).2.2) e On ((FB _ (On _ le_rfl).2).trans_lt W.lt)
  have Resp : Response n x y E E F g := by
    refine ⟨Z.mono,?_,?_,Z.bound,Z.keep⟩
    · intro z m h
      rcases le_or_gt z k with a|a
      exacts [fix _ a,(high _ a).trans (Q.fix _ (I m) h)]
    intro a ha m
    rcases le_or_gt (y a) k with h|h
    · have PRow := Rows _ A.lt (no_step_of_reach A.reach A.lt) M
      have Y := (PRow H.row H.bound H.index (reach_le H.reach) H.inside H.reach H.baseMarked).resolve_right
        (fun E => H.noEscape ⟨E.step,E.active,E.unmarked.choose,
          E.unmarked.choose_spec.1.trans A.lt.le,E.unmarked.choose_spec.2⟩)
      apply (fix _ h).trans
      symm
      have X := (H.row.shape.le _ ha).trans h
      rcases Up.le.eq_or_lt with e|e
      · exact source_agrees_through_next (show p ⋖ k from e ▸ K) H.row Y.1 Y.2 _ ha X
      exact Y.2 _ ha (X.trans (le_of_not_gt (K.2 e)))
    exact (high _ h).trans (Q.pin _ ha (I m))
  refine ⟨g,Resp,Z,fix,?_,?_⟩
  · intro z m
    rcases le_or_gt z k with h|h
    exacts [(fix _ h).trans_lt (h.trans_lt KL),(high _ h).trans_lt (Small _ (I m))]
  intro ur
  have KR := (le_of_not_gt (K.2 ur)).lt_of_ne fun E =>
    (no_step_of_reach R (Rp.le.trans_lt PL)) ⟨_,E ▸ K⟩
  rw [high _ KR]
  exact ⟨Fr,Rx,Fx⟩

#print axioms first_pass_reply_at_source

end LogicUnity.CrossRepo.JointPinsClosure
