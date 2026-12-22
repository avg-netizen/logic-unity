import LogicUnity.CrossRepo.JointPinsClosureLocalOrigin

/-!
# Restoration at the lower root in a bounded interval

Local versions of Dot’s pin step, plain-root and SingleOrigin arguments.
The image roof stays below κ even when the base rises.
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
open DotJointPinsReachLimitIntegratedEFrontier DotJointPinsReachLimitGeometryInterior
  DotJointPinsReachLimitCoreReduction DotJointPinsReachLimitPathTrap
  DotJointPinsReachLimitCofinalRankFrontier
open JointPinsClosureFiniteRankAdvance JointPinsClosureStuckLimit
open DotJointPinsReachLimitRowsOnlyInteriorTop DotJointPinsReachLimitSingleOrigin
  DotJointPinsReachLimitNonstepRepair DotJointPinsReachLimitMark
  DotJointPinsReachLimitOriginReset DotJointPinsReachLimitRowInduction
  DotJointPinsReachLimitPlain DotJointPinsReachLimitPlainTail
variable {κ : Ω}
open DotJointPinsReachLimitLeastCase DotJointPinsReachLimitPacketKeep
  DotJointPinsReachLimitRowsOnlyPacketKeep DotJointPinsReachLimitRowsOnlyEscape
  DotJointPinsReachLimitRowsOnlyPlanLower DotJointPinsReachLimitRowsOnlyPlanBuild
  DotJointPinsReachLimitAllOriginFloor
open JointPinsClosureClusterSite

theorem local_source_row_forces_pin_step (U : QuietObstruction q d t δ)
    (T : DirectPin b v k) (B : d ≤ b) (H : b < v) (K : k ≤ t)
    (Lκ : k < κ) (R : SourceRow (o) d b t κ) : v ⋖ k := by
  classical
  have M := T.motion ((botElem_le hreg _).trans_lt (U.limit.1.trans_le B)) H
  have Z := M.hi.le.trans K
  by_cases X : Marked (Response 2 (triple (o) b k) (triple (o) v k) E E) k d d
  · rcases R M.2 Lκ (i:=1) (by decide) H.le Z T.reach X with ⟨_,Y⟩|E
    · exact (H.ne (Y 1 (by decide) le_rfl)).elim
    exact E.step
  exact U.immediate hreg
    (QuietObstruction.exceptional hreg U M.2 (K.trans_lt U.base.bound) (i:=1) (by decide)
      (B.trans H.le) Z X).motion

theorem local_mapped_exception_source (U : QuietObstruction q d t δ)
    (M : Motion (o) (y n) d (y i)) (Y : y n ≤ t) (Z : f (y n) ≤ t)
    (P : PosCopy s' d F f) (Lκ : f (y n) < κ) (D : d ∈ F)
    (V : y i ∈ F) (N : y n ∈ F) (Act : AnyMotion (o) d (f d))
    (R : SourceRow (o) d (f d) t κ) :
    f (y i) ⋖ f (y n) ∧ DirectPin d (f (y i)) (f (y n)) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have fd := Act.choose_spec.1
  have T := (QuietObstruction.direct hreg U M Y).map P D V N
  have L := P.mono _ D _ V M.1
  have B := T.motion ((botElem_le hreg _).trans_lt (U.limit.1.trans fd)) L
  have B' := B.hi.le.trans Z
  have K := local_source_row_forces_pin_step hreg U T fd.le L Z Lκ R
  obtain ⟨b,W⟩ := exists_covBy_of_noMaxOrder (f d)
  have H : b ≤ t := (le_of_not_gt (W.2 L)).trans B'
  have Q := QuietObstruction.direct hreg U (Act.choose_spec.trim W) H
  exact ⟨K,direct_pin_trans Q T K fd L⟩

theorem local_keep_at_plain_root (U : QuietObstruction q d t δ)
    (D : RootGuard (o) d u k l) (B : l ≤ t)
    (e : E n x y) (m : On F n x y) (P : PosCopy s' d F f)
    (Lκ : l < κ) (A : d ∈ F) (J : u ∈ F) (K : k ∈ F) (X : u ≤ f u)
    (Act : AnyMotion (o) d (f d)) (S : SourceRow (o) d (f d) t κ)
    (T : y n ≤ l) (V : f (y n) ≤ l) (W : y n < c)
    (I : RootFixBelow d u k c) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  rcases le_or_gt (y n) k with h|h
  · have Y (i) (g : i ≤ n) : y i ≤ k := g.eq_or_lt.elim
      (fun z => (congrArg y z).le.trans h) (fun z => (e.shape.right _ _ z le_rfl).le.trans h)
    exact e.congr (fun _ g => (show restoreThrough k f _ = _ from
      if_pos ((e.shape.le _ g).trans (Y _ g))).symm)
      (fun _ g => (show restoreThrough k f _ = _ from if_pos (Y _ g)).symm)
  have R := D.raise P.mono J K X
  by_cases Z : ∃ i < n, u ≤ y i
  · obtain ⟨i,p,z⟩ := Z
    by_cases M : Marked (Response n x y E E) (y n) d d
    · exact keep_root_pin hreg e m P K R h (D.row e h T p z M).2 (I e h W p z M)
    have N := QuietObstruction.exceptional hreg U e ((T.trans B).trans_lt U.base.bound)
      p (D.low.trans z) ((e.shape.right _ _ p le_rfl).le.trans (T.trans B)) M
    have g := ((U.immediate hreg N.motion).le_of_lt h).lt_of_ne fun q =>
      D.safe ⟨_,q.symm ▸ N.motion⟩
    obtain ⟨St,Pin⟩ := local_mapped_exception_source hreg U N.motion (T.trans B) (V.trans B)
      P (V.trans_lt Lκ) A (m _ p.le).2 (m _ le_rfl).2 Act S
    exact N.restore p e m P.mono K R (D.low.trans D.finite.le) g St Pin
  push Not at Z
  have H := R.trans_lt (P.mono _ K _ (m _ le_rfl).2 h)
  exact restore_lower D.finite e m h Z (D.reach.lower (D.finite.le.trans h.le) T)
    (D.reach.lower (D.finite.le.trans H.le) V) H (restore_order P.mono K R)
    (P.keep _ _ _ e m) K R P.mono

theorem local_normalize_before_later_origin
    (U : QuietObstruction q d t δ) (dj : d < j)
    (Lκ : l < κ) (A' : SourceRowsBefore (o) d j t κ) (Act : AnyMotion (o) d j)
    (P : PosCopy s' b F f) (O : o ∈ F) (A : d ∈ F)
    (R' : Reach j l) (b' : l ≤ t) (T : ∀ z ∈ F, z ≤ l) (V : ∀ z ∈ F, f z ≤ l)
    (B : Region r t δ) (nz : o < r) (h : r < d)
    (C' : r ∈ F) (L : ∀ z ∈ F, z < d → z ≤ r) (H : r ≤ f r)
    (Y : w ∈ F) (G : j ≤ w) (X : d ≤ f d) (K : f d < j) (W : j ≤ f w) :
    PosCopy s' d F (restoreThrough d f) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have R : Reach (f d) (f w) := P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (dj.le.trans G) ((T _ Y).trans b'))
    (fun _ _ => ⟨A,Y⟩)
  have Q := B.reset_before hreg nz P C' H (fun _ m => (T _ m).trans b')
    (fun _ m => (V _ m).trans b') L
  let g := restoreThrough r f
  have M : g d = f d := if_neg h.not_ge
  have V' (z) (m : z ∈ F) : g z ≤ l := by
    unfold g restoreThrough
    split
    exacts [T _ m,V _ m]
  have N : ¬AnyMotion (o) d d := fun p => lt_irrefl _ p.choose_spec.1
  have J := (RowGuard.base U).restrict le_rfl
    ((U.limit.reach hreg U.lt.le).2.lower (dj.le.trans (reach_le R')) b')
    (b'.trans_lt U.base.bound) b' (.inl rfl) N
  have X' := X.trans_eq M.symm
  have Z : PosCopy s' d F (restoreThrough d g) := by
    rcases X.eq_or_lt with E|E
    · exact J.reset hreg U b' Q O A A A X'
        (by rw [M,←E]; exact (RowGuard.base U).lower b') T V'
    have Kj := R.lower K.le W
    have NA := (ChainActive.before hreg (.inr Act) Kj E.le).resolve_left E.ne'
    have S := A' K NA Kj
    obtain ⟨c,Cc⟩ := exists_covBy_of_noMaxOrder l
    have Fix := J.fix_below hreg U b' c (fun _ L => Cc.le_of_lt L)
    refine ⟨restore_order Q.mono A X',fun _ _ p => if_pos p.le,?_,?_⟩
    · intro z m
      rcases le_or_gt z d with L|L
      · exact (show restoreThrough d g z = z from if_pos L).trans_lt
          (L.trans_lt (X'.trans_lt (Q.bound _ A)))
      exact (show restoreThrough d g z = g z from if_neg L.not_ge).trans_lt (Q.bound _ m)
    intro n x y e m
    have M' := (m _ le_rfl).2
    exact local_keep_at_plain_root hreg U J b' e m Q Lκ A A A X'
      (M.symm ▸ NA) (M.symm ▸ S) (T _ M') (V' _ M') ((T _ M').trans_lt Cc.lt) Fix
  have E : restoreThrough d g = restoreThrough d f := by
    funext z
    by_cases p : z ≤ d
    · simp [g,restoreThrough,p]
    have m := mt (fun v : z ≤ r => v.trans h.le) p
    simp [g,restoreThrough,p,m]
  rwa [E] at Z

#print axioms local_source_row_forces_pin_step
#print axioms local_mapped_exception_source
#print axioms local_keep_at_plain_root
#print axioms local_normalize_before_later_origin

end LogicUnity.CrossRepo.JointPinsClosure
