import LogicUnity.CrossRepo.JointPinsClosureHingeCompress

/-!
# Uniform two-point copies at a cofinally pinned interior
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
open DotJointPinsReachLimitIntegratedEFrontier DotJointPinsReachLimitGeometryInterior
  DotJointPinsReachLimitCoreReduction DotJointPinsReachLimitPathTrap
  DotJointPinsReachLimitCofinalRankFrontier
open JointPinsClosureFiniteRankAdvance JointPinsClosureStuckLimit
open DotJointPinsReachLimitRowsOnlyInteriorTop DotJointPinsReachLimitSingleOrigin
  DotJointPinsReachLimitNonstepRepair DotJointPinsReachLimitMark
  DotJointPinsReachLimitOriginReset DotJointPinsReachLimitRowInduction
  DotJointPinsReachLimitPlain DotJointPinsReachLimitPlainTail

/-- A copy with the last two entries in one reach interval can be
tightened to take prescribed adjacent values. -/
theorem tighten_last_pair (U : QuietObstruction q d t δ)
    (D : PosCopy l a F f) (W : w ∈ F) (J : k ∈ F) (K : w ⋖ k)
    (L : ∀ z ∈ F, z ≤ k) (Low : ∀ z ∈ F, z < w → f z < a)
    (M : AnyMotion (o) d (f w)) (H : f w ⋖ f k) (B : f k ≤ t)
    (R : Reach a (f k)) (A : a ≤ f w) (G : a ⋖ p) (PW : p < w) :
    ∃ g, PosCopy w a F g ∧ g w = a ∧ g k = p := by
  classical
  have V (z) (m : z ∈ F) : f z ≤ f k := (L _ m).eq_or_lt.elim
    (fun h => (congrArg f h).le) (fun h => (D.mono _ m _ J h).le)
  rcases A.eq_or_lt with Z|Z
  · have I : a ⋖ f k := Z.symm ▸ H
    have E' := le_antisymm (le_of_not_gt (I.2 G.lt)) (le_of_not_gt (G.2 I.lt))
    exact ⟨f,⟨D.mono,D.fix,fun _ m => (V _ m).trans_lt (E'.trans_lt PW),D.keep⟩,Z.symm,E'⟩
  have V' (z) (m : z ∈ F.image f) : z ≤ f k := by
    obtain ⟨u,r,rfl⟩ := Finset.mem_image.mp m
    exact V _ r
  have X (z) (m : z ∈ F.image f) (g : z < f w) : z < a := by
    obtain ⟨u,r,rfl⟩ := Finset.mem_image.mp m
    apply Low _ r
    exact lt_of_not_ge fun h => g.not_ge (h.eq_or_lt.elim
      (fun h => (congrArg f h).le) (fun h => (D.mono _ W _ r h).le))
  obtain ⟨g,T⟩ := PairDrop.make H G Z V' X
  have Y (z) (m : z ∈ F) := Finset.mem_image_of_mem f m
  refine ⟨g ∘ f,⟨fun _ m _ r h => T.order _ (Y _ m) _ (Y _ r) (D.mono _ m _ r h),
    ?_,?_,?_⟩,T.one,T.two⟩
  · intro z m h
    have Z' := D.fix _ m h
    exact (T.fix _ (Y _ m) (Z'.trans_lt (h.trans Z))).trans Z'
  · intro z m
    rcases (L _ m).eq_or_lt with rfl|h
    · exact T.two.trans_lt PW
    exact (T.order _ (Y _ m) _ (Y _ J) (D.mono _ m _ J h)).trans (T.two.trans_lt PW)
  intro n x y e m
  exact T.active_keep (x:=f ∘ x) (y:=f ∘ y) hreg U M B R (D.keep _ _ _ e m)
    (fun _ h => ⟨Y _ (m _ h).1,Y _ (m _ h).2⟩) (V _ (m _ le_rfl).2)

def AdjacentCopies (a w k p : Ω) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z ≤ k) → ∃ f, PosCopy w a F f ∧ f w = a ∧ f k = p

/-- Earlier sources force adjacency of the two images. The cofinal
origins let the copy fix the whole tested prefix below the limit. -/
theorem interior_adjacent_copies (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (Q : ReachCofinal a a) (Origins : ∀ z < a, ∃ b, z < b ∧ PinnedFrom d b a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Y : y i ≤ t)
    (AW : a < w) (WY : w ≤ y i) (K : w ⋖ k) (KY : k < y n)
    (P : DirectPin a w k) (Ka : Reach a k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (First : ∀ z, a ≤ z → z < w → ¬Marked (Response n x y E E) (y n) a z)
    (G : a ⋖ p) : AdjacentCopies a w k p := by
  classical
  have da := M.choose_spec.1
  have WT := WY.trans Y
  have PW := (le_of_not_gt (G.2 AW)).lt_of_ne fun h =>
    QuietObstruction.safe_succ hreg U M (h ▸ G) WT (P.active hreg M AW)
  have Bound (z) (R' : Reach a z) : z ≤ t :=
    U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans da).le
      (AW.le.trans WT)) R')
  obtain ⟨l,Top⟩ := bounded_reach_top Bound
  have LT := Bound _ Top.1
  intro F L
  let H := insert d (F.filter (· < a))
  have NE := Finset.insert_nonempty d (F.filter (· < a))
  have X : H.max' NE < a := (Finset.mem_insert.mp (H.max'_mem NE)).elim
    (fun h => h.trans_lt da) (fun m => (Finset.mem_filter.mp m).2)
  obtain ⟨b,h,Pin⟩ := Origins _ X
  let T := {d,a,w,k} ∪ F
  have TL (z) (m : z ∈ T) : z ≤ k := by
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m
    exacts [(da.trans AW).le.trans K.le,AW.le.trans K.le,K.le,le_rfl,L _ m]
  have dT : d ∈ T := by simp [T]
  have aT : a ∈ T := by simp [T]
  have wT : w ∈ T := by simp [T]
  have kT : k ∈ T := by simp [T]
  obtain ⟨f,D,_,fw,_,fk,Low⟩ := compress_through_successor hreg U Pin Q M Rows
    e V s R Y AW WY Md Marks Wm First K KY Top LT (Top.2 Ka) aT kT TL
  have fd := D.fix _ dT Pin.low
  have fa := Low _ aT AW
  have df := fd.symm.trans_lt (D.mono _ dT _ aT da)
  have X' := P.map D aT wT kT
  have R' := X'.reach.lower fa.le fw
  have M' := (ChainActive.before hreg (.inr M) R' df.le).resolve_left df.ne'
  have F' := fa.trans_le fw
  have I := source_row_forces_pin_step hreg U X' df.le F' (fk.trans LT)
    (Rows _ fa (no_step_of_reach R' fa) M')
  have A : PosCopy (x n) a T f := by
    refine ⟨D.mono,?_,D.bound,D.keep⟩
    intro z m za
    apply D.fix _ m
    exact lt_of_le_of_lt (H.le_max' _ (by
      simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl)|m
      exacts [Finset.mem_insert_self _ _,(lt_irrefl _ za).elim,(AW.not_gt za).elim,
        ((AW.trans K.lt).not_gt za).elim,Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,za⟩)])) h
  obtain ⟨g,J,W,K'⟩ := tighten_last_pair hreg U A wT kT K TL Low
    (X'.active hreg M' F') I (fk.trans LT) (Reach.lower Top.1 (fw.trans I.le) fk) fw G PW
  exact ⟨g,J.restrict Finset.subset_union_right,W,K'⟩

#print axioms tighten_last_pair
#print axioms interior_adjacent_copies

end LogicUnity.CrossRepo.JointPinsClosure
