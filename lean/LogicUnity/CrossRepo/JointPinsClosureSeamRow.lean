import LogicUnity.CrossRepo.DotJointPinsReachLimitIntegratedEFrontier
import LogicUnity.CrossRepo.DotJointPinsReachLimitLandingPrefixRepair
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyRepair
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyLeastCase
import LogicUnity.CrossRepo.JointPinsClosureRootHigh
import LogicUnity.CrossRepo.JointPinsClosureRootGuardFix
import LogicUnity.CrossRepo.JointPinsClosureMixed

/-!
# Fixing a marked row across a reach-parent interval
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

/-- Any earlier pin ending at this child starts in the parent's prefix. -/
theorem origin_before_parent (A : ReachParent p a) (P : PinnedFrom d b a) : b ≤ p :=
  le_of_not_gt fun h => A.gap b h P.lt P.reach

/-- At a noncofinal child the lower end of the interval requiring a
fixed reply can be taken to be its parent. In the pinned case the last
origin suffices. In the plain case we use the guard at the original base. -/
theorem fix_from_parent (U : QuietObstruction q d t δ)
    (D : ChainActive (o) d p) (G : SourceGeometry (o) d p a t δ l)
    (Rows : ∀ v < a, ¬Step v → AnyMotion (o) d v → SourceRow (o) d v t δ)
    (M : AnyMotion (o) d a) (K : a ⋖ k)
    (e : E n x y) (h : k < y n) (yl : y n ≤ l) (s : i < n) (R : Reach a (y i))
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : SourceMark d a n x y) (Eq : ∀ w ≤ n, x w ≤ a → x w = y w)
    (Pin : RootPin p k n x) : FixThrough k n x y := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have KL := h.le.trans yl
  have T := G.bound
  have V := (yl.trans T).trans_lt U.base.bound
  have Y := (e.shape.right _ _ s le_rfl).le.trans (yl.trans T)
  have NC := G.parent.no_cofinal
  have SB : SourceRowsBefore (o) d a t δ := fun _ L A R => Rows _ L (no_step_of_reach R L) A
  obtain ⟨w,sw,pw,wk⟩ := Pin
  by_cases P : IncomingPin d a
  · obtain ⟨b,B⟩ := P
    rcases greatest_or_cofinal_origins hreg B with ⟨b,B,Max⟩|Cof
    · have Sm : ∀ z < δ, RepairPlans (o) d a k l z t δ :=
        fun _ _ => repair_from_rows_only hreg U M K KL G.top.1 T G.row Rows
      have Low : ∀ z < δ, EarlierRepairPlans (o) d a l z t δ := by
        intro z _ v L Av Rv r K' RL
        exact repair_from_rows_only hreg U Av K' RL Rv T
          (Rows _ L (no_step_of_reach Rv (K'.lt.trans_le RL)) Av)
          (fun _ m => Rows _ (m.trans L))
      exact marked_fix_with_greatest_origin hreg U M G.row NC B Max SB K T G.top.1 Sm Low
        e h V yl s R Y V Md Marks Eq ⟨w,sw,(origin_before_parent G.parent B).trans pw,wk⟩
    obtain ⟨b,hb,Pb⟩ := Cof _ G.parent.lt
    exact (hb.not_ge (origin_before_parent G.parent Pb)).elim
  have A := (G.row.plain hreg P NC).restrict M.choose_spec.1.le G.top.1
    (T.trans_lt U.base.bound) T (.inr K) (QuietObstruction.safe_succ hreg U M K (KL.trans T))
  obtain ⟨r,W⟩ := exists_covBy_of_noMaxOrder l
  exact A.fix_below hreg U T r (fun _ => W.le_of_lt) e h (yl.trans_lt W.lt) s
    (reach_le R) Md ⟨w,sw,D.low.trans pw,wk⟩

/-- A marked row survives the restoration of any cut between parent and
child, even if the reply need only preserve the prefix below the parent. -/
theorem marked_parent_restore (U : QuietObstruction q d t δ)
    (D : ChainActive (o) d p) (G : SourceGeometry (o) d p a t δ l)
    (Rows : ∀ v < a, ¬Step v → AnyMotion (o) d v → SourceRow (o) d v t δ)
    (M : AnyMotion (o) d a)
    (e : E n x y) (m : On F n x y) (P : PosCopy a p F f)
    (B : b ∈ F) (L : b < a) (Z : b ≤ f b)
    (yl : y n ≤ l) (s : i < n) (R : Reach a (y i))
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : SourceMark d a n x y) (Eq : ∀ w ≤ n, x w ≤ a → x w = y w) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder a
  have V := L.trans ((reach_le R).trans_lt (e.shape.right _ _ s le_rfl))
  have Same := source_agrees_through_next K e Marks Eq
  rcases le_or_gt (y n) k with h|h
  · have Y (w) (v : w ≤ n) : x w = y w := Same _ v ((e.shape.le _ v).trans
      (v.eq_or_lt.elim (fun z => (congrArg y z).le.trans h)
        (fun z => (e.shape.right _ _ z le_rfl).le.trans h)))
    exact (E.refl (image_shape e.shape (restore_order P.mono B Z) m).left).congr
      (fun _ _ => rfl) (fun _ v => congrArg _ (Y _ v))
  apply keep_root_pin hreg e m P B Z V (fun _ v x => Eq _ v (x.trans L.le))
  rintro ⟨w,sw,pw,wb⟩ A H
  obtain ⟨g,Q,J⟩ := fix_from_parent hreg U D G Rows M K e h yl s R Md Marks Eq
    ⟨w,sw,pw,wb.trans (L.le.trans K.le)⟩ A H
  exact ⟨g,Q,fun _ m b' => J _ m (b'.trans (L.le.trans K.le))⟩

#print axioms origin_before_parent
#print axioms fix_from_parent
#print axioms marked_parent_restore

end LogicUnity.CrossRepo.JointPinsClosure
