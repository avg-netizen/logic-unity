import LogicUnity.CrossRepo.JointPinsClosureSeamGap
import LogicUnity.CrossRepo.JointPinsClosurePairReach
import LogicUnity.CrossRepo.JointPinsClosureBeforePromote
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyInteriorTop
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyCompress

/-!
# Lowering an active pair on a common reach interval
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

theorem reach_terminal (R : Reach a v) : TerminalLift a v := by
  intro n x y e V
  have B (z) (m : z ∈ rowSupport n x y) : z ≤ a := by
    rcases Finset.mem_union.mp m with m|m <;>
      obtain ⟨i,j,rfl⟩ := Finset.mem_image.mp m <;>
      have g := Nat.le_of_lt_succ (Finset.mem_range.mp j)
    · exact (e.shape.le _ g).trans (g.eq_or_lt.elim
        (fun t => (congrArg y t).le.trans V) (fun t => (e.shape.right _ _ t le_rfl).le.trans V))
    exact g.eq_or_lt.elim (fun t => (congrArg y t).le.trans V)
      (fun t => (e.shape.right _ _ t le_rfl).le.trans V)
  have O : OrderOn (rowSupport n x y) id := fun _ _ _ _ h => h
  exact (top_iff O B (fun _ h => ⟨mem_rowSupport_left h,mem_rowSupport_right h⟩)
    (show Reach (id a) v from R)).mpr e

/-- Without a proper pin in the pair, shorten both terminal values
using reach from the new first point. -/
theorem PairDrop.unpinned_below (D : PairDrop F f j k r s') (U : Reach r k)
    (e : E n x y) (m : On F n x y) (b : y n ≤ k)
    (A : ∀ i < n, y i < j) : E n (f ∘ x) (f ∘ y) := by
  have R := U.lower D.bot.le ((le_of_not_gt (D.bot.2 D.lt)).trans D.top.le)
  classical
  have H := image_shape e.shape D.order m
  have Q (B : At n x y (f (x n)) (f (y n))) : E n (f ∘ x) (f ∘ y) := by
    apply E.congr B
    · intro i h
      rcases h.eq_or_lt with rfl|h
      · exact Function.update_self ..
      rw [Function.update_of_ne h.ne]
      exact (D.fix _ (m _ h.le).1 ((e.shape.le _ h.le).trans_lt (A _ h))).symm
    intro i h
    rcases h.eq_or_lt with rfl|h
    · exact Function.update_self ..
    rw [Function.update_of_ne h.ne]
    exact (D.fix _ (m _ h.le).2 (A _ h)).symm
  have X := e.shape.le _ le_rfl
  rcases lt_or_ge (y n) j with T|T
  · apply Q
    rw [D.fix _ (m _ le_rfl).1 (X.trans_lt T),D.fix _ (m _ le_rfl).2 T]
    exact At.source e
  have Z := D.limits T b
  rcases lt_or_ge (x n) j with K|K
  · apply Q
    have Y := D.fix _ (m _ le_rfl).1 K
    exact e.weaken Y.ge (H.le _ le_rfl) Z.2
      (fun _ i => (D.small _ (m _ i.le).2 (A _ i)).trans_le Z.1) (.inr Y)
  have P (l : ∀ i < n, x i = y i) : E n (f ∘ x) (f ∘ y) := by
    have rf : Reach ((f ∘ x) n) (f (y n)) := D.rise R K X b
    refine ((E.refl H.left).lift rf).congr (fun _ _ => rfl) ?_
    intro i h
    rcases h.eq_or_lt with rfl|h
    · exact Function.update_self ..
    rw [Function.update_of_ne h.ne]
    exact congrArg f (l _ h)
  rcases (Nat.zero_le n).eq_or_lt with l|l
  · exact P (by omega)
  exact Q (shorten_terminal e l (U.lower (D.lt.le.trans T) b) (D.lt.le.trans K)
    (fun _ i => D.small _ (m _ i.le).2 (A _ i)) (D.limits K (X.trans b)).1 (H.le _ le_rfl) Z.2)

/-- All proper entries before an active input are unchanged, even
when that input itself moves. -/
theorem prior_active_input (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d j) (B : j ≤ t)
    (e : E n x y) (V : y n < δ) (s : i < n) (Y : y i = j) :
    ∀ z < i, x z = y z := by
  have H : E i x y := e.restrict (φ:=id) (fun _ _ h _ => h) rfl s.le
  have A := U.quiet_at hreg M.choose_spec B
  have T := U.base.fixed _ _ _ e V i s
    ((U.limit.1.trans M.choose_spec.1).le.trans_eq Y.symm) (Y.le.trans B)
  intro z l
  rcases le_total (x z) q with h|h
  · exact T.lock e (l.trans s) h
  exact A _ _ _ H Y z l h

/-- Collapse an adjacent pair above all other test points. The two
active levels need only lie on the same reach interval. -/
theorem PairDrop.active_keep (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d j) (B : k ≤ t) (Q : PairDrop F f j k z' s')
    (R : Reach z' k) (e : E n x y) (m : On F n x y) (L : y n ≤ k) :
    E n (f ∘ x) (f ∘ y) := by
  have T := reach_terminal (R.lower Q.lt.le Q.top.le)
  by_cases G : ∃ i < n, j ≤ y i
  · obtain ⟨i,l,p⟩ := G
    have H := e.shape.right _ _ l le_rfl
    have Y := le_antisymm (Q.top.le_of_lt (H.trans_le L)) p
    have W := le_antisymm L (le_of_not_gt (Q.top.2 (p.trans_lt H)))
    rcases ((e.shape.le _ l.le).trans_eq Y).eq_or_lt with X|X
    · have P := prior_active_input hreg U M (Q.top.le.trans B) e
        (L.trans_lt (B.trans_lt U.base.bound)) l Y
      have M := le_antisymm ((e.shape.le _ le_rfl).trans L)
        (le_of_not_gt (Q.top.2 (X.symm.trans_lt (e.shape.left _ _ l le_rfl))))
      refine (E.refl (image_shape e.shape Q.order m).left).congr (fun _ _ => rfl) ?_
      intro h r
      apply congrArg f
      rcases r.eq_or_lt with rfl|r
      · exact M.trans W.symm
      rcases lt_trichotomy h i with a|rfl|a
      · exact P _ a
      · exact X.trans Y.symm
      exact (Q.top.2 (p.trans_lt (e.shape.right _ _ a r.le))
        ((e.shape.right _ _ r le_rfl).trans_le L)).elim
    exact Q.moved T e m W l Y X
  push Not at G
  exact Q.unpinned_below R e m L G

#print axioms reach_terminal
#print axioms PairDrop.unpinned_below
#print axioms prior_active_input
#print axioms PairDrop.active_keep

end LogicUnity.CrossRepo.JointPinsClosure
