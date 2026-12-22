import LogicUnity.CrossRepo.JointPinsClosureHingeLocalMark

/-!
# Full agreement and source marks for inactive inputs below the exceptional roof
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
variable {a b c d p q t : Ω} {n : ℕ} {x y z : ℕ → Ω}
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

variable (U : QuietObstruction q d t δ) (D : SealedInterior d a w k c t)
  (Rows : ∀ u < a, ¬Step u → AnyMotion (botElem hreg) d u → SourceRow (botElem hreg) d u t δ)
  (M : AnyMotion (botElem hreg) d p)
  (e : E n x y) (V : y n < c) (s : i < n)
  (R : Reach p (y i)) (N : ¬AnyMotion (botElem hreg) d (y i))
include hreg U D Rows M e V s R N

/-- Along with the row and the active source, reflect the finite
test excluding activity of the proper input. The copied source is
below a, and the copied row cannot escape there. -/
theorem SealedInterior.agree_inside :
    ∀ m ≤ n, x m ≤ p → x m = y m := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have od := (botElem_le hreg _).trans_lt U.limit.1
  have dp := M.choose_spec.1
  have py := (reach_le R).lt_of_ne (fun z => N (z ▸ M))
  have Y := e.shape.right _ _ s le_rfl
  have pw := py.trans_le (D.first.le_of_lt (Y.trans_le (D.second.le_of_lt V)))
  obtain ⟨j,K⟩ := exists_covBy_of_noMaxOrder p
  obtain ⟨A,AL,H⟩ := nonmoving_test hreg od (dp.trans py) N
  let G := {o,d,p,j,w} ∪ (A ∪ rowSupport n x y)
  have oG : o ∈ G := by simp [G]
  have dG : d ∈ G := by simp [G]
  have pG : p ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  have I : On G n x y := fun _ h => ⟨Finset.mem_union_right _ (Finset.mem_union_right _
      (mem_rowSupport_left h)),Finset.mem_union_right _ (Finset.mem_union_right _
      (mem_rowSupport_right h))⟩
  obtain ⟨f,P⟩ := E.respond D.longPin G (by
    intro z b
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at b
    have pc := py.trans (Y.trans V)
    rcases b with (rfl|rfl|rfl|rfl|rfl)|b|b
    exacts [od.trans (dp.trans pc),dp.trans pc,pc,(le_of_not_gt (K.2 py)).trans_lt (Y.trans V),
      D.first.lt.trans D.second.lt,(AL _ b).trans_lt (Y.trans V),rowSupport_lt_of_roof_lt e V _ b])
  have Q : PosCopy c a G f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have fo := Q.fix _ oG (od.trans D.low)
  have fd := Q.fix _ dG D.low
  have fw : f w = a := P.pin 0 (by decide) wG
  have Z := (M.choose_spec.trim K).map Q oG dG pG (by simp [G])
  rw [fo,fd] at Z
  have A' := H G (fun _ b => by simp [G,b]) _ _ _ Q fo
  have fp := (Q.mono _ pG _ wG pw).trans_eq fw
  have B := I _ s.le
  have J' := Q.mono _ pG _ B.2 py
  have RF : Reach (f p) (f (y i)) := Q.keep _ _ _ R (fun _ _ => ⟨pG,B.2⟩)
  have Row := Rows _ fp (no_step_of_reach RF J') ⟨_,Z⟩
  have E' := Q.keep _ _ _ e I
  have T := (Q.bound _ B.2).le.trans D.bound
  have L := (Q.bound _ (I _ le_rfl).2).trans (D.bound.trans_lt U.base.bound)
  have Md : Marked (Response n (f ∘ x) (f ∘ y) E E) ((f ∘ y) n) d d := by
    by_contra h
    exact A' ⟨_,(QuietObstruction.exceptional hreg U E' L s (Z.1.trans J').le T h).motion⟩
  have Eq := ((Row E' L s J'.le T RF Md).resolve_right fun H => A' H.active).2
  intro m r X
  have P' := I _ r
  have H' := Eq _ r (X.eq_or_lt.elim (fun z => (congrArg f z).le)
    (fun z => (Q.mono _ P'.1 _ pG z).le))
  exact (e.shape.le _ r).eq_or_lt.resolve_right fun h => (Q.mono _ P'.1 _ P'.2 h).ne H'

theorem SealedInterior.inside_mark :
    Marked (Response n x y E E) (y n) p p := by
  have Y := V.le.trans D.bound
  have T := (e.shape.right _ _ s le_rfl).le.trans Y
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra h
    exact N ⟨_,(QuietObstruction.exceptional hreg U e (Y.trans_lt U.base.bound) s
      (M.choose_spec.1.le.trans (reach_le R)) T h).motion⟩
  exact (D.immediate hreg U Rows).mark hreg U M e V Y s R
    (le_of_not_gt fun h => h.not_ge ((reach_le R).trans_eq
      (D.agree_inside hreg U Rows M e V s R N _ s.le h.le).symm)) Md (.inl N)

theorem SealedInterior.inside_row :
    SourceMark d p n x y ∧ ∀ m ≤ n, x m ≤ p → x m = y m :=
  ⟨⟨D.inside_mark hreg U Rows M e V s R N,fun _ P =>
    D.inside_mark hreg U Rows (P.above hreg M) e V s (reach_trans P.reach R) N⟩,
    D.agree_inside hreg U Rows M e V s R N⟩

#print axioms SealedInterior.agree_inside
#print axioms SealedInterior.inside_mark
#print axioms SealedInterior.inside_row

end LogicUnity.CrossRepo.JointPinsClosure
