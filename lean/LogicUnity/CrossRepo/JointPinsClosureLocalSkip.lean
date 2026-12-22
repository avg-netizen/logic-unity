import LogicUnity.CrossRepo.JointPinsClosureLocalThrough

/-!
# Omitting the first protected interval from later repairs

The induction of LocalRepair needs only the earlier sources reaching its
root. In both recursive calls the new root reaches l and hence the old root.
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
variable {a b c d p q t : Ω} {n : ℕ} {m s : Ω} {x y z : ℕ → Ω}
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
open DotJointPinsReachLimitWeakBasePlan DotJointPinsReachLimitWeakBandLower
  DotJointPinsReachLimitWeakBandRepair
variable {a₀ : Ω}
open DotJointPinsReachLimitCofinalDirect DotJointPinsReachLimitOutgoingHorizon
  DotJointPinsReachLimitGeneralRepair DotJointPinsReachLimitRows
open DotJointPinsReachLimitOriginStopGeometry DotJointPinsReachLimitCapObstruction
  DotJointPinsReachLimitGeometryStopFrontier DotJointPinsReachLimitHeight
  DotJointPinsReachLimitParentHorizonTest DotJointPinsReachLimitLocalFixedStamp
  DotJointPinsReachLimitHighTopRespond DotJointPinsReachLimitRemoteHorizonCore

theorem repair_from_reaching_sources (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t) (Lκ : l < κ)
    (RS : SourceRow (o) d u t κ)
    (Rows : SourceRowsBefore (o) d u t κ) :
    WeakBandPlans (o) d d u k l c t κ := by
  classical
  suffices H : ∀ c u, AnyMotion (o) d u → SourceRow (o) d u t κ →
      SourceRowsBefore (o) d u t κ →
      Reach u l →
      ∀ k, u ⋖ k → k ≤ l → WeakBandPlans (o) d d u k l c t κ by
    exact H c u M RS Rows R k K KL
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro u
    induction u using WellFoundedLT.induction with
    | ind u iv =>
      intro M RS Rows R K₀ K KL
      have Sm : ∀ z < c, WeakBandPlans (o) d d u K₀ l z t κ :=
        fun _ L => ih _ L _ M RS Rows R _ K KL
      have Lp : EarlierWeakBandPlans (o) d d u l c t κ := by
        intro a L _ Ma Ra k K KL
        exact iv _ L Ma (Rows L Ma (Ra.lower L.le (reach_le R)))
          (fun _ m X T => Rows (m.trans L) X (reach_trans T (Ra.lower L.le (reach_le R))))
          Ra _ K KL
      by_cases Q : ReachCofinal u u
      · exact local_cofinal_weak_band_from_rows hreg U M M.choose_spec.1 Q K KL R T Lκ RS Rows
          (local_marked_fix_from_smaller_plans hreg U M RS Rows K T Lκ R (fun _ L => (Sm _ L).standard)) Lp
      by_cases P : IncomingPin d u
      · obtain ⟨b,Pin⟩ := P
        rcases greatest_or_cofinal_origins hreg Pin with ⟨b,B,Max⟩|C
        · have Old : ∀ z < c, EarlierRepairPlans (o) d u l z t κ := by
            intro z Z a L Ma Ra k K KL
            exact (ih _ Z _ Ma (Rows L Ma (Ra.lower L.le (reach_le R)))
              (fun _ m X T => Rows (m.trans L) X (reach_trans T (Ra.lower L.le (reach_le R))))
              Ra _ K KL).standard
          exact local_pinned_weak_band_from_rows hreg U M M.choose_spec.1 B B.low K KL R T Lκ RS Rows
            (local_marked_fix_with_greatest_origin hreg U M RS Q B Max Rows K T Lκ R (fun _ L => (Sm _ L).standard) Old) Lp
        exact (Q (fun a L => (C _ L).elim (fun w ⟨r,G⟩ => ⟨w,r,G.lt,G.reach⟩))).elim
      exact local_plain_weak_band hreg U M M.choose_spec.1 Q P K KL R T Lκ RS


/-- Only sources strictly beyond the completed interval can participate
in the repair of the next source. The cutoff κ remains independent. -/
theorem ProtectedThrough.repair (U : QuietObstruction q d t δ)
    (D : ProtectedThrough d b t δ) (G : b < u)
    (M : AnyMotion (o) d u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t) (Lκ : l < κ)
    (RS : SourceRow (o) d u t κ)
    (Rows : ∀ a, b < a → a < u → ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t κ) :
    WeakBandPlans (o) d d u k l c t κ := by
  apply repair_from_reaching_sources hreg U M K KL R T Lκ RS
  intro a L A Y
  have H := lt_of_not_ge fun h => G.not_ge (D.closed A.choose_spec.1 h Y)
  exact Rows _ H L (no_step_of_reach Y L) A

theorem ProtectedThrough.later_move (D : ProtectedThrough d c t δ) (G : c < j)
    (B : d ≤ p) (H : ActualMove z' d p j t δ n i x y) :
    c < x i := by
  by_contra! X
  exact H.move.ne (D.fixed H.row H.bound (G.trans_le H.roof) H.baseMarked H.index
    (B.trans H.parent) X)

include hreg in
theorem ProtectedThrough.earlier_stop (D : ProtectedThrough d c t δ) (G : c < j)
    (B : d ≤ p) (P : p ≤ v) (X : v ≤ c) (C' : j ≤ l) (N : j < l ∨ ¬Step j) :
    ChainStop d p v l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r,K⟩ := exists_covBy_of_noMaxOrder c
  have rl := (le_of_not_gt (K.2 G)).eq_or_lt.elim
    (fun e => e.trans_lt (N.resolve_right fun h => h ⟨_,e ▸ K⟩))
    (fun h => h.trans_le C')
  obtain ⟨A,L,T⟩ := D.stop (B.trans P) X K.lt rl
  exact ⟨A,L,fun {_ _ _} I Q R => (T I Q R).trans B⟩

/-- At the first unpassed path the new interval is strictly below the
target child. The last active parent of that child either is the base
or also lies strictly beyond the interval. -/
theorem gap_after_first_interval (Gap : Subtype.val (iterCore hreg 1) < coreLimit hreg) :
    ∃ q d t δ c p j, δ ≤ Subtype.val (iterCore hreg 1) ∧ LeastObstructionBound δ ∧
      QuietObstruction q d t δ ∧ PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      d < c ∧ ProtectedThrough d c t δ ∧ ImmediateBelow (o) d c ∧
      PathBlock (o) d p t ∧ ReachParent p j ∧ Reach j t ∧ c < j ∧
      (p = d ∨ c < p) ∧
      ∀ ⦃n i x y⦄, ActualMove (o) d p j t δ n i x y → c < x i := by
  obtain ⟨q,d,t,δ,L,J,U,_,Prior,Fail⟩ := first_path_in_gap hreg Gap
  obtain ⟨a,_,M,Early,I,Rows⟩ := unpassed_path_requires_interior hreg U J Fail
  obtain ⟨w,k,c,D⟩ := InteriorE_sealed hreg U M I Rows
  have P := D.protectedThrough hreg U J M Early Rows
  obtain ⟨p,j,B,A,R⟩ := PathBlock.of_quiet hreg U
  have dp := B.last.lower
  have cj := lt_of_not_ge fun h => P.high.not_ge (P.closed (dp.trans_lt A.lt) h R)
  refine ⟨q,d,t,δ,c,p,j,L,J,U,Prior,Fail,D.low.trans_le (reach_le D.reach),
    P,D.immediate hreg U Rows,B,A,R,cj,?_,fun {_ _ _ _} => P.later_move cj dp⟩
  exact dp.eq_or_lt.elim (fun e => .inl e.symm)
    (fun h => .inr (lt_of_not_ge fun pc => P.high.not_ge (P.closed h pc B.last.reaches)))

#print axioms gap_after_first_interval
#print axioms repair_from_reaching_sources
#print axioms ProtectedThrough.repair
#print axioms ProtectedThrough.later_move
#print axioms ProtectedThrough.earlier_stop

end LogicUnity.CrossRepo.JointPinsClosure
