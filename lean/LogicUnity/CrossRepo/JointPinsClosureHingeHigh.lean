import LogicUnity.CrossRepo.JointPinsClosureHingeHold

/-!
# Every high moving coordinate lies strictly above the exceptional roof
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

/-- The roof cannot be t. The high witness has copies fixing t
and moving one proper entry. -/
theorem SealedInterior.strict (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d a) (D : SealedInterior d a w k c t) : c < t := by
  refine D.bound.lt_of_ne fun h => ?_
  subst c
  obtain ⟨_,_,_,i,e,H,V,s,G,m,Y⟩ := QuietObstruction.high_witness U
  refine m.ne (D.hold hreg (D.quiet hreg U M) U.limit.1 e s (U.limit.1.trans G)
    (m.le.trans Y) ?_)
  intro F L
  obtain ⟨f,P,fq,fy,ft,_⟩ := U.minimal.local_copy hreg U.base e H V s
    (U.limit.1.trans G) m Y (insert _ F) (fun _ l => (Finset.mem_insert.mp l).elim
      (fun h => h.le.trans Y) (L _))
  exact ⟨f,P,fq,fy,ft⟩

/-- The first start after d reaching the sealed endpoint has an
ordinary moving window. Its parent is d, and it lies at or before a. -/
theorem SealedInterior.entry (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (D : SealedInterior d a w k c t)
    (Early : EarlierSourceGeometry (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ) :
    ∃ r, r ≤ a ∧ Reach r c ∧ MovingWindow (o) d d r t δ := by
  obtain ⟨r,g,Z,R⟩ := first_reaching D.low
  have H := reach_le R
  have E := H.trans (reach_le D.reach)
  have B := E.trans D.bound
  have A : ReachParent d r := ⟨g,(U.limit.reach hreg U.lt.le).2.lower g.le B,Z⟩
  exact ⟨r,H,reach_trans R D.reach,moving_window_of_rows hreg U J (.inl rfl) A B
    (fun _ v => Early _ (v.trans_le H)) (fun _ v => Rows _ (v.trans_le H))⟩

/-- At the high witness every movement happens strictly beyond
the whole sealed interval. A marked d cannot rise inside it because
the high response also preserves reach to t. -/
theorem SealedInterior.high (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (M : AnyMotion (o) d a)
    (D : SealedInterior d a w k c t) (Early : EarlierSourceGeometry (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (H : t < x n) (V : y n < δ) (s : i < n)
    (G : d < x i) (m : x i < y i) (Y : y i ≤ t) : c < x i := by
  classical
  have W := H.trans_le (e.shape.le _ le_rfl)
  have R := (U.limit.reach hreg U.lt.le).2
  have L := U.limit.1.trans G
  have Z := (U.minimal.local_lower hreg U.base e H V s L m Y).1
  have Mark : Marked (Response n x y E E) (y n) d d := by
    by_contra N
    exact (U.immediate hreg (QuietObstruction.exceptional hreg U e V s
      (G.trans m).le Y N).motion).2 Z W
  obtain ⟨r,_,Rc,B⟩ := D.entry hreg U J Early Rows
  have RX : r ≤ x i := by
    refine le_of_not_gt fun k => ?_
    have A : SourceMark d d n x y := ⟨Mark,fun _ P => (P.lt.not_ge P.low.le).elim⟩
    have E' := B.bound.trans_lt W
    rcases B.fixed_or_escape hreg U J e V E'.le (.inl E') s G.le k
        (R.lower (G.trans m).le Y) Y Mark A with E'|X
    exacts [m.ne E',X.step.2 Z W]
  by_contra! X
  refine m.ne (D.hold hreg (D.quiet hreg U M) U.limit.1 e s L X ?_)
  intro F FL
  have CT := D.strict hreg U M
  obtain ⟨B',BL,BT⟩ := D.roof_test hreg U M Rows
  let Z' := insert q (B'.filter (· < d))
  have NE := Finset.insert_nonempty q (B'.filter (· < d))
  have J' : Z'.max' NE < d := (Finset.mem_insert.mp (Z'.max'_mem NE)).elim
    (fun h => h.trans_lt U.limit.1) (fun m => (Finset.mem_filter.mp m).2)
  obtain ⟨p,zp,pd,_,Reg⟩ := U.limit.2 _ J'
  have qp := (Z'.le_max' _ (Finset.mem_insert_self _ _)).trans_lt zp
  obtain ⟨A,AL,AT⟩ := Mark
  let T := {q,d,r,c,t,y i} ∪ (A ∪ (B' ∪ F))
  have dr := B.parent.lt
  obtain ⟨I,f,P,N,E',ft⟩ :=
    DotJointPinsReachLimitHighTopRespond.high_respond_fixing_region_top hreg U.minimal Reg
      e H V s (pd.trans G) m Y T (by
        intro z h
        simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with (rfl|rfl|rfl|rfl|rfl|rfl)|h|h|h
        exacts [U.base.lt.trans W,U.lt.trans W,B.bound.trans_lt W,CT.trans W,W,Y.trans_lt W,
          AL _ h,(BL _ h).trans_lt (CT.trans W),(FL _ h).trans_lt (CT.trans W)])
  have dI : d ∈ I := E' (by simp [T])
  have rI : r ∈ I := E' (by simp [T])
  have cI : c ∈ I := E' (by simp [T])
  have tI : t ∈ I := E' (by simp [T])
  have yI : y i ∈ I := E' (by simp [T])
  have fy := P.pin _ s.le yI
  have fr := (N.mono _ rI _ yI (RX.trans_lt m)).trans_eq fy
  have fd := AT _ _ P (fun _ l => E' (by simp [T,l]))
  have RT : Reach (f d) t := ft ▸ N.keep _ _ _ R (fun _ _ => ⟨dI,tI⟩)
  have RI : Reach (f r) (f c) := N.keep _ _ _ Rc (fun _ _ => ⟨rI,cI⟩)
  have df := fd.trans_lt (N.mono _ dI _ rI dr)
  have U' := D.test.isolates D.low D.reach df (fr.le.trans X) RI
  have fd' := (fd.eq_or_lt.resolve_right fun h =>
    CT.not_ge (D.test.isolates D.low D.reach h
      ((N.mono _ dI _ rI dr).le.trans (fr.le.trans X)) RT)).symm
  have Q' := N.restrict (show B' ⊆ I from fun _ h => E' (by simp [T,h]))
  have Q'' : PosCopy (x n) d B' f := ⟨Q'.mono,fun _ l h => Q'.fix _ l
    ((Z'.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨l,h⟩))).trans_lt zp),
    Q'.bound,Q'.keep⟩
  have fc := le_antisymm U' (BT _ (Finset.Subset.refl _) _ _ Q'' fd' fd)
  exact ⟨f,(show PosCopy (x n) q I f from
    ⟨N.mono,fun _ l h => N.fix _ l (h.trans qp),N.bound,N.keep⟩).restrict
      (fun _ l => E' ((Finset.mem_insert.mp l).elim (fun h => by simp [T,h])
        (fun h => by simp [T,h]))),N.fix _ (E' (by simp [T])) qp,fy,fc⟩

#print axioms SealedInterior.strict
#print axioms SealedInterior.entry
#print axioms SealedInterior.high

end LogicUnity.CrossRepo.JointPinsClosure
