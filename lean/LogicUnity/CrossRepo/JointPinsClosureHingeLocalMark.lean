import LogicUnity.CrossRepo.JointPinsClosureHingeFreePair

/-!
# The first marked point above an active source is forced to the end of the row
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

/-- No interior first mark is possible when the source reaches the
successor of the marked point, or the input moves. -/
theorem ImmediateBelow.first (U : QuietObstruction q d t δ) (L : ImmediateBelow (o) d c)
    (M : AnyMotion (o) d p) (e : E n x y) (V : y n < c) (B : y n ≤ t)
    (s : i < n) (R : Reach p (y i)) (X : p ≤ x i)
    (Md : Marked (Response n x y E E) (y n) d d)
    (pv : p < v) (vl : v ≤ y i)
    (W : Marked (Response n x y E E) (y n) p v)
    (Min : ∀ z, p ≤ z → z < v → ¬Marked (Response n x y E E) (y n) p z)
    (K : v ⋖ j) (Room : j ≤ y i ∨ x i < y i ∨ Reach p j) : y n ≤ j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra! J
  obtain ⟨l,H⟩ := exists_covBy_of_noMaxOrder j
  have dp := M.choose_spec.1
  have od := (botElem_le hreg _).trans_lt U.limit.1
  have op := od.trans dp
  have Y := e.shape.right _ _ s le_rfl
  have D := row_system hreg e s op (R.lower X (e.shape.le _ s.le))
  have N := D.rise pv vl W Min K
  have Act := moves_chain hreg M ⟨_,N⟩
  obtain ⟨b,P⟩ := exists_covBy_of_noMaxOrder p
  have vb := le_of_not_gt (P.2 pv)
  have bv := vb.lt_of_ne fun h => QuietObstruction.safe_succ hreg U M (h ▸ P)
    (vl.trans (Y.le.trans B)) Act
  have lc := (le_of_not_gt (H.2 J)).trans_lt V
  refine (L M (R.lower pv.le vl) (motion_of_tight_pairs hreg K H pv op ?_) lc).2 K.lt H.lt
  intro F LF
  obtain ⟨A,AL,AT⟩ := Md
  obtain ⟨S',SL,ST⟩ := W
  let T := {o,d,p,v,j,y i} ∪ (A ∪ (S' ∪ F))
  obtain ⟨G,f,Q,I,Low⟩ := D.compress_to pv vl Min (F:=T) (by
    intro z h
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with (rfl|rfl|rfl|rfl|rfl|rfl)|h|h|h
    exacts [op.trans (pv.trans (K.lt.trans J)),dp.trans (pv.trans (K.lt.trans J)),
      pv.trans (K.lt.trans J),K.lt.trans J,J,Y,AL _ h,SL _ h,(LF _ h).trans_lt J])
  have oG : o ∈ G := I (by simp [T])
  have dG : d ∈ G := I (by simp [T])
  have pG : p ∈ G := I (by simp [T])
  have vG : v ∈ G := I (by simp [T])
  have jG : j ∈ G := I (by simp [T])
  have yG : y i ∈ G := I (by simp [T])
  have P' := D.copy _ _ Q
  have fo := D.start _ _ Q oG
  have Z := N.map P' oG pG vG jG
  rw [fo] at Z
  have fd := AT _ _ Q (fun _ h => I (by simp [T,h]))
  have df := fd.trans_lt (P'.mono _ dG _ pG dp)
  have fv := ST _ _ Q (fun _ h => I (by simp [T,h]))
  have fp := Low _ (by simp [T]) pv
  have RF : Reach (f p) (f v) := P'.keep _ _ _ (R.lower pv.le vl) (fun _ _ => ⟨pG,vG⟩)
  have Mf := (ChainActive.before hreg (.inr M) (RF.lower fp.le fv) df.le).resolve_left df.ne'
  have Mv := moves_chain hreg Mf ⟨_,Z⟩
  have fc := (P'.bound _ jG).trans_le (e.shape.le _ le_rfl)
  have Step' := L Mf RF Z (fc.trans V)
  have X' := Q.pin _ s.le yG
  have fv' := (vl.eq_or_lt.elim (fun h => (congrArg f h).le)
    (fun h => (P'.mono _ vG _ yG h).le)).trans_eq X'
  have PJ := fv.trans Step'.le
  have R' : Reach p (f j) := by
    rcases Room with h|h|h
    · exact R.lower PJ (((h.eq_or_lt.elim (fun h => (congrArg f h).le)
        (fun h => (P'.mono _ jG _ yG h).le)).trans_eq X').trans (e.shape.le _ s.le))
    · exact R.lower PJ (le_of_not_gt (Step'.2 (fv'.trans_lt h)))
    rcases le_or_gt j (y i) with h'|h'
    · exact R.lower PJ (((h'.eq_or_lt.elim (fun t => (congrArg f t).le)
        (fun t => (P'.mono _ jG _ yG t).le)).trans_eq X').trans (e.shape.le _ s.le))
    exact h.lower PJ (le_of_not_gt (Step'.2 ((fv'.trans (e.shape.le _ s.le)).trans_lt h')))
  let F' := {o,v,j} ∪ F
  have Inc : F' ⊆ T := by
    intro z h
    simp only [F',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with (rfl|rfl|rfl)|h <;> simp [T, *]
  have U' (z) (h : z ∈ F') : z ≤ j := by
    simp only [F',Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with (rfl|rfl|rfl)|h
    exacts [botElem_le hreg _,K.le,le_rfl,LF _ h]
  obtain ⟨g,E,Gv,_,Same⟩ := tighten_last_pair_at hreg U (P'.restrict (Inc.trans I)) op.le
    (by simp [F']) (by simp [F']) K U' (fun _ h => Low _ (Inc h)) Mv Step' (fc.le.trans B) R' fv P bv
  exact ⟨g,E.restrict Finset.subset_union_right,(Same _ (by simp [F']) (op.trans pv)).trans fo,Gv⟩

/-- At an inactive input the end case is impossible already for
the first mark, since the mark would give a motion to an active point. -/
theorem ImmediateBelow.mark (U : QuietObstruction q d t δ) (L : ImmediateBelow (o) d c)
    (M : AnyMotion (o) d p) (e : E n x y) (V : y n < c) (B : y n ≤ t)
    (s : i < n) (R : Reach p (y i)) (X : p ≤ x i)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Z : ¬AnyMotion (o) d (y i) ∨ (x i < y i ∧ ¬ y i ⋖ y n)) :
    Marked (Response n x y E E) (y n) p p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have op := (botElem_le hreg _).trans_lt M.choose_spec.1
  have D := row_system hreg e s op (R.lower X (e.shape.le _ s.le))
  obtain ⟨v,⟨l,W⟩,N⟩ := (@wellFounded_lt Ω _ _).has_min
    {v | p ≤ v ∧ Marked (Response n x y E E) (y n) p v} ⟨y i,D.band,D.mark⟩
  have h := le_of_not_gt (N _ ⟨D.band,D.mark⟩)
  rcases l.eq_or_lt with rfl|pv
  · exact W
  have Min : ∀ z, p ≤ z → z < v → ¬Marked (Response n x y E E) (y n) p z :=
    fun z g k H => N _ ⟨g,H⟩ k
  obtain ⟨j,K⟩ := exists_covBy_of_noMaxOrder v
  have A := moves_chain hreg M ⟨_,D.rise pv h W Min K⟩
  have H := L.first hreg U M e V B s R X Md pv h W Min K
  rcases h.eq_or_lt with r|r
  · obtain rfl := r
    rcases Z with z|z
    · exact (z A).elim
    exact (z.2 ⟨D.high,fun u l h => K.2 l (h.trans_le (H (.inr (.inl z.1))))⟩).elim
  exact (H (.inl (le_of_not_gt (K.2 r))) |>.not_gt ((le_of_not_gt (K.2 r)).trans_lt D.high)).elim

#print axioms ImmediateBelow.mark
#print axioms ImmediateBelow.first

end LogicUnity.CrossRepo.JointPinsClosure
