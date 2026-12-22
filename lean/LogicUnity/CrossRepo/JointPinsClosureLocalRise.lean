import LogicUnity.CrossRepo.JointPinsClosureLocalHorizon
import LogicUnity.CrossRepo.JointPinsClosureLocalPrefix

/-!
# Forced rise of the parent in the local problem

Below κ the landing, rise and first-pass proofs of A-R2362–2363 use
only the bounded prefix, horizon and stop lemmas. The only comparison
required with the ambient roof is κ ≤ δ.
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

section

variable (U : QuietObstruction q d t δ) (Cap : κ ≤ δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t κ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t κ)
  (H : ActualMove (botElem hreg) d p j t κ n i x y)

include hreg U Cap A D B J Early H in
/-- The inactive cap in the landing argument is strictly below j.
The window roof itself is therefore enough to force activity. -/
theorem local_internal_landing (Y : y i < j) :
    ∃ a, p ≤ a ∧ ChainActive (botElem hreg) d a ∧ a ≤ x i ∧ ReachParent a (y i) ∧ Step (y i) := by
  classical
  obtain ⟨r,⟨XR,RY⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {r | x i < r ∧ Reach r (y i)} ⟨y i,H.move,reach_refl _⟩
  have PX := H.parent.trans_lt XR
  have PR := H.reach.lower PX.le (reach_le RY)
  have N : ¬ReachCofinal r r := by
    intro Q
    obtain ⟨a,Xa,AR,R⟩ := Q _ XR
    exact Min _ ⟨Xa,reach_trans R RY⟩ AR
  obtain ⟨a,Pa,Ar⟩ := reach_parent_of_gap hreg PR PX N
  have Ax := le_of_not_gt (fun X => Min _ ⟨X,reach_trans Ar.reach RY⟩ Ar.lt)
  have M : ChainActive (botElem hreg) d a := by
    rcases split_actual_input hreg U A D B Pa (Ax.trans_lt H.left) with W|⟨v,b,Pv,Mv,Vb,Rb,Nb⟩
    · exact W
    have R := reach_trans Rb (reach_trans Ar.reach RY)
    have bX := (reach_le Rb).trans Ax
    have Bj := bX.trans_lt H.left
    obtain ⟨l,G⟩ := Early _ Bj (no_step_of_reach R (bX.trans_lt H.move)) _ Mv Vb
    have Lj : l < j := lt_of_not_ge fun W => A.gap _ (Pv.trans_lt Vb.lt) Bj
      ((show Reach b l from G.top.1).lower Bj.le W)
    have Db := Mv.low.trans_lt Vb.lt
    exact (H.move.ne ((G.row.ordinary hreg Nb Db).local_quiet hreg U J Db Nb G.top
      (Lj.trans_le B) H.row H.bound (H.bound.trans_le Cap) H.index bX (G.top.2 R) (Lj.trans_le H.roof))).elim
  have rj := (reach_le RY).trans_lt Y
  have Sr : Step r := by
    by_contra N
    obtain ⟨_,G⟩ := Early _ rj N _ M Ar
    rcases G.row H.row H.bound H.index (reach_le RY) H.inside RY H.baseMarked with ⟨_,E⟩|Esc
    · exact H.move.ne (E _ H.index.le XR.le)
    obtain ⟨a,L,P,No⟩ := Esc.unmarked
    exact H.noEscape ⟨Esc.step,Esc.active,a,L.trans rj.le,P,No⟩
  have Eq := (reach_le RY).eq_or_lt.resolve_right (fun X => no_step_of_reach RY X Sr)
  exact ⟨a,Pa,M,Ax,Eq ▸ Ar,Eq ▸ Sr⟩

include hreg U A D B Rows H in
theorem local_exact_landing_of_parent (P : ExactSupport d p n x y)
    (pa : p ≤ a) (M : ChainActive (botElem hreg) d a) (X : a ≤ x i) (R : ReachParent a (y i)) :
    ExactSupport d a n x y := by
  classical
  obtain ⟨W,WL,WT⟩ := local_exact_parent_protects_landing_source hreg U A D B Rows H
    pa M X H.move R (reach_refl _)
  intro F FL
  obtain ⟨f,Q,Z,T,E⟩ := P (W ∪ F) (fun _ h => (Finset.mem_union.mp h).elim (WL _) (FL _))
  have fa := WT Q Z Finset.subset_union_left E
  have I : F ⊆ W ∪ F := Finset.subset_union_right
  have Q' := Z.restrict I
  exact ⟨f,⟨Q'.mono,fun _ m => Q.fix _ (I m),fun _ v m => Q.pin _ v (I m),Q'.bound,Q'.keep⟩,Q',T,fa⟩

include hreg U Cap A D B Early Rows H in
theorem local_no_exact_landing (M : ChainActive (botElem hreg) d a) (X : a ≤ x i)
    (R : ReachParent a r) (Y : r ≤ j) (W : x i < r) (L : r ≤ y i)
    (T : Reach a (y i)) (Exact : a ≠ d → ExactSupport d a n x y) : False := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨z,Xz,zr,P⟩ := local_levels_to_child hreg U (H.roof.trans_lt H.bound) Early Rows M R Y X W
  have zy := zr.trans_le L
  by_cases E : a = d
  · exact local_actual_move_cannot_cross_prefix_through_d hreg U Cap A D B Early Rows H E.le Xz zy P
  have Ma := M.resolve_left E
  have Q := actual_move_marks_every_active_source_reaching_output hreg Rows H X Ma T
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder a
  exact local_exact_active_support_excludes_prefix_crossing hreg U Ma (X.trans_lt H.left)
    K Rows H X T Q (Exact E) K.le Xz zy P

include hreg U Cap A D B J Early Rows H in
/-- Every actual move requires its parent to rise. If the landing
is below j, first transport exactness to its own parent. -/
theorem local_no_exact_parent (P : ExactSupport d p n x y) : False := by
  rcases lt_or_ge (y i) j with Y|Y
  · obtain ⟨a,pa,M,X,R,_⟩ := local_internal_landing hreg U Cap A D B J Early H Y
    exact local_no_exact_landing hreg U Cap A D B Early Rows H M X R Y.le H.move le_rfl
      R.reach (fun _ => local_exact_landing_of_parent hreg U A D B Rows H P pa M X R)
  exact local_no_exact_landing hreg U Cap A D B Early Rows H D H.parent A le_rfl H.left Y
    H.reach (fun _ => P)

end

section

variable (U : QuietObstruction q d t δ) (Cap : κ ≤ δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t κ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t κ)
  (H : ActualMove (botElem hreg) d p j t κ n i x y)

include hreg U Cap A D B J Early Rows H

/-- One finite test forces a strict rise in every response fixing the
lower region. Both the image of the base and that of the parent reach
the moved coordinate, on opposite sides of the original parent. -/
theorem local_parent_forced_rise :
    ∃ W : Finset Ω, (∀ z ∈ W, z < y n) ∧
      ∀ ⦃F f⦄, Response n x y E E F f → PosCopy (x n) d F f → W ⊆ F →
        d ≤ f d ∧ f d ≤ p ∧ p < f p ∧ f p < x i ∧ Reach (f p) (x i) := by
  classical
  have N : ¬ExactSupport d p n x y := local_no_exact_parent hreg U Cap A D B J Early Rows H
  unfold ExactSupport at N
  push Not at N
  obtain ⟨F,FL,Fail⟩ := N
  obtain ⟨S₀,SL,ST⟩ := local_geometry_stops_at_every_earlier_output hreg U (H.roof.trans_lt H.bound) A D B Early Rows
    H.parent H.left H.roof H.openRoof
  obtain ⟨X,XL,XT⟩ := H.baseMarked
  obtain ⟨Y,YL,YT⟩ := H.parentMarked.here
  let W := {d,p,y i} ∪ (F ∪ (S₀ ∪ (X ∪ Y)))
  have roof := H.row.shape.right _ _ H.index le_rfl
  have py := H.parent.trans_lt H.move
  have dy := D.low.trans_lt py
  refine ⟨W,?_,?_⟩
  · intro z m
    simp only [W,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m|m|m|m
    exacts [dy.trans roof,py.trans roof,roof,FL _ m,SL _ m,XL _ m,YL _ m]
  intro G f R P I
  have dg : d ∈ G := I (by simp [W])
  have pg : p ∈ G := I (by simp [W])
  have yg : y i ∈ G := I (by simp [W])
  have fy := R.pin _ H.index.le yg
  have fd := XT _ _ R (fun _ m => I (by simp [W,m]))
  have fp := YT _ _ R (fun _ m => I (by simp [W,m]))
  have Rd : Reach (f d) (x i) := fy ▸ P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower dy.le H.inside) (fun _ _ => ⟨dg,yg⟩)
  have Rp : Reach (f p) (x i) := fy ▸ P.keep _ _ _ H.reach (fun _ _ => ⟨pg,yg⟩)
  have Stop := ST (fun _ m => I (by simp [W,m])) P Rd
  have Sub : F ⊆ G := fun _ m => I (by simp [W,m])
  have Q := P.restrict Sub
  have Resp : Response n x y E E F f :=
    ⟨Q.mono,fun _ m => R.fix _ (Sub m),fun _ h m => R.pin _ h (Sub m),Q.bound,Q.keep⟩
  exact ⟨fd,Stop,fp.lt_of_ne (fun e => Fail f Resp Q fd e.symm),
    (P.mono _ pg _ yg py).trans_eq fy,Rp⟩

theorem local_surviving_parent_active : AnyMotion (o) d p := by
  obtain ⟨F,L,T⟩ := local_parent_forced_rise hreg U Cap A D B J Early Rows H
  obtain ⟨f,R,P,_⟩ := U.local_respond H.row (H.bound.trans_le Cap) H.index
    (D.low.trans (H.parent.trans H.move.le)) H.inside H.baseMarked F L
  obtain ⟨_,v,g,_⟩ := T R P (fun _ m => m)
  exact D.resolve_left (fun e => g.not_ge ((congrArg f e).le.trans v))

end

section

variable (U : QuietObstruction q d t δ) (Cap : κ ≤ δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t κ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t κ)
  (H : ActualMove (botElem hreg) d p j t κ n i x y)

include hreg U Cap A D B J Early Rows H in
theorem local_first_pass_exists : ∃ r, FirstPass d p r n x y := by
  classical
  obtain ⟨W,WL,WT⟩ := local_parent_forced_rise hreg U Cap A D B J Early Rows H
  have Pass : CanPass d p p n x y := by
    intro F L
    obtain ⟨f,R,P,FD⟩ := U.local_respond H.row (H.bound.trans_le Cap) H.index
      (D.low.trans (H.parent.trans H.move.le)) H.inside H.baseMarked (W ∪ F)
      (fun _ m => (Finset.mem_union.mp m).elim (WL _) (L _))
    exact ⟨f,restrict_positive_reply R P Finset.subset_union_right,P.restrict Finset.subset_union_right,
      FD,(WT R P Finset.subset_union_left).2.2.1⟩
  let X := {a | OriginOrSelf d p a ∧ CanPass d p a n x y}
  obtain ⟨a,⟨O,Pa⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min X ⟨p,.inl rfl,Pass⟩
  refine ⟨a,O,Pa,fun v Pin W => Min _ ⟨.inr ?_,W⟩ Pin.lt⟩
  exact O.elim (fun e => e ▸ Pin) (fun P => pinned_trans hreg Pin P)

include hreg U Cap A D B J Early Rows H in
/-- The same reply realizes the first rise, fixes the moved output,
marks every tested compatible source, and caps all older pin origins. -/
theorem local_first_pass_reply (L : FirstPass d p r n x y) (F : Finset Ω)
    (FL : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      d ≤ f d ∧ f d ≤ p ∧ p ≤ f p ∧ p < f r ∧ f (y i) = x i ∧
      Reach (f r) (x i) ∧ f r < x i ∧
      (∀ z ∈ F, Compatible d z p → AnyMotion (o) d z → z ≤ f z) ∧
      (∀ z ∈ F, PinnedFrom d z r → f z ≤ p) := by
  classical
  obtain ⟨W,WL,WT⟩ := local_parent_forced_rise hreg U Cap A D B J Early Rows H
  obtain ⟨T,TL,TT⟩ := L.cap F
  let Z := F.filter (fun z => Compatible d z p ∧ AnyMotion (o) d z)
  have Marks (z) (m : z ∈ Z) : Marked (Response n x y E E) (y n) z z := by
    obtain ⟨_,C',M⟩ := Finset.mem_filter.mp m
    exact (actual_move_marks_every_active_source_reaching_output hreg Rows H
      (C'.le.trans H.parent) M (reach_trans C'.reach H.reach)).here
  obtain ⟨V,VL,VT⟩ := simultaneous_mark_support Z Marks
  let G := {r,y i} ∪ (F ∪ (W ∪ (T ∪ V)))
  have Ry := reach_trans (L.compatible hreg).reach H.reach
  have Y := H.row.shape.right _ _ H.index le_rfl
  obtain ⟨f,R,P,FD,Fr⟩ := L.pass G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m|m|m|m
    exacts [(reach_le Ry).trans_lt Y,Y,FL _ m,WL _ m,TL _ m,VL _ m])
  obtain ⟨_,D',p',_⟩ := WT R P (fun _ m => by simp [G,m])
  have I : F ⊆ G := fun _ m => by simp [G,m]
  have rG : r ∈ G := by simp [G]
  have yG : y i ∈ G := by simp [G]
  have fy := R.pin _ H.index.le yG
  exact ⟨f,restrict_positive_reply R P I,P.restrict I,FD,D',p'.le,Fr,fy,
    fy ▸ P.keep _ _ _ Ry (fun _ _ => ⟨rG,yG⟩),
    (P.mono _ rG _ yG (((L.compatible hreg).le.trans H.parent).trans_lt H.move)).trans_eq fy,
    fun z m C' M => VT _ _ R (fun _ h => by simp [G,h]) z (Finset.mem_filter.mpr ⟨m,C',M⟩),
    TT R P FD (fun _ m => by simp [G,m])⟩

end

#print axioms local_internal_landing
#print axioms local_exact_landing_of_parent
#print axioms local_no_exact_landing
#print axioms local_no_exact_parent
#print axioms local_parent_forced_rise
#print axioms local_surviving_parent_active
#print axioms local_first_pass_exists
#print axioms local_first_pass_reply

end LogicUnity.CrossRepo.JointPinsClosure
