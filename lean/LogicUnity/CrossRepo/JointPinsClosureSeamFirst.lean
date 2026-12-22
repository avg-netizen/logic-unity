import LogicUnity.CrossRepo.JointPinsClosureSeamRise

/-!
# The least pin origin that can cross a moving parent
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

/-- The image of r can be put strictly above p on every finite test. -/
def CanPass (d p r : Ω) (n : ℕ) (x y : ℕ → Ω) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ d ≤ f d ∧ p < f r

structure FirstPass (d p r : Ω) (n : ℕ) (x y : ℕ → Ω) : Prop where
  site : OriginOrSelf d p r
  pass : CanPass d p r n x y
  prior : ∀ z, PinnedFrom d z r → ¬CanPass d p z n x y

theorem FirstPass.compatible (L : FirstPass d p r n x y) (hreg : OmegaRegular Ω) :
    Compatible d r p := L.site.elim (fun e => e.symm ▸ Compatible.refl _ _)
      (Compatible.origin hreg)

theorem FirstPass.active (L : FirstPass d p r n x y) (M : AnyMotion (o) d p) :
    AnyMotion (o) d r := L.site.elim (fun e => e.symm ▸ M) (fun P => P.above hreg M)

theorem restrict_positive_reply {G : Finset Ω} (R : Response n x y E E G f)
    (P : PosCopy (x n) d G f) (I : F ⊆ G) : Response n x y E E F f :=
  ⟨(P.restrict I).mono,fun _ m => R.fix _ (I m),fun _ h m => R.pin _ h (I m),
    (P.restrict I).bound,(P.restrict I).keep⟩

theorem FirstPass.cap (L : FirstPass d p r n x y) (F : Finset Ω) :
    ∃ T : Finset Ω, (∀ z ∈ T, z < y n) ∧
      ∀ ⦃G f⦄, Response n x y E E G f → PosCopy (x n) d G f → d ≤ f d → T ⊆ G →
        ∀ z ∈ F, PinnedFrom d z r → f z ≤ p := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,by simp,fun {_ _} _ _ _ _ => by simp⟩
  | @insert z F _ ih =>
    obtain ⟨T,TL,TT⟩ := ih
    by_cases Pin : PinnedFrom d z r
    · have N := L.prior _ Pin
      unfold CanPass at N
      push Not at N
      obtain ⟨W,WL,WT⟩ := N
      refine ⟨T ∪ W,fun _ m => (Finset.mem_union.mp m).elim (TL _) (WL _),?_⟩
      intro G f R P D I a m Q
      rcases Finset.mem_insert.mp m with rfl|m
      · have Sub := Finset.subset_union_right.trans I
        exact WT f (restrict_positive_reply R P Sub) (P.restrict Sub) D
      exact TT R P D (Finset.subset_union_left.trans I) _ m Q
    refine ⟨T,TL,?_⟩
    intro G f R P D I a m Q
    rcases Finset.mem_insert.mp m with rfl|m
    · exact (Pin Q).elim
    exact TT R P D I _ m Q

variable (U : QuietObstruction q d t δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t δ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t δ)
  (H : ActualMove (botElem hreg) d p j t δ n i x y)

include hreg U A D B J Early Rows H in
theorem first_pass_exists : ∃ r, FirstPass d p r n x y := by
  classical
  obtain ⟨W,WL,WT⟩ := parent_forced_rise hreg U A D B J Early Rows H
  have Pass : CanPass d p p n x y := by
    intro F L
    obtain ⟨f,R,P,FD⟩ := U.local_respond H.row H.bound H.index
      (D.low.trans (H.parent.trans H.move.le)) H.inside H.baseMarked (W ∪ F)
      (fun _ m => (Finset.mem_union.mp m).elim (WL _) (L _))
    exact ⟨f,restrict_positive_reply R P Finset.subset_union_right,P.restrict Finset.subset_union_right,
      FD,(WT R P Finset.subset_union_left).2.2.1⟩
  let X := {a | OriginOrSelf d p a ∧ CanPass d p a n x y}
  obtain ⟨a,⟨O,Pa⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min X ⟨p,.inl rfl,Pass⟩
  refine ⟨a,O,Pa,fun v Pin W => Min _ ⟨.inr ?_,W⟩ Pin.lt⟩
  exact O.elim (fun e => e ▸ Pin) (fun P => pinned_trans hreg Pin P)

include hreg U A D B J Early Rows H in
/-- The same reply realizes the first rise, fixes the moved output,
marks every tested compatible source, and caps all older pin origins. -/
theorem first_pass_reply (L : FirstPass d p r n x y) (F : Finset Ω)
    (FL : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧
      d ≤ f d ∧ f d ≤ p ∧ p ≤ f p ∧ p < f r ∧ f (y i) = x i ∧
      Reach (f r) (x i) ∧ f r < x i ∧
      (∀ z ∈ F, Compatible d z p → AnyMotion (o) d z → z ≤ f z) ∧
      (∀ z ∈ F, PinnedFrom d z r → f z ≤ p) := by
  classical
  obtain ⟨W,WL,WT⟩ := parent_forced_rise hreg U A D B J Early Rows H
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

#print axioms FirstPass.compatible
#print axioms FirstPass.active
#print axioms restrict_positive_reply
#print axioms FirstPass.cap
#print axioms first_pass_exists
#print axioms first_pass_reply

end LogicUnity.CrossRepo.JointPinsClosure
