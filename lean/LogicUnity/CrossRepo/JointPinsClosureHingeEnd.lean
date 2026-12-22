import LogicUnity.CrossRepo.JointPinsClosureHingeRoof

/-!
# The long pin blocks every crossing from inside its reach interval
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

/-- A long pin from the first exceptional source is a finite test
for that source. Only the base point has to be fixed. -/
theorem long_pin_block (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (P : DirectPin a w c) (R : Reach a c) (AW : a < w) (WK : w < k) (KC : k < c)
    (T : c ≤ t) : BlockThrough d d a c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,G⟩ := exists_covBy_of_noMaxOrder a
  have da := M.choose_spec.1
  have WC := WK.trans KC
  have AC := AW.trans WC
  have PC := le_of_not_gt (G.2 AC)
  have Z := QuietObstruction.direct hreg U (M.choose_spec.trim G) (PC.trans T)
  refine ⟨{d,a,p,w,k,c},?_,?_⟩
  · intro z m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [(da.trans AC).le,AC.le,PC,WC.le,KC.le,le_rfl]
  intro F I l f D fd _
  have dF : d ∈ F := I (by simp)
  have aF : a ∈ F := I (by simp)
  have pF : p ∈ F := I (by simp)
  have wF : w ∈ F := I (by simp)
  have kF : k ∈ F := I (by simp)
  have cF : c ∈ F := I (by simp)
  by_contra! fa
  have A := Z.map D dF aF pF
  rw [fd] at A
  have df := fd.symm.trans_lt (D.mono _ dF _ aF da)
  have U' : AnyMotion (o) d (f a) :=
    ⟨_,A.motion ((botElem_le hreg _).trans_lt U.limit.1) df⟩
  have X := P.map D aF wF cF
  have L := D.mono _ aF _ wF AW
  have Y : Reach (f a) (f c) := D.keep _ _ _ R (fun _ _ => ⟨aF,cF⟩)
  have V : f c ≤ t := U.base.top.2 (reach_trans (Reach.lower U.base.top.1
    (U.limit.1.trans df).le (fa.le.trans (AC.le.trans T))) Y)
  have I' := source_row_forces_pin_step hreg U X df.le L V
    (Rows _ fa (no_step_of_reach X.reach L) U')
  exact I'.2 (D.mono _ wF _ kF WK) (D.mono _ kF _ cF KC)

/-- A test through c rules out crossing c from any start strictly
above d and at most a. -/
theorem BlockThrough.seals (H : BlockThrough d d a c)
    (D : d < u) (G : u ≤ a) (B : a ≤ c) (R : Reach u j) : j ≤ c := by
  classical
  obtain ⟨A,L,X⟩ := H
  by_contra! V
  let T := {d,a} ∪ A
  obtain ⟨f,F'⟩ := R.respond T (by
    intro z m
    simp only [T,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at m
    rcases m with (rfl|rfl)|m
    exacts [(D.trans_le (G.trans B)).trans V,B.trans_lt V,(L _ m).trans_lt V])
  have fd : f d = d := F'.fix _ (by simp [T]) D
  have P : PosCopy u d T f := ⟨F'.mono,fun _ m h => F'.fix _ m (h.trans D),F'.bound,F'.keep⟩
  exact (F'.bound a (by simp [T])).not_ge
    (G.trans (X _ Finset.subset_union_right _ _ P fd fd.ge))

theorem BlockThrough.isolates (H : BlockThrough d d a c)
    (D : d < a) (R : Reach a c) (G : d < u) (B : u ≤ c) (Y : Reach u j) : j ≤ c := by
  rcases le_total u a with h|h
  · exact H.seals G h (reach_le R) Y
  exact H.seals D le_rfl (reach_le R) (reach_trans (R.lower h B) Y)

theorem BlockThrough.next_parent (H : BlockThrough d d a c)
    (D : d < a) (R : Reach a c) (K : c ⋖ j) (Y : Reach d j) : ReachParent d j := by
  refine ⟨D.trans_le ((reach_le R).trans K.le),Y,?_⟩
  exact fun _ g b W => K.lt.not_ge (H.isolates D R g (K.le_of_lt b) W)

/-- A cofinal interior failure actually seals an entire reach
interval. In particular every proper pin origin into the root has
exactly the same greatest reach. -/
structure SealedInterior (d a w k c t : Ω) : Prop where
  low : d < a
  pinLt : a < w
  first : w ⋖ k
  second : k ⋖ c
  pin : DirectPin a w k
  longPin : DirectPin a w c
  reach : Reach a c
  bound : c ≤ t
  test : BlockThrough d d a c
  origins : ∀ z < a, ∃ b, z < b ∧ PinnedFrom d b a

theorem SealedInterior.greatest (D : SealedInterior d a w k c t)
    (G : d < b) (R : Reach b c) : IsGreatest {z | Reach b z} c :=
  ⟨R,fun _ Q => D.test.isolates D.low D.reach G (reach_le R) Q⟩

theorem SealedInterior.ancestor (D : SealedInterior d a w k c t) (H : PinnedFrom d b a) :
    IsGreatest {z | Reach b z} c :=
  D.greatest H.low (reach_trans H.reach D.reach)

theorem InteriorE_sealed (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a)
    (I : InteriorE d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ) :
    ∃ w k c, SealedInterior d a w k c t := by
  obtain ⟨n,x,y,i,w,k,e,s,R,Y,V,AW,WY,K,KY,P,Ka,Md,Marks,Wm,First⟩ := I.witness
  obtain ⟨H,Pin,Ra,T⟩ := interior_roof_exact hreg U M I.reachLimit I.origins Rows
    e V s R Y AW WY K KY P Ka Md Marks Wm First
  exact ⟨w,k,y n,M.choose_spec.1,AW,K,H,P,Pin,Ra,T,
    long_pin_block hreg U M Rows Pin Ra AW K.lt H.lt T,I.origins⟩

#print axioms long_pin_block
#print axioms BlockThrough.seals
#print axioms BlockThrough.isolates
#print axioms BlockThrough.next_parent
#print axioms SealedInterior.greatest
#print axioms SealedInterior.ancestor
#print axioms InteriorE_sealed

end LogicUnity.CrossRepo.JointPinsClosure
