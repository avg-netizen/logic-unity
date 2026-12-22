import LogicUnity.CrossRepo.JointPinsClosureHingeEnd

/-!
# The first source with a long pin realizes the least possible roof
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

/-- The positive diagram needed at the roof. Its inequalities need
not be covers, so positive copies preserve the whole diagram. -/
def PinInterval (d c : Ω) :=
  ∃ a p w k, d < a ∧ p ≤ c ∧ DirectPin d a p ∧ a < w ∧ w < k ∧ k < c ∧
    DirectPin a w c ∧ Reach a c

theorem PinInterval.test (H : PinInterval d c) (Min : ∀ v < c, ¬PinInterval d v) :
    BlockThrough d d c c := by
  classical
  obtain ⟨a,p,w,k,da,pc,X,aw,wk,kc,P,R⟩ := H
  have ap : a < p := X.shape.right 0 1 (by decide) le_rfl
  refine ⟨{d,a,p,w,k,c},?_,?_⟩
  · intro z m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [(da.trans ap).le.trans pc,ap.le.trans pc,pc,(wk.trans kc).le,kc.le,le_rfl]
  intro F I l f D fd _
  have dF : d ∈ F := I (by simp)
  have aF : a ∈ F := I (by simp)
  have pF : p ∈ F := I (by simp)
  have wF : w ∈ F := I (by simp)
  have kF : k ∈ F := I (by simp)
  have cF : c ∈ F := I (by simp)
  have Z := X.map D dF aF pF
  rw [fd] at Z
  have B : f p ≤ f c := pc.eq_or_lt.elim (fun h => (congrArg f h).le)
    (fun h => (D.mono _ pF _ cF h).le)
  exact le_of_not_gt fun fc => Min _ fc ⟨_,_,_,_,fd.symm.trans_lt (D.mono _ dF _ aF da),B,Z,
    D.mono _ aF _ wF aw,D.mono _ wF _ kF wk,D.mono _ kF _ cF kc,P.map D aF wF cF,
    D.keep _ _ _ R (fun _ _ => ⟨aF,cF⟩)⟩

theorem SealedInterior.interval (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d a) (D : SealedInterior d a w k c t) : PinInterval d c := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,G⟩ := exists_covBy_of_noMaxOrder a
  have V := le_of_not_gt (G.2 (D.pinLt.trans (D.first.lt.trans D.second.lt)))
  exact ⟨a,p,w,k,D.low,V,QuietObstruction.direct hreg U (M.choose_spec.trim G)
    (V.trans D.bound),D.pinLt,D.first.lt,D.second.lt,D.longPin,D.reach⟩

/-- Taking a least roof, as opposed to a least source, produces
a test at that roof. It cannot precede the first failing source's
own roof because that source reaches past every earlier candidate. -/
theorem SealedInterior.least (U : QuietObstruction q d t δ)
    (D : SealedInterior d a w k c t)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ) :
    ∀ v < c, ¬PinInterval d v := by
  rintro v VC Hv
  obtain ⟨b,B,Min⟩ := (@wellFounded_lt Ω _ _).has_min {z | PinInterval d z} ⟨v,Hv⟩
  have T := PinInterval.test B (fun _ g m => Min _ m g)
  have L := (le_of_not_gt (Min _ Hv)).trans_lt VC
  have ba := lt_of_not_ge fun h =>
    L.not_ge (T.seals D.low h le_rfl D.reach)
  obtain ⟨r,p,z,m,dr,_,H,rz,zm,mb,P,_⟩ := B
  have ra := (rz.trans (zm.trans mb)).trans ba
  have A : AnyMotion (o) d r := ⟨_,H.motion ((botElem_le hreg _).trans_lt U.limit.1) dr⟩
  have Z := source_row_forces_pin_step hreg U P dr.le rz (L.le.trans D.bound)
    (Rows _ ra (no_step_of_reach P.reach rz) A)
  exact Z.2 zm mb

theorem SealedInterior.roof_test (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d a) (D : SealedInterior d a w k c t)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ) :
    BlockThrough d d c c :=
  (D.interval hreg U M).test (D.least hreg U Rows)

theorem SealedInterior.level (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d a) (D : SealedInterior d a w k c t)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ) :
    PrefixLevel d c := by
  classical
  obtain ⟨F,L,V⟩ := D.roof_test hreg U M Rows
  refine ⟨insert d F,?_,?_⟩
  · exact fun _ m => (Finset.mem_insert.mp m).elim
      (fun h => h.le.trans (D.low.le.trans (reach_le D.reach))) (L _)
  intro G I s b f P X
  have fd := X _ (I (Finset.mem_insert_self _ _)) le_rfl
  exact V _ ((Finset.subset_insert _ _).trans I) _ _
    ⟨P.mono,fun _ m h => X _ m h.le,P.bound,P.keep⟩ fd fd.ge

#print axioms PinInterval.test
#print axioms SealedInterior.interval
#print axioms SealedInterior.least
#print axioms SealedInterior.roof_test
#print axioms SealedInterior.level

end LogicUnity.CrossRepo.JointPinsClosure
