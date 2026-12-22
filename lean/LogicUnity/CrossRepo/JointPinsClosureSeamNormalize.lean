import LogicUnity.CrossRepo.JointPinsClosureSeamFirst

/-!
# Finite lowering under the least origin crossing the parent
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

/-- An endpoint below the roof that is forced down, or the entire
roof, whose lower open interval is automatically preserved. -/
def PassEndpoint (j v w h l : Ω) : Prop :=
  l = h ∨ l < h ∧ (v ≤ l ∧ l < w ∨ j ≤ l)

variable (U : QuietObstruction q d t δ) (A : ReachParent p j)
  (D : ChainActive (botElem hreg) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
  (Early : EarlierSourceGeometry (botElem hreg) d j t δ)
  (Rows : ∀ v < j, ¬Step v → AnyMotion (botElem hreg) d v → SourceRow (botElem hreg) d v t δ)
  (H : ActualMove (botElem hreg) d p j t δ n i x y)
  (L : FirstPass d p r n x y)
include hreg U A D B J Early Rows H L

/-- Exact normalization of the base. The endpoint itself is included
whenever it fits under the roof. Older origins stay in the parent prefix. -/
theorem first_pass_bounded (R : Reach r l) (PL : p < l) (T : l ≤ t)
    (End : PassEndpoint j (x i) (y i) (y n) l)
    (F : Finset Ω) (FL : ∀ z ∈ F, z < y n) (FB : ∀ z ∈ F, z ≤ l) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ f d = d ∧
      p ≤ f p ∧ p < f r ∧ f (y i) = x i ∧ Reach (f r) (x i) ∧ f r < x i ∧
      (∀ z ∈ F, f z < l) ∧
      (∀ z ∈ F, Compatible d z p → AnyMotion (o) d z → z ≤ f z) ∧
      (∀ z ∈ F, PinnedFrom d z r → f z ≤ p) := by
  classical
  have M := surviving_parent_active hreg U A D B J Early Rows H
  have Mp := M.choose_spec.1
  have Rr := (L.compatible hreg).le
  have Mr := (L.active hreg M).choose_spec.1
  let G := (insert l F).filter (· < y n)
  let T₀ := {o,d,p,r} ∪ G
  have OD := (botElem_le hreg _).trans_lt U.limit.1
  have PY := H.parent.trans_lt (H.move.trans (H.row.shape.right _ _ H.index le_rfl))
  have W (z) (m : z ∈ T₀) : z < y n ∧ z ≤ l := by
    simp only [T₀,G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_filter] at m
    rcases m with (rfl|rfl|rfl|rfl)|⟨h,g⟩
    exacts [⟨OD.trans (Mp.trans PY),(OD.trans (Mp.trans PL)).le⟩,
      ⟨Mp.trans PY,(Mp.trans PL).le⟩,⟨PY,PL.le⟩,
      ⟨Rr.trans_lt PY,Rr.trans PL.le⟩,⟨g,h.elim Eq.le (FB _)⟩]
  have Sub : F ⊆ T₀ := fun z m => Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem m,FL _ m⟩)
  have rT : r ∈ T₀ := by simp [T₀]
  have dT : d ∈ T₀ := by simp [T₀]
  have pT : p ∈ T₀ := by simp [T₀]
  obtain ⟨f,Q,P,FD,DP,Pp,Fr,FY,RX,FX,Marks,Caps⟩ :=
    first_pass_reply hreg U A D B J Early Rows H L (insert (y i) T₀) (fun _ m =>
      (Finset.mem_insert.mp m).elim (fun E => E.trans_lt (H.row.shape.right _ _ H.index le_rfl)) (fun m => (W _ m).1))
  have I : T₀ ⊆ insert (y i) T₀ := Finset.subset_insert _ _
  have P' := P.restrict I
  have Q' := restrict_positive_reply Q P I
  have Small (z) (m : z ∈ T₀) : f z < l := by
    rcases End with rfl|⟨LY,Alt⟩
    · exact (P'.bound _ m).trans_le (H.row.shape.le _ le_rfl)
    have lT : l ∈ T₀ := Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,LY⟩)
    have Low : f l < l := by
      rcases Alt with ⟨X,Y⟩|J'
      · exact ((P.mono _ (I lT) _ (Finset.mem_insert_self _ _) Y).trans_eq FY).trans_le X
      have R' : Reach (f r) (f l) := P'.keep _ _ _ R (fun _ _ => ⟨rT,lT⟩)
      exact lt_of_not_ge fun C' => A.gap _ Fr (FX.trans H.left)
        (R'.lower (FX.trans H.left).le (J'.trans C'))
    rcases (W _ m).2.eq_or_lt with E|E
    · exact (congrArg f E).trans_lt Low
    exact (P'.mono _ m _ lT E).trans Low
  have Rd : Reach (f d) p :=
    (show Reach (f d) (f p) from P'.keep _ _ _
      ((U.limit.reach hreg U.lt.le).2.lower D.low (A.lt.le.trans B))
      (fun _ _ => ⟨dT,pT⟩)).lower DP Pp
  obtain ⟨g,Pos,Eqd,Eq,Low⟩ :
      ∃ g, PosCopy (x n) d T₀ g ∧ g d = d ∧ (∀ v, d < v → g v = f v) ∧
        ∀ z ∈ T₀, g z < l := by
    rcases FD.eq_or_lt with E|E
    · exact ⟨f,P',E.symm,fun _ _ => rfl,Small⟩
    have Mf := (ChainActive.before hreg D Rd E.le).resolve_left E.ne'
    have fj := DP.trans_lt A.lt
    have Row := Rows _ fj (no_step_of_reach (reach_trans Rd A.reach) fj) Mf
    have G' := normalize_stop_base hreg U
      ((U.limit.reach hreg U.lt.le).2.lower (Mp.trans PL).le T) T P'
      (by simp [T₀]) dT (fun _ m => (W _ m).2) (fun _ m => (Small _ m).le) Mf Row
    exact ⟨restoreThrough d f,G',if_pos le_rfl,fun _ L => if_neg L.not_ge,fun _ m => by
      unfold restoreThrough
      split
      · next h => exact h.trans_lt (Mp.trans PL)
      exact Small _ m⟩
  have Resp : Response n x y E E T₀ g := by
    refine ⟨Pos.mono,?_,?_,Pos.bound,Pos.keep⟩
    · intro z m h
      rcases lt_trichotomy z d with h'|rfl|h'
      exacts [Pos.fix _ m h',Eqd,(Eq _ h').trans (Q'.fix _ m h)]
    intro a ha m
    rcases lt_trichotomy (y a) d with h|h|h
    · exact (Pos.fix _ m h).trans ((P'.fix _ m h).symm.trans (Q'.pin _ ha m))
    · exact ((congrArg g h).trans Eqd).trans (h.symm.trans
        (marked_finite H.row H.baseMarked ha
          ((FiniteLayer.base d).lower (by
            have E := Q'.pin _ ha m
            rw [h] at E
            exact FD.trans_eq E) ((H.row.shape.le _ ha).trans_eq h))).symm)
    exact (Eq _ h).trans (Q'.pin _ ha m)
  exact ⟨g,restrict_positive_reply Resp Pos Sub,Pos.restrict Sub,Eqd,Pp.trans_eq (Eq _ Mp).symm,
    Fr.trans_eq (Eq _ Mr).symm,(Eq _ (Mp.trans (H.parent.trans_lt H.move))).trans FY,
    (Eq _ Mr).symm ▸ RX,(Eq _ Mr).trans_lt FX,fun _ m => Low _ (Sub m),
    fun z m W' M' => (Marks z (I (Sub m)) W' M').trans_eq (Eq _ M'.choose_spec.1).symm,
    fun z m Pin => (Eq _ Pin.low).trans_le (Caps z (I (Sub m)) Pin)⟩

#print axioms first_pass_bounded

end LogicUnity.CrossRepo.JointPinsClosure
