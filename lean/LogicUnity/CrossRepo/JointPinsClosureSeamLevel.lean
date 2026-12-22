import LogicUnity.CrossRepo.JointPinsClosureSeamKeep

/-!
# A reach parent forces cofinally many relative levels below its child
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

/-- A minimal relative age cannot stop at a noncofinal source with
geometry. Level tests make room to restore the original parameters.
This makes a genuine reach beyond the last point reached from a. -/
theorem parent_child_no_age (U : QuietObstruction q d t δ)
    (D : ChainActive (o) d p) (G : SourceGeometry (o) d p a t δ l)
    (Rows : ∀ v < a, ¬Step v → AnyMotion (o) d v → SourceRow (o) d v t δ)
    (Levels : ∀ v, p < v → v < a → ∃ b, v ≤ b ∧ b < a ∧ PrefixLevel p b)
    (L : l < r) (H : Age p a r) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder l
  apply K.lt.not_ge
  apply G.top.2
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => G.longer.le.trans K.le⟩,?_⟩
  intro F low
  obtain ⟨F',Inc,Range,Cat⟩ := finite_ancestor_packet F d a
  let A := insert p (F'.filter (· < a))
  have NE : A.Nonempty := Finset.insert_nonempty _ _
  let z := A.max' NE
  have pz : p ≤ z := A.le_max' _ (Finset.mem_insert_self _ _)
  have za : z < a := (Finset.mem_insert.mp (A.max'_mem NE)).elim
    (fun e => e.trans_lt G.parent.lt) (fun w => (Finset.mem_filter.mp w).2)
  have Ex : ∃ b, z ≤ b ∧ b < a ∧ PrefixLevel p b := by
    rcases pz.eq_or_lt with e|h
    · exact ⟨p,e.ge,G.parent.lt,PrefixLevel.base _⟩
    exact Levels _ h za
  obtain ⟨b,zb,ba,W,WL,Pin⟩ := Ex
  have pb := pz.trans zb
  have db := D.low.trans pb
  let T := {d,b,a} ∪ (W ∪ F')
  have B : b ∈ T := by simp [T]
  have J : a ∈ T := by simp [T]
  have dT : d ∈ T := by simp [T]
  have Sub : F' ⊆ T := Finset.subset_union_right.trans Finset.subset_union_right
  have I := Inc.trans Sub
  have TL (v) (m : v ∈ T) : v ≤ l := by
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    have BL := ba.le.trans G.longer.le
    rcases m with (rfl|rfl|rfl)|m|m
    · exact db.trans BL
    · exact BL
    · exact G.longer.le
    · exact (WL _ m).trans BL
    rcases Range _ m with w|rfl|P
    exacts [K.le_of_lt (low _ w),G.longer.le,P.lt.le.trans G.longer.le]
  have Cut (v) (m : v ∈ T) (h : v < a) : v ≤ b := by
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m|m
    exacts [db,le_rfl,(lt_irrefl _ h).elim,WL _ m,
      (A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,h⟩))).trans zb]
  obtain ⟨f,R⟩ := E.respond H T (fun v m => (TL _ m).trans_lt L)
  have P : PosCopy a p T f := ⟨R.mono,R.fix,R.bound,R.keep⟩
  have fixed (v) (m : v ∈ T) (h : v ≤ p) : f v = v := by
    rcases h.eq_or_lt with rfl|h
    exacts [R.pin 0 (by decide) m,P.fix _ m h]
  have Z := Pin T (Finset.subset_union_left.trans Finset.subset_union_right) _ _ _ P fixed
  refine ⟨restoreThrough b f,fun _ i _ s => restore_order P.mono B Z _ (I i) _ (I s),
    fun _ i h => if_pos (Cut _ (I i) h),fun _ _ i => (lt_irrefl _ (low _ i)).elim,?_,?_⟩
  · intro v m
    rcases le_or_gt v b with h|h
    · exact (show restoreThrough b f v = v from if_pos h).trans_lt (h.trans_lt ba)
    exact (show restoreThrough b f v = f v from if_neg h.not_ge).trans_lt (P.bound _ (I m))
  intro n x y e m
  exact parent_restore hreg U D G Rows P fixed B J dT pb ba Z Cut e
    (fun _ r => ⟨I (m _ r).1,I (m _ r).2⟩) (TL _ (I (m _ le_rfl).2))
    (fun _ h => Sub (Cat _ _ _ e m _ h))

/-- Inside an earlier geometry window with all earlier active rows,
no proper relative age crosses the next child of an active parent. -/
theorem no_age_to_child (U : QuietObstruction q d t δ)
    (Early : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ v < j, ¬Step v → AnyMotion (o) d v → SourceRow (o) d v t δ)
    (D : ChainActive (o) d p) (A : ReachParent p r) (V : r ≤ j)
    (L : b < r) (H : Age p b r) : False := by
  obtain ⟨a,pa,ab,R,Lev⟩ := first_age hreg H
  have ar := ab.trans_lt L
  have N : ¬Step a := by
    rintro ⟨z,K⟩
    have P : PrefixLevel p z := by
      rcases (K.le_of_lt pa).eq_or_lt with e|h
      · exact e ▸ PrefixLevel.base _
      obtain ⟨s,zs,sa,Ps⟩ := Lev _ h K.lt
      exact (le_antisymm (K.le_of_lt sa) zs) ▸ Ps
    exact ar.not_ge ((P.next K).blocks R le_rfl)
  have Pa : ReachParent p a := by
    refine ⟨pa,A.reach.lower pa.le ar.le,?_⟩
    intro c pc ca T
    obtain ⟨s,cs,sa,Ps⟩ := Lev _ pc ca
    have Rd : Age p c r := E.comp (E.param T pc) R
    exact (sa.trans ar).not_ge (Ps.blocks Rd cs)
  have aj := ar.trans_le V
  obtain ⟨l,G⟩ := Early _ aj N _ D Pa
  have lr := lt_of_not_ge fun h => A.gap _ pa ar
    ((show Reach a l from G.top.1).lower ar.le h)
  exact parent_child_no_age hreg U D G (fun _ h => Rows _ (h.trans aj)) Lev lr R

theorem levels_to_child (U : QuietObstruction q d t δ)
    (Early : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ v < j, ¬Step v → AnyMotion (o) d v → SourceRow (o) d v t δ)
    (D : ChainActive (o) d p) (A : ReachParent p r) (V : r ≤ j)
    (g : p ≤ b) (L : b < r) :
    ∃ z, b ≤ z ∧ z < r ∧ PrefixLevel p z := by
  rcases g.eq_or_lt with rfl|h
  · exact ⟨_,le_rfl,L,PrefixLevel.base _⟩
  exact missing_age hreg h L.le (no_age_to_child hreg U Early Rows D A V L)

#print axioms parent_child_no_age
#print axioms no_age_to_child
#print axioms levels_to_child

end LogicUnity.CrossRepo.JointPinsClosure
