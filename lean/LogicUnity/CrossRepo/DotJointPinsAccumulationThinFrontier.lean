import LogicUnity.CrossRepo.DotJointPinsAccumulationThinSeal
import LogicUnity.CrossRepo.DotJointPinsAccumulationHorizon

/-! The maximal safe cut does not need active-base level tests below it.
A gap requires the first remaining interior to sit inside the immediate
reach component of a nonstep boundary. -/
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationThinFrontier

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsRoom (Age)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitCoreReduction
open DotJointPinsAccumulationThinSeal DotJointPinsAccumulationHorizon

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r h a : Ω}

theorem extend_thin_above_separator (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (PB : ThinProtectedBelow (o) d r t δ)
    (Ra : r < a) (S : Separator d r h) (L : PrefixLevel d h) (ha : h < a)
    (M : AnyMotion (o) d a) (I : InteriorE d a t δ)
    (Early : EarlierSourceGeometryFrom (o) d r a t δ) (Rows : RowsFrom (o) d r a t δ) :
    ∃ r', r < r' ∧ ThinProtectedBelow (o) d r' t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨w, k, c, D⟩ :=
    interior_sealed_fixed hreg U PB Ra M L S.cutoff ha I Rows
  have T := outer_protected_through hreg U J PB S Ra L ha M D Early Rows
  obtain ⟨r', K⟩ := exists_covBy_of_noMaxOrder c
  exact ⟨r', (Ra.trans_le (reach_le D.reach)).trans K.lt, ThinProtectedBelow.of_through T K⟩

/-- After closing the weak geometric protection under arbitrary suprema, a
hypothetical stage gap has a first interior in the *same* reach component
as the maximal boundary. The previous outer-horizon / active-level
branch is no longer an open alternative. -/
theorem gap_stays_inside_first_horizon
    (Gap : Subtype.val (iterCore hreg 1) < coreLimit hreg) :
    ∃ q d t δ r h a,
      δ ≤ Subtype.val (iterCore hreg 1) ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      ThinProtectedBelow (o) d r t δ ∧ (∀ r', ThinProtectedBelow (o) d r' t δ → r' ≤ r) ∧
      ¬Step r ∧ SourceGeometry (o) d d r t δ h ∧ (∀ z, h < z → ¬Age d r z) ∧
      AnyMotion (o) d r ∧ r < a ∧ a ≤ h ∧ a < t ∧ Reach r a ∧
      AnyMotion (o) d a ∧ InteriorE d a t δ ∧
      EarlierSourceGeometryFrom (o) d r a t δ ∧ RowsFrom (o) d r a t δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q, d, t, δ, hδ, J, U, _, Prior, Fail⟩ := first_path_in_gap hreg Gap
  obtain ⟨r₁, K₁⟩ := exists_covBy_of_noMaxOrder d
  let Fam : Set Ω := {r | ThinProtectedBelow (o) d r t δ}
  obtain ⟨r, PB, Max, _⟩ := ThinProtectedBelow.exists_max_of_family hreg Fam
    ⟨r₁, ThinProtectedBelow.of_base U K₁⟩ (fun _ m => m)
  obtain ⟨a, ra, at', Ma, Early, I, Rows⟩ :=
    thin_unpassed_path_requires_interior_from hreg U J PB Fail
  have N : ¬Step r := by
    rintro ⟨p, K⟩
    have dp := K.le_of_lt PB.low
    obtain ⟨b, pb, br, L⟩ := PB.level dp K.lt
    have bp := K.le_of_lt br
    have P : PrefixLevel d p := (le_antisymm bp pb) ▸ L
    obtain ⟨r', rr', T⟩ := extend_thin_above_separator hreg U J PB ra
      (successor_separator hreg K dp PB) P (K.lt.trans ra) Ma I Early Rows
    exact rr'.not_ge (Max _ T)
  obtain ⟨h, G, NoAge⟩ := PB.at_limit_geometry hreg U J N
  have ah : a ≤ h := by
    by_contra! ha
    have L := (first_fixed_base_level_at_horizon hreg G NoAge).1.2
    obtain ⟨r', rr', T⟩ := extend_thin_above_separator hreg U J PB ra
      (horizon_separator hreg PB G) L ha Ma I Early Rows
    exact rr'.not_ge (Max _ T)
  have R := (show Reach r h from G.top.1).lower ra.le ah
  have Mr := (ChainActive.before hreg (.inr Ma) R PB.low.le).resolve_left PB.low.ne'
  exact ⟨q, d, t, δ, r, h, a, hδ, J, U, Prior, Fail,
    PB, Max, N, G, NoAge, Mr, ra, ah, at', R, Ma, I, Early, Rows⟩

#print axioms extend_thin_above_separator
#print axioms gap_stays_inside_first_horizon
end LogicUnity.CrossRepo.DotJointPinsAccumulationThinFrontier
