import LogicUnity.CrossRepo.DotJointPinsAccumulationHorizonEdge

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationDeepFrontier

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le)
open JointPinsRoom (Age)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitCoreReduction
open DotJointPinsAccumulationHorizon DotJointPinsAccumulationThinFrontier
open DotJointPinsAccumulationGlue DotJointPinsAccumulationInnerStops
open DotJointPinsAccumulationInnerAtHorizon DotJointPinsAccumulationHorizonRows
open DotJointPinsAccumulationHorizonEdge

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r h a w k : Ω}

/-- If the first relative seal covers the whole enclosing reach horizon,
it extends maximal thin protection after all. -/
theorem inner_hits_horizon_extends (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (PB : ThinProtectedBelow (o) d r t δ)
    (G : SourceGeometry (o) d d r t δ h) (L : PrefixLevel d h)
    (Mr : AnyMotion (o) d r) (M : AnyMotion (o) d a)
    (D : InnerSeal d r a w k h t) (Rows : RowsFrom (o) d r a t δ)
    (Orig : ∀ z < a, ∃ b, z < b ∧ PinnedFrom d b a) :
    ∃ s, r < s ∧ ThinProtectedBelow (o) d s t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have H := inner_strict hreg U M D
  have Stops := inner_hits_horizon_stops hreg U J PB G H Mr M D Rows
  obtain ⟨s, K⟩ := exists_covBy_of_noMaxOrder h
  have Fix : HorizonFixed d r h δ := by
    intro n i x y e V hy Md I rx xh
    rcases (le_of_not_gt (K.2 hy)).eq_or_lt with E | E
    · exact horizon_marked_at_successor hreg U J PB G L M D Rows Orig e V (E ▸ K) Md I rx xh
    exact horizon_marked_above_successor hreg U PB G L M D Stops K e V E I rx xh Md
  exact ⟨s, G.longer.trans K.lt, ThinProtectedBelow.of_through
    (horizon_through hreg PB G L H Stops Fix) K⟩

/-- A hypothetical gap needs a proper inner pocket inside a larger reach
component; neither an exterior seal nor a component-ending seal can remain
on a maximal thin path. -/
theorem gap_has_proper_inner_pocket
    (Gap : Subtype.val (iterCore hreg 1) < coreLimit hreg) :
    ∃ q d t δ r h a w k c,
      δ ≤ Subtype.val (iterCore hreg 1) ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      ThinProtectedBelow (o) d r t δ ∧ (∀ s, ThinProtectedBelow (o) d s t δ → s ≤ r) ∧
      SourceGeometry (o) d d r t δ h ∧ (∀ z, h < z → ¬Age d r z) ∧
      AnyMotion (o) d r ∧ AnyMotion (o) d a ∧ InteriorE d a t δ ∧
      EarlierSourceGeometryFrom (o) d r a t δ ∧ RowsFrom (o) d r a t δ ∧
      InnerSeal d r a w k c t ∧ c < h := by
  obtain ⟨q, d, t, δ, r, h, a, hδ, J, U, Prior, Fail, PB, Max, _, G, NoAge, Mr,
    Ra, ah, _, _, Ma, I, E, Rs⟩ := gap_stays_inside_first_horizon hreg Gap
  obtain ⟨w, k, c, D, ch⟩ := inner_seal_of_interior hreg U PB G Ra ah Ma I Rs
  have H : c < h := ch.lt_of_ne (fun ce => by
    subst c
    have L := (first_fixed_base_level_at_horizon hreg G NoAge).1.2
    obtain ⟨s, rs, T⟩ := inner_hits_horizon_extends hreg U J PB G L Mr Ma D Rs I.origins
    exact rs.not_ge (Max _ T))
  exact ⟨q, d, t, δ, r, h, a, w, k, c, hδ, J, U, Prior, Fail, PB,
    Max, G, NoAge, Mr, Ma, I, E, Rs, D, H⟩

#print axioms inner_hits_horizon_extends
#print axioms gap_has_proper_inner_pocket
end LogicUnity.CrossRepo.DotJointPinsAccumulationDeepFrontier
