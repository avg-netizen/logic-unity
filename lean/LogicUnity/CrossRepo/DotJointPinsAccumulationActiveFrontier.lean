import LogicUnity.CrossRepo.DotJointPinsAccumulationInactiveTerminal
import LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeSuccessor
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationActiveFrontier
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsRoom (Age)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitCoreReduction
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeBoundary
open DotJointPinsAccumulationRelativeThrough DotJointPinsAccumulationInnerStops
open DotJointPinsAccumulationDeepFrontier DotJointPinsAccumulationHorizon
open DotJointPinsAccumulationInactiveTerminal DotJointPinsAccumulationRelativeSuccessor
open DotJointPinsAccumulationSafeRootRestore
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

/-- No step or inactive component survives at a maximal relative cut.
On a proper child horizon, even full nested coverage cannot survive:
safe-successor restoration would extend the relative cut. -/
theorem gap_forces_active_relative_frontier
    (Gap : Subtype.val (iterCore hreg 1) < coreLimit hreg) :
    ∃ q d t δ r h s l,
      δ ≤ Subtype.val (iterCore hreg 1) ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      ThinProtectedBelow (o) d r t δ ∧ (∀ b, ThinProtectedBelow (o) d b t δ → b ≤ r) ∧
      SourceGeometry (o) d d r t δ h ∧ AnyMotion (o) d r ∧
      PocketBelow d r s h δ ∧ (∀ b, PocketBelow d r b h δ → b ≤ s) ∧
      s < h ∧ ¬Step s ∧ AnyMotion (o) d s ∧
      SourceGeometry (o) d r s t δ l ∧ l ≤ h ∧
      PrefixLevel r l ∧ (l < h → ¬PocketBelow d s l l δ) := by
  obtain ⟨q,d,t,δ,r,h,a,w,k,c,hδ,J,U,Prior,Fail,PB,Max,G,NA,Mr,Ma,I,Early,Rows,D,ch⟩ :=
    gap_has_proper_inner_pocket hreg Gap
  have Outer := (first_fixed_base_level_at_horizon hreg G NA).1.2
  have Seed := proper_pocket_through hreg U J PB G Mr Ma D ch Outer Early Rows I.origins
  obtain ⟨s,_,sh,P,MP⟩ := maximal_proper_pocket_cut hreg U PB G Mr Max NA Seed
  have NS := maximal_relative_cut_nonstep hreg U PB G P sh Mr Outer MP
  have Ms := maximal_nonstep_relative_cut_active hreg U J Fail PB G P sh NS Mr NA Max MP
  obtain ⟨l,S,lh,L⟩ := relative_cut_exact_level hreg U PB G P sh NS Mr
  refine ⟨q,d,t,δ,r,h,s,l,hδ,J,U,Prior,Fail,PB,Max,G,Mr,P,MP,sh,NS,Ms,S,lh,L.1.2,?_⟩
  intro H Q
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have PS := relative_cut_plain hreg U PB G P sh
  have T := nested_proper_component_extends hreg U PB G P S PS Mr Q H L.1.2 Outer
  obtain ⟨b,K⟩ := exists_covBy_of_noMaxOrder l
  exact (S.longer.trans K.lt).not_ge (MP _ (PocketBelow.of_through T K))

#print axioms gap_forces_active_relative_frontier
end LogicUnity.CrossRepo.DotJointPinsAccumulationActiveFrontier
