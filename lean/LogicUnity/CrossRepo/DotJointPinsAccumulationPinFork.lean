import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedDefect
import LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedContinuation
import LogicUnity.CrossRepo.DotJointPinsAccumulationSideHorizonTail

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPinFork

open JointPins JointPinsCoreLocation JointPinsClosure JointPinsStageOne SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_le)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitAncestorTail
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationFrameRestore
open DotJointPinsAccumulationFrameTransition DotJointPinsAccumulationPlateauWitness
open DotJointPinsAccumulationUltimatePin DotJointPinsAccumulationShellTransition
open DotJointPinsAccumulationCappedPocket DotJointPinsAccumulationCappedDefect
open DotJointPinsAccumulationCappedTerminalCover DotJointPinsAccumulationPinnedContinuation
open DotJointPinsAccumulationRelativeThrough DotJointPinsAccumulationPocketBelow
open DotJointPinsAccumulationPlateauDoubleMark DotJointPinsAccumulationEndpointTest
open DotJointPinsReachLimitOutgoingHorizon

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

def SmallerSideDefect (z d a w t δ : Ω) : Prop :=
  ∃ s l, a < s ∧ s < l ∧ l < w ∧ PlainAnchor d s t δ ∧
    SourceGeometry z d a s t δ l ∧ PrefixLevel a l ∧
    CappedPocket d a s w δ ∧ ¬CappedShield d s l w t δ

def ResumedAcrossPin (z d a w k h t δ : Ω) : Prop :=
  PocketThrough d a k h δ ∨
    ∃ l u, k < l ∧ l ≤ h ∧ k ⋖ u ∧ SourceGeometry z d a w t δ l ∧
      PrefixLevel a l ∧ RootGuard z d w k l ∧ PocketBelow d w u l δ

/-- Uniform alternative at the actual plateau pin. Failure on the left
feeds a smaller genuine capped-shield defect. Otherwise the pin must
be high and can be passed to a real post-roof continuation. -/
theorem gap_forces_cap_descent_or_pinned_restart (Gap : Subtype.val (iterCore hreg 1) < coreLimit hreg) :
    ∃ q d t δ a h w k, δ ≤ Subtype.val (iterCore hreg 1) ∧
      LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      d < a ∧ a < w ∧ w < h ∧ k ≤ h ∧ h ≤ t ∧ w ⋖ k ∧ k < δ ∧
      DirectPin a w k ∧ IsGreatest {v | Reach a v} h ∧
      ReachCofinal a a ∧ AnyMotion (o) d a ∧ PlainPrior d a t δ ∧ ¬IncomingPin d a ∧
      FrameBefore d a δ ∧ OutsideGuard d a h δ ∧
        (SmallerSideDefect (o) d a w t δ ∨ (k < h ∧ ResumedAcrossPin (o) d a w k h t δ)) := by
  classical
  obtain ⟨q,d,t,δ,r,a,h,w,k,L,J,U,P,N,dr,ra,aw,wh,K,W,Pin,Top,C,M,Pr,NP,B,O,S,F⟩ :=
    gap_forces_plateau_pin_with_bad_root hreg Gap
  have da := dr.trans ra
  have ht := F.shell.bound
  have at' := (reach_le Top.1).trans ht
  have KH := Top.2 (quiet_outgoing_roof_reached hreg U C M at' Pin aw K)
  have wt := wh.le.trans ht
  have Good (z : Ω) (za : z < a) :
      ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b := by
    obtain ⟨b,Z,Ba,R,NC,In⟩ := compatible_child_cofinal hreg U at' M C z za
    exact ⟨b,Z,Ba,R,NC,fun ⟨c,Q⟩ => NP ⟨c,In _ Q⟩⟩
  have Moves (z : Ω) (za : z < a) : ∃ b, z < b ∧ b < a ∧ AnyMotion (o) d b := by
    obtain ⟨b,Z,Ba,R⟩ := C _ (max_lt za da)
    have db := (le_max_right _ _).trans_lt Z
    exact ⟨b,(le_max_left _ _).trans_lt Z,Ba,
      (ChainActive.before hreg (.inr M) R db.le).resolve_left db.ne'⟩
  have No (u : Ω) (au : a < u) : NoLift d a u := by
    obtain ⟨s,rs,sa,Ms⟩ := Moves r ra
    exact no_exact_plateau_lift_of_two_movers hreg U rs sa au at' Pr F.moves Ms
  refine ⟨q,d,t,δ,a,h,w,k,L,J,U,P,N,da,aw,wh,KH,ht,K,W,Pin,Top,C,M,Pr,NP,B,O,?_⟩
  by_cases Cover : CappedPocket d a w w δ
  · have Kh := KH.lt_of_ne fun Eq =>
      (terminal_full_side_cover_impossible hreg U F ra Top C M Pr NP Good B O S aw
        (Eq ▸ K) (Eq ▸ Pin)) Cover
    exact .inr ⟨Kh,high_pin_covered_left_continuation hreg U Top ht Kh C M Pr NP Good No O aw K Pin Cover⟩
  have RB := plateau_row_inside_cap hreg U Top ht C M Pr NP Good aw K Pin
  exact .inl (no_cover_forces_smaller_capped_defect hreg U da wt Pr NP
    (show PinnedFrom d a w from ⟨da,aw,k,Pin⟩) RB M Moves Cover)

#print axioms gap_forces_cap_descent_or_pinned_restart
end LogicUnity.CrossRepo.DotJointPinsAccumulationPinFork
