import LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedShieldGlue
import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedSeedDescent

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationConcreteRestarts

open JointPins JointPinsCoreLocation JointPinsClosure JointPinsStageOne SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_le)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitAncestorTail
open DotJointPinsReachLimitOutgoingHorizon
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationFrameRestore
open DotJointPinsAccumulationFrameTransition DotJointPinsAccumulationShellTransition
open DotJointPinsAccumulationFrameShield DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationPlateauWitness DotJointPinsAccumulationUltimatePin
open DotJointPinsAccumulationPlateauDoubleMark DotJointPinsAccumulationCappedPocket
open DotJointPinsAccumulationCappedDefect DotJointPinsAccumulationCappedSeedDescent
open DotJointPinsAccumulationCappedTerminalCover DotJointPinsAccumulationPinnedContinuation
open DotJointPinsAccumulationPinnedShieldGlue
open DotJointPinsAccumulationRelativeThrough DotJointPinsAccumulationPocketBelow

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

def ActiveCappedRestart (z d a w t δ : Ω) : Prop :=
  ∃ s l, a < s ∧ s < l ∧ l < w ∧ PlainAnchor d s t δ ∧
    SourceGeometry z d a s t δ l ∧ PrefixLevel a l ∧
    CappedPrior d s w t δ ∧ AnyMotion z d s ∧ CappedOutside d s l w δ ∧
    ¬CappedShield d s l w t δ ∧ ∃ u, u ≤ l ∧ CappedPocket d s u w δ

def BadPinnedRestart (z d a w k h t δ : Ω) : Prop :=
  ∃ l u, k < l ∧ l ≤ h ∧ k ⋖ u ∧ SourceGeometry z d a w t δ l ∧
    PrefixLevel a l ∧ RootGuard z d w k l ∧ PocketBelow d w u l δ ∧
    ¬FrameShield d w l t δ

/-- Every branch of the pin reduction yields substantive next data:
an active smaller capped defect, a genuine seal past the pin, or a bad
pinned child's post-roof restart. A mere reflected pin is not enough. -/
theorem gap_forces_concrete_restart (Gap : Subtype.val (iterCore hreg 1) < coreLimit hreg) :
    ∃ q d t δ a h w k, δ ≤ Subtype.val (iterCore hreg 1) ∧
      LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      d < a ∧ a < w ∧ w < h ∧ k ≤ h ∧ h ≤ t ∧ w ⋖ k ∧ k < δ ∧
      DirectPin a w k ∧ IsGreatest {v | Reach a v} h ∧
      ReachCofinal a a ∧ AnyMotion (o) d a ∧ PlainPrior d a t δ ∧ ¬IncomingPin d a ∧
      FrameBefore d a δ ∧ OutsideGuard d a h δ ∧ ¬FrameShield d a h t δ ∧
        (ActiveCappedRestart (o) d a w t δ ∨
          (k < h ∧ ((∃ c, k ≤ c ∧ PocketThrough d a c h δ) ∨ BadPinnedRestart (o) d a w k h t δ))) := by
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
  have Bad := plateau_bad_shield_from_two_frames hreg U F ra (aw.trans wh) Top Pr B S Moves
  refine ⟨q,d,t,δ,a,h,w,k,L,J,U,P,N,da,aw,wh,KH,ht,K,W,Pin,Top,C,M,Pr,NP,B,O,Bad,?_⟩
  by_cases Cover : CappedPocket d a w w δ
  · have Kh := KH.lt_of_ne fun Eq =>
      (terminal_full_side_cover_impossible hreg U F ra Top C M Pr NP Good B O S aw
        (Eq ▸ K) (Eq ▸ Pin)) Cover
    right
    refine ⟨Kh,?_⟩
    rcases high_pin_covered_left_continuation hreg U Top ht Kh C M Pr NP Good No O aw K Pin Cover with
      Seal | ⟨l,u,kl,lh,Ku,D,Lev,G,Seed⟩
    · exact .inl ⟨k,le_rfl,Seal⟩
    rcases pinned_child_bad_or_sealed hreg U Top ht C M Pr NP Good No O aw K Pin Cover
      D kl.le lh Lev Bad with Fail | Seal
    · exact .inr ⟨l,u,kl,lh,Ku,D,Lev,G,Seed,Fail⟩
    exact .inl ⟨l,kl.le,Seal⟩
  have RB := plateau_row_inside_cap hreg U Top ht C M Pr NP Good aw K Pin
  obtain ⟨s,l,as,sl,lw,A,D,V,Q,Fail⟩ := no_cover_forces_smaller_capped_defect hreg U da wt Pr NP
    (show PinnedFrom d a w from ⟨da,aw,k,Pin⟩) RB M Moves Cover
  obtain ⟨Mt,Pt,Ot,u,ul,Seed⟩ := capped_defect_has_active_seed hreg U J da wt RB NP Pin.reach Pr
    Q D lw M A V No Fail
  exact .inl ⟨s,l,as,sl,lw,A,D,V,Pt,Mt,Ot,Fail,u,ul,Seed⟩

#print axioms gap_forces_concrete_restart
end LogicUnity.CrossRepo.DotJointPinsAccumulationConcreteRestarts
