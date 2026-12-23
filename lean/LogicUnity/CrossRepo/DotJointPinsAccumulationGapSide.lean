import LogicUnity.CrossRepo.DotJointPinsAccumulationSidePinWidth
import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauSidePins

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationGapSide

open JointPins JointPinsCoreLocation JointPinsClosure JointPinsStageOne SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_le)
open DotJointPinsReachLimitAncestorTail
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationFrameRestore
open DotJointPinsAccumulationFrameTransition DotJointPinsAccumulationFrameShield
open DotJointPinsAccumulationPlateauWitness DotJointPinsAccumulationPlateauSidePins
open DotJointPinsAccumulationPlateauTerminalSide DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationSidePinWidth DotJointPinsAccumulationPlateauDoubleMark

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

def HighSidePins (z d a : Ω) : Prop :=
  ∀ v < a, ∃ b x y l, v < b ∧ b < x ∧ x < y ∧ y < a ∧
    AnyMotion z d b ∧ DirectPin b x y ∧ ¬Reach b a ∧
    l < a ∧ IsGreatest {c | Reach b c} l

def TerminalSideWidth (a w : Ω) : Prop :=
  ∀ m : ℕ, ∃ b l, a < b ∧ b < w ∧ l < w ∧
    IsGreatest {c | Reach b c} l ∧ PinWidth b l m

def TerminalSideMotion (d a w h δ : Ω) : Prop :=
  ∃ (n i : ℕ) (x y : ℕ → Ω), E n x y ∧ y n < δ ∧ h < y n ∧ i < n ∧
    Marked (Response n x y E E) (y n) d d ∧ a < x i ∧ x i < w ∧ x i < y i ∧ y i ≤ h

/-- A strict stage gap requires an actual bad plateau and one of these
side phenomena. No statement here assumes that mere side pins are bad. -/
theorem gap_forces_side_obstruction (Gap : Subtype.val (iterCore hreg 1) < coreLimit hreg) :
    ∃ q d t δ a h w k, δ ≤ Subtype.val (iterCore hreg 1) ∧
      LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      d < a ∧ a < w ∧ w < h ∧ k ≤ h ∧ h ≤ t ∧ w ⋖ k ∧ k < δ ∧
      DirectPin a w k ∧ IsGreatest {v | Reach a v} h ∧
      ReachCofinal a a ∧ AnyMotion (o) d a ∧ PlainPrior d a t δ ∧ ¬IncomingPin d a ∧
      FrameBefore d a δ ∧ OutsideGuard d a h δ ∧ ¬FrameShield d a h t δ ∧
        ((k < h ∧ HighSidePins (o) d a) ∨
          (k = h ∧ (TerminalSideWidth a w ∨ TerminalSideMotion d a w h δ))) := by
  classical
  obtain ⟨q,d,t,δ,r,a,h,w,k,L,J,U,P,N,dr,ra,aw,wh,K,W,Pin,Top,C,M,Pr,NP,B,O,S,F⟩ :=
    gap_forces_plateau_pin_with_bad_root hreg Gap
  have da := dr.trans ra
  have ht := F.shell.bound
  have at' := (reach_le Top.1).trans ht
  have KH := Top.2 (DotJointPinsReachLimitOutgoingHorizon.quiet_outgoing_roof_reached hreg U C M at' Pin aw K)
  have Good (z : Ω) (za : z < a) :
      ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b := by
    obtain ⟨b,Z,Ba,R,NC,In⟩ := compatible_child_cofinal hreg U at' M C z za
    exact ⟨b,Z,Ba,R,NC,fun ⟨c,Q⟩ => NP ⟨c,In _ Q⟩⟩
  have Moves (z : Ω) (za : z < a) : ∃ b, z < b ∧ b < a ∧ AnyMotion (o) d b := by
    obtain ⟨b,Z,Ba,R⟩ := C _ (max_lt za da)
    have db := (le_max_right _ _).trans_lt Z
    exact ⟨b,(le_max_left _ _).trans_lt Z,Ba,
      (ChainActive.before hreg (.inr M) R db.le).resolve_left db.ne'⟩
  have Bad := plateau_bad_shield_from_two_frames hreg U F ra (aw.trans wh) Top Pr B S Moves
  refine ⟨q,d,t,δ,a,h,w,k,L,J,U,P,N,da,aw,wh,KH,ht,K,W,Pin,Top,C,M,Pr,NP,B,O,Bad,?_⟩
  rcases KH.eq_or_lt with E | Klt
  · subst k
    refine .inr ⟨rfl,?_⟩
    rcases terminal_badness_lives_in_side hreg U F ra Top C M Pr NP Good B O S aw K Pin with H | H
    · obtain ⟨v,j,k,av,vw,hj,jk,Not⟩ := H
      left
      have Pa := plateau_pin_parent hreg U da at' Pr (show PinnedFrom d a w from ⟨da,aw,h,Pin⟩)
      intro m
      obtain ⟨F',b,f,l,_,_,L,R,lw,T,Width⟩ := missing_terminal_stop_unbounded_pin_width
        hreg U da at' (aw.trans (K.lt.trans (hj.trans jk))) Pa vw Not Moves m ∅ (by simp)
      exact ⟨f d,l,L,(reach_le R).trans_lt vw,lw,T,Width⟩
    · exact .inr H
  exact .inl ⟨Klt,high_plateau_pin_forces_side_pins hreg U dr ra ht aw K Klt Pin Top.1 M Pr S⟩

#print axioms gap_forces_side_obstruction
end LogicUnity.CrossRepo.DotJointPinsAccumulationGapSide
