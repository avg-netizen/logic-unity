import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedNarrow
import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPlateau

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationLeastCappedHigh

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_le)
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitOutgoingHorizon
open DotJointPinsAccumulationEndpointTest DotJointPinsAccumulationCappedPocket
open DotJointPinsAccumulationShellTransition
open DotJointPinsAccumulationCappedAncestry DotJointPinsAccumulationCappedDefect
open DotJointPinsAccumulationCappedWindowBad DotJointPinsAccumulationCappedWindow
open DotJointPinsAccumulationCappedTerminal DotJointPinsAccumulationPinnedBand
open DotJointPinsAccumulationCappedPlateauTransfer DotJointPinsAccumulationCappedSeedDescent
open DotJointPinsAccumulationCappedNarrow DotJointPinsAccumulationCappedPlateau

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r₀ h₀ c₀ : Ω}

/-- At the least bad horizon, changing the visible cap is admissible.
Consequently a minimal bad capped continuation cannot be terminal
and cannot fail to cover the open left side of its pin. -/
theorem least_capped_bad_is_high_and_left_covered
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (No : ¬PathSuccess (o) q d t δ) (F : BadCappedWindow hreg q d t δ r₀ h₀ c₀) :
    ∃ a w k h c, h ≤ h₀ ∧ h < c ∧ c ≤ t ∧ d < a ∧ a < w ∧ w ⋖ k ∧ k < h ∧
      k < δ ∧ DirectPin a w k ∧ IsGreatest {v | Reach a v} h ∧
      ReachCofinal a a ∧ AnyMotion (o) d a ∧ CappedPrior d a c t δ ∧ ¬IncomingPin d a ∧
      CappedBefore d a c δ ∧ CappedOutside d a h c δ ∧ ¬CappedShield d a h c t δ ∧
      CappedPocket d a w w δ ∧
      (∀ r h' c', BadCappedWindow hreg q d t δ r h' c' → h ≤ h') := by
  classical
  let Scope := {h | ∃ r c, BadCappedWindow hreg q d t δ r h c}
  obtain ⟨h₁,⟨r₁,c,R₁⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min Scope ⟨h₀,r₀,c₀,F⟩
  have H₁ := le_of_not_gt (Min h₀ ⟨r₀,c₀,F⟩)
  obtain ⟨r,a,h,w,k,hh,dr,ra,aw,wh,K,Kδ,Pin,Top,C,M,Pr,NP,Bef,Out,Seg,Root⟩ :=
    bad_capped_window_forces_pin hreg U J No R₁
  have E := hh.eq_or_lt.resolve_right (Min _ ⟨r,c,Root⟩)
  subst h₁
  have hc := Root.cap
  have ct := Root.ambient
  have da := dr.trans ra
  have at' := ((reach_le Top.1).trans hc.le).trans ct
  have Kh := Top.2 (quiet_outgoing_roof_reached hreg U C M at' Pin aw K)
  have Good (z : Ω) (za : z < a) :
      ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b := by
    obtain ⟨b,Z,Ba,R,NC,In⟩ := compatible_child_cofinal hreg U at' M C z za
    exact ⟨b,Z,Ba,R,NC,fun ⟨x,P⟩ => NP ⟨x,In _ P⟩⟩
  have Moves (z : Ω) (za : z < a) : ∃ b, z < b ∧ b < a ∧ AnyMotion (o) d b := by
    obtain ⟨b,Z,Ba,R⟩ := C _ (max_lt za da)
    have db := (le_max_right _ _).trans_lt Z
    exact ⟨b,(le_max_left _ _).trans_lt Z,Ba,
      (ChainActive.before hreg (.inr M) R db.le).resolve_left db.ne'⟩
  have NoExact (u : Ω) (au : a < u) : NoLift d a u := by
    obtain ⟨s,rs,sa,Ms⟩ := Moves r ra
    exact no_exact_capped_plateau_lift hreg U rs sa au (aw.le.trans (wh.le.trans hc.le)) ct Pr Root.moves Ms
  have Bad : ¬CappedShield d a h c t δ := fun H =>
    Root.shield_bad (capped_plateau_shield_transfer hreg U Root.moves ra (aw.trans wh) hc ct
      Top Pr NoExact Bef Seg H)
  have Pn : PinnedFrom d a w := ⟨da,aw,k,Pin⟩
  have wc := wh.le.trans hc.le
  have RB : RowBelowCap d a w t δ := by
    intro n i x y e V si yw yt R Md
    exact (capped_row_or_literal_roof hreg U Top hc ct C M Pr NP Good aw K Pin
      e V si R (yw.trans_le wc) Md).resolve_right (fun H => yw.ne H.2)
  have Cover : CappedPocket d a w w δ := by
    by_contra N
    obtain ⟨s,l,as,sl,lw,A,D,V,Q,Fail⟩ := no_cover_forces_narrow_defect hreg U da wc ct Pr NP
      Pn RB M Moves N
    obtain ⟨Mt,Pt,Ot,u,ul,Seed⟩ := narrow_active_seed hreg U J da wc ct RB NP Pin.reach Pr
      Q D lw M A V NoExact Fail
    have Smaller : BadCappedWindow hreg q d t δ s l w := by
      refine ⟨da.trans as,PlainAnchor.to_capped hreg A,Pt,Shell.of_geometry D,lw,wc.trans ct,
        Mt,Ot,?_,Fail,⟨u,Seed,ul⟩⟩
      intro n i x y e V' sy Md si dx xs yw
      rcases lt_or_ge (x i) a with xa | ax
      · exact Bef e V' (as.trans sy) Md si dx xa (yw.trans_le wc)
      exact Q.fixed e V' sy.le Md si ax xs yw
    exact Min _ ⟨s,w,Smaller⟩ (lw.trans wh)
  have High := Kh.lt_of_ne fun Eq => by
    subst k
    have Pa := narrow_pin_parent hreg U da (aw.le.trans wc) ct Pr Pn
    have Fix := capped_pinned_band_fixed hreg U Top hc ct le_rfl C M Pr NP Good NoExact Out aw K Pin Cover
    exact Bad ⟨Fix,fun _ => pinned_band_stops hreg U M Pa K (wc.trans ct) Cover⟩
  exact ⟨a,w,k,h,c,H₁,hc,ct,da,aw,K,High,Kδ,Pin,Top,C,M,Pr,NP,Bef,Out,Bad,Cover,
    fun r h' c' F' => le_of_not_gt (Min _ ⟨r,c',F'⟩)⟩

#print axioms least_capped_bad_is_high_and_left_covered
end LogicUnity.CrossRepo.DotJointPinsAccumulationLeastCappedHigh
