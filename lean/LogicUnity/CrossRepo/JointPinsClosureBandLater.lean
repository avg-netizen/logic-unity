import LogicUnity.CrossRepo.JointPinsClosureBandRestart

/-!
# A shorter restart and a later motion

The local restart has a moved pair at its first roof past the
new endpoint. If the endpoint has strictly decreased, minimality
forces a later motion to the original boundary.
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



variable {r v : Ω}

variable {δ : Ω}

theorem ProperBand.local_restart (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (w : c ⋖ r) (h : r ⋖ v) :
    RestartRegion a p c v := by
  have k := U.room B.high w
  exact B.restricted hreg U w (w.lt.trans h.lt) (le_of_not_gt (h.2 k))
    (fun _ l => Or.inl (h.le_of_lt l)) (fun _ _ z _ j M =>
      (h.le_of_lt j).not_gt ((le_of_not_gt (w.2 z)).trans_lt M.hi))

theorem ProperBand.later (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (w : c ⋖ r) (l : c < t) :
    ∃ z, r < z ∧ z ≤ t ∧ AnyMotion (o) d z := by
  classical
  obtain ⟨x,y,g,k,M⟩ := B.motion hreg U w
  have r' := U.room B.high w
  by_contra! N
  have R := B.restricted hreg U w (B.high.trans_lt U.base.bound) le_rfl
    (fun _ _ => Or.inr l) (by
      intro z h u v _ H
      rcases (le_of_not_gt (w.2 u)).eq_or_lt with rfl|q'
      · exact M.1.ne (U.quiet_at hreg H v _ _ _ M.2 rfl 1
          (by decide) ((U.limit.1.trans B.first.lt).trans (B.step.lt.trans g)).le)
      exact N _ q' v ⟨h,H⟩)
  have D : ¬FixedBetween a c δ := fun J =>
    M.1.ne (J _ _ _ M.2 w.lt r' 1 (by decide) (B.step.lt.trans g) (M.1.trans k).le)
  obtain ⟨_,_,A,J⟩ := R.local_child hreg D
  exact U.minimal _ (A.sub.trans_lt l) _ J

theorem local_restart_in_gap (gap : S < C) :
    ∃ q d a p c t r v x y, RestartObstruction q d t S ∧
      ProperBand (o) d a p c t S ∧ c ⋖ r ∧ r ⋖ v ∧
      RestartRegion a p c v ∧ p < x ∧ y < c ∧ Motion (o) p d a ∧ Motion a r x y ∧
      (c = t ∨ ∃ z, r < z ∧ z ≤ t ∧ AnyMotion (o) d z) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q,d,a,p,c,t,r,x,y,U,B,w,g,l,J,M⟩ := band_in_gap hreg gap
  obtain ⟨v,h⟩ := exists_covBy_of_noMaxOrder r
  exact ⟨q,d,a,p,c,t,r,v,x,y,U,B,w,h,B.local_restart hreg U w h,g,l,J,M,
    B.high.eq_or_lt.imp_right (B.later hreg U w)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.local_restart_in_gap
