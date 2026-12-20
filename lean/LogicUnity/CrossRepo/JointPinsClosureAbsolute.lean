import LogicUnity.CrossRepo.JointPinsClosureLaterRegion

/-!
# Minimal mixed intervals across all upper bounds

Minimizing over both starts and ambient bounds forces the maximum
reachable from the first uncovered cut to equal the original maximum.
Every restart obstruction then has a later common start which takes
a motion down to the obstruction and admits a new restart.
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


variable {r δ : Ω} {i : ℕ}

def AbsoluteMinimum (t : Ω) := ∀ δ, MinimalMixed t δ

theorem absolute_in_gap (gap : S < C) :
    ∃ q t δ : Ω, Mixed q t δ ∧ AbsoluteMinimum t ∧ t < S := by
  obtain ⟨q,t,M⟩ := mixed_in_gap hreg gap
  obtain ⟨a,⟨b,δ,H⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {a | ∃ b δ, Mixed b a δ} ⟨t,q,S,M⟩
  exact ⟨b,a,δ,H,(fun w _ j r m => K _ ⟨r,w,m⟩ j),
    (le_of_not_gt (K _ ⟨q,S,M⟩)).trans_lt M.1.bound⟩

theorem ProperBand.eq_top (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (K : AbsoluteMinimum t) : c = t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r,w⟩ := exists_covBy_of_noMaxOrder c
  obtain ⟨v,h⟩ := exists_covBy_of_noMaxOrder r
  obtain ⟨x,y,g,l,M⟩ := B.motion hreg U w
  have D : ¬FixedBetween a c v := fun J =>
    M.1.ne (J _ _ _ M.2 w.lt h.lt 1 (by decide) (B.step.lt.trans g) (M.1.trans l).le)
  obtain ⟨b,z,N,J⟩ := (B.local_restart hreg U w h).local_child hreg D
  exact B.high.eq_or_lt.resolve_right fun k => K v _ (N.sub.trans_lt k) _ J

theorem ProperBand.below_move (B : ProperBand (o) d a p t t δ)
    (U : RestartObstruction q d t δ) (e : E n x y) (h : t < y n) (v : y n < δ)
    (j : i < n) (g : d < x i) (l : x i < y i) (u : y i ≤ t) :
    a < x i := by
  have M := B.mark hreg U e (B.low.trans_lt h) v j (g.trans l).le u
  have X := le_of_not_gt fun w => l.ne (B.first.hold hreg e
    ((B.step.le.trans B.low).trans h.le) v j g.le w M).1
  exact B.over hreg U e v j (X.trans_lt l) u

include hreg in
theorem AbsoluteMinimum.beyond (K : AbsoluteMinimum t)
    (T : Region q t δ) (e : E n x y) (h : t < x n) (v : y n < δ)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ d a p b, RestartObstruction q d t δ ∧ ProperBand (o) d a p t t δ ∧
      Motion (o) p d a ∧ RestartRegion a p t δ ∧
      p < b ∧ LevelNet a b δ ∧ Region b t δ ∧ b < x i := by
  obtain ⟨d,U,F⟩ := (K δ).obstruction hreg T e h v j g l u
  obtain ⟨a,L⟩ := U.proper_end hreg
  obtain ⟨p,c,B⟩ := L.band hreg U
  obtain rfl := B.eq_top hreg U K
  have H := B.below_move hreg U e (h.trans_le (e.shape.le _ le_rfl)) v j F l u
  have R := B.global_restart hreg U
  obtain ⟨b,N,Y,r⟩ := (K δ).local_restart hreg R e h v j H l u
  exact ⟨d,a,p,b,U,B,L.motion hreg U B.step,R,N.past,N.net,Y,r⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.absolute_in_gap
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.eq_top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.AbsoluteMinimum.beyond
