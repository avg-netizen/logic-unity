import LogicUnity.CrossRepo.JointPinsClosureFiniteEndTop

/-!
# A later region beyond the first stuck limit

At the least obstruction bound, a finite last descent gives a full
restart. In particular the first stuck limit is strictly below a
further genuine region, for the same maximum and high movement.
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

open JointPinsClosureStuckLimit (BelowStuckLimitDichotomy StuckLimit stuck_limit_properBand_in_gap)
variable {s' : Ω}

include hreg in
theorem finite_end_bound (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) :
    AbsoluteMinimum t ∧ ∀ s', t ⋖ s' → s' ⋖ δ := by
  have E' := U.moving
  unfold FixedBetween at E'
  push Not at E'
  obtain ⟨n,x,y,e,h,v,i,j,g,l,m⟩ := E'
  have z := U.limit.1.trans g
  have T := U.base.proper _ _ _ e v _ j z.le l
  obtain ⟨d',W,_⟩ := U.minimal.obstruction hreg U.base e h v j z
    ((e.shape.le _ j.le).lt_of_ne m) T
  exact ⟨J.absolute hreg W,fun _ w => J.endpoint hreg W w⟩

theorem FiniteEndBand.restart (D : FiniteEndBand hreg q d a p t t δ b r)
    (J : LeastObstructionBound δ) : RestartRegion a r t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s',w⟩ := exists_covBy_of_noMaxOrder t
  have k := (finite_end_bound hreg D.stuck J).2 _ w
  exact D.restricted hreg w D.stuck.base.bound le_rfl
    (fun _ h => Or.inl (k.le_of_lt h)) (fun _ _ h u => (h.not_ge u).elim)

theorem FiniteEndBand.advance (D : FiniteEndBand hreg q d a p t t δ b r)
    (J : LeastObstructionBound δ)
    (e : E n x y) (h : t < x n) (v : y n < δ) (j : i < n)
    (g : d < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ w, RestartChild a r w t t δ ∧ Region w t δ ∧ w < x i := by
  have k := D.below.trans (h.trans_le (e.shape.le _ le_rfl))
  have L := lt_of_not_ge fun y' => l.ne (D.touch hreg e v k j g.le y' u).1
  exact D.stuck.minimal.local_restart hreg (D.restart hreg J) e h v j
    ((D.layer_top hreg).le.trans_lt L) l u

theorem finite_end_at_stuck (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (K : BelowStuckLimitDichotomy hreg q d t δ) :
    ∃ a p b r, FiniteEndBand hreg q d a p t t δ b r ∧
      (b = a ∨ p ⋖ b) ∧ RestartRegion a r t δ := by
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨b,r,D,N⟩ := B.finite_end hreg U K M
  obtain rfl := D.eq_top hreg (finite_end_bound hreg U J).1
  exact ⟨a,p,b,r,D,N,D.restart hreg J⟩

theorem later_than_stuck_in_gap (gap : S < C) :
    ∃ δ q d t a p b r w, δ ≤ S ∧ LeastObstructionBound δ ∧
      StuckLimit q d t δ ∧ BelowStuckLimitDichotomy hreg q d t δ ∧
      FiniteEndBand hreg q d a p t t δ b r ∧ (b = a ∨ p ⋖ b) ∧
      RestartRegion a r t δ ∧ RestartChild a r w t t δ ∧ Region w t δ ∧
      d < a ∧ r < w ∧ Mixed w t δ := by
  obtain ⟨δ,q,t,d,_,_,_,l,J,H,K,U,_⟩ := stuck_limit_properBand_in_gap hreg gap
  obtain ⟨a,p,b,r,D,N,R⟩ := finite_end_at_stuck hreg U J K
  have E' := U.moving
  unfold FixedBetween at E'
  push Not at E'
  obtain ⟨n,x,y,e,h,v,i,j,g,z,m⟩ := E'
  have T := U.base.proper _ _ _ e v _ j (U.limit.1.trans g).le z
  obtain ⟨w,A,B,u⟩ := D.advance hreg J e h v j g ((e.shape.le _ j.le).lt_of_ne m) T
  exact ⟨δ,q,d,t,a,p,b,r,w,l,J,H,K,D,N,R,A,B,D.first.1,A.past,B,
    fun L => m (L _ _ _ e h v _ j u z)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteEndBand.advance
#print axioms LogicUnity.CrossRepo.JointPinsClosure.finite_end_at_stuck
#print axioms LogicUnity.CrossRepo.JointPinsClosure.later_than_stuck_in_gap
