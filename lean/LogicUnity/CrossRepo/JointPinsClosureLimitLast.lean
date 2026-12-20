import LogicUnity.CrossRepo.JointPinsClosureFlatRoof

/-!
# The last input at the first failure of a finite threshold

Given finite thresholds for all earlier passages, the only
remaining possibility at a failed passage is an actual descent
from the first limit past the proper end.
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


open JointPinsFiniteGapRigidity

theorem ProperBand.bounded_last (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (L : LayerEnd a b) (v : b ≤ c)
    (K : ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ b) :
    (∃ z r, FiniteEndBand hreg q d a p c t δ z r) ∨ AnyMotion (o) d b := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let A := {x | ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ x}
  obtain ⟨z,Z,N⟩ := (@wellFounded_lt Ω _ _).has_min A ⟨b,K⟩
  have G := Z _ ⟨_,M⟩ (B.step.le.trans B.low)
  have w := le_of_not_gt (N _ K)
  have H (s) (l : s < z) : ∃ y, s < y ∧ y ≤ z ∧ AnyMotion (o) d y := by
    have V : ¬∀ y, AnyMotion (o) d y → y ≤ c → y ≤ s := fun D => N _ D l
    push Not at V
    obtain ⟨y,T,u,h⟩ := V
    exact ⟨y,h,Z _ T u,T⟩
  rcases w.eq_or_lt with rfl|w
  · refine .inr (Classical.byContradiction (fun J =>
      J ((B.limit_liftable hreg U L v).flat.motion hreg
        (Reach.lower B.top.1 L.lt.le v) M.lo B.first.lt.le L.lt ?_)))
    intro s g
    obtain ⟨y,h,l,Y⟩ := H _ g
    exact ⟨y,h,l.lt_of_ne (fun r => J (r ▸ Y)),Y⟩
  have D := (L.all _ w).resolve_left G.not_gt
  have W : AnyMotion (o) d z := by
    obtain ⟨m,Y⟩ := D
    cases m with
    | zero =>
      obtain rfl := iterSucc_zero.mp Y
      exact ⟨_,M⟩
    | succ m =>
      obtain ⟨x,_,V⟩ := Y
      obtain ⟨y,h,s,Y⟩ := H _ V.lt
      exact le_antisymm s (le_of_not_gt (V.2 h)) ▸ Y
  obtain ⟨r,t⟩ := exists_covBy_of_noMaxOrder z
  obtain ⟨_,T⟩ := W
  exact .inl ⟨_,_,B,U,M,D,t,B.finite_below hreg U (D.next t),T.trim t,Z⟩

theorem ProperBand.limit_last (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorPassages FiniteLayer q d t δ)
    (N : ¬Passable FiniteLayer d t δ) :
    ∃ b r, LayerEnd a b ∧ b ≤ c ∧ b ⋖ r ∧ Motion (o) r d b ∧
      ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ b := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Y : ¬NearLayer a c :=
    fun V => B.infinite hreg U (V.resolve_left (B.step.le.trans B.low).not_gt)
  obtain ⟨b,v,L⟩ := layer_end Y
  have T := fun z H l => B.reflect_bound hreg U K M L (r := z) H l
  rcases B.bounded_last hreg U M L v T with ⟨z,r,D⟩|⟨_,H⟩
  · obtain rfl := D.eq_top hreg (finite_end_bound hreg U J).1
    exact (N ⟨_,_,D.passage hreg J,.inr (D.layer_top hreg)⟩).elim
  obtain ⟨r,w⟩ := exists_covBy_of_noMaxOrder b
  exact ⟨b,r,L,v,w,H.trim w,T⟩

theorem limit_last_in_gap (gap : S < C) :
    ∃ q d a p c t δ b r, δ ≤ S ∧ LeastObstructionBound δ ∧
      QuietObstruction q d t δ ∧ PriorPassages FiniteLayer q d t δ ∧
      ¬Passable FiniteLayer d t δ ∧ ProperBand (o) d a p c t δ ∧
      Motion (o) p d a ∧ LayerEnd a b ∧ b ≤ c ∧ b ⋖ r ∧ Motion (o) r d b ∧
      ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ b := by
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base,fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_,_,_,_,e,s,v,j,g,l,u⟩ := X.witness
  obtain ⟨d,U,_,K,N⟩ := V.minimal.first_unpassed hreg V.base FiniteLayer e s v j g l u
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨b,r,Z⟩ := B.limit_last hreg U M J K N
  exact ⟨q,d,a,p,c,t,δ,b,r,h,J,U,K,N,B,M,Z⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.limit_last
#print axioms LogicUnity.CrossRepo.JointPinsClosure.limit_last_in_gap
