import LogicUnity.CrossRepo.JointPinsClosureTestedEndTop

/-!
# Advancing through the first limit past the proper end

The first failure for finite thresholds always advances with a
tested threshold. The first failure for tested thresholds must
have a descent strictly past the first limit.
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


variable {P : Ω → Ω → Prop}

theorem ProperBand.limit_passage (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorPassages FiniteLayer q d t δ)
    (N : ¬Passable FiniteLayer d t δ) :
    c = t ∧ ∃ b r, LayerEnd a b ∧ TestedEndBand hreg q d a p t t δ b r ∧
      Passage d a r t δ := by
  obtain ⟨b,r,L,v,w,H,T⟩ := B.limit_last hreg U M J K N
  have R := B.limit_recurrent hreg U L v
  have D : TestedEndBand hreg q d a p c t δ b r :=
    ⟨B,U,⟨_,K⟩,M,L.lt,fun _ => L.all_tests w R,w,v,H,T⟩
  obtain rfl := D.eq_top hreg (finite_end_bound hreg U J).1
  exact ⟨rfl,_,_,L,D,D.passage hreg J⟩

theorem ProperBand.past_limit (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorPassages P q d t δ)
    (N : ¬Passable SpanTests d t δ) (L : LayerEnd a b) :
    ∃ z, b < z ∧ z ≤ c ∧ AnyMotion (o) d z := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have v : b ≤ c := le_of_not_gt fun w =>
    B.infinite hreg U ((L.all _ w).resolve_left (B.step.le.trans B.low).not_gt)
  by_contra! X
  have T (z) (H : AnyMotion (o) d z) (l : z ≤ c) := le_of_not_gt fun g => X z g l H
  rcases B.bounded_last hreg U M L v T with ⟨z,r,D⟩|⟨_,H⟩
  · obtain rfl := D.eq_top hreg (finite_end_bound hreg U J).1
    exact N ⟨_,_,D.passage hreg J,.inr fun _ s u =>
      ((D.layer_top hreg).lower s u).test.raise u⟩
  obtain ⟨r,w⟩ := exists_covBy_of_noMaxOrder b
  have D : TestedEndBand hreg q d a p c t δ b r :=
    ⟨B,U,⟨_,K⟩,M,L.lt,fun _ => L.all_tests w (B.limit_recurrent hreg U L v),
      w,v,H.trim w,T⟩
  exact N (D.passable hreg J)

theorem past_limit_in_gap (gap : S < C) :
    ∃ q d a p c t δ b z, δ ≤ S ∧ LeastObstructionBound δ ∧
      QuietObstruction q d t δ ∧ PriorPassages SpanTests q d t δ ∧
      ¬Passable SpanTests d t δ ∧ ProperBand (o) d a p c t δ ∧
      Motion (o) p d a ∧ LayerEnd a b ∧ AnyMotion (o) d b ∧ Recurrent b ∧
      b < z ∧ z ≤ c ∧ AnyMotion (o) d z ∧ ¬Age a b z := by
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base,fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_,_,_,_,e,s,v,j,g,l,u⟩ := X.witness
  obtain ⟨d,U,_,K,N⟩ := V.minimal.first_unpassed hreg V.base SpanTests e s v j g l u
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  have Y : ¬NearLayer a c :=
    fun V => B.infinite hreg U (V.resolve_left (B.step.le.trans B.low).not_gt)
  obtain ⟨b,v,L⟩ := layer_end Y
  obtain ⟨z,L',k,w,H⟩ := B.past_limit hreg U M J K N L
  have A := (B.limit_liftable hreg U L v).terminal
    (Reach.lower B.top.1 (L.lt.trans L').le k) L'.le
  have Z := A.pull_motion hreg L'.le H (B.first.lt.trans L.lt)
  exact ⟨q,d,a,p,c,t,δ,b,z,h,J,U,K,N,B,M,L,Z,B.limit_recurrent hreg U L v,
    L',k,⟨_,H⟩,B.separate hreg U K M ⟨_,H⟩ k Z L'⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.limit_passage
#print axioms LogicUnity.CrossRepo.JointPinsClosure.past_limit_in_gap
