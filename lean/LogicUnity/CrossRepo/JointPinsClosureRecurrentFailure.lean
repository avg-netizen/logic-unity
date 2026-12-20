import LogicUnity.CrossRepo.JointPinsClosureMovingEndpoint

/-!
# The first failed recurrence test either passes at the next limit or reaches the original top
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


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}

def EndpointFault (a v : Ω) :=
  (∃ x y, Motion a v x y ∧ ¬y ⋖ v) ∨
  (∃ x y s, Motion a s x y ∧ y ⋖ s ∧ s ⋖ v ∧ Reach y v)

def LimitPassage (a d v t δ : Ω) :=
  ∃ j l, LayerEnd v j ∧ j ⋖ l ∧ Motion (o) l d j ∧
    (∀ z, AnyMotion (o) d z → z ≤ t → z ≤ j) ∧
    Passage d a l t δ ∧ ¬OpenActions a j ∧ EndpointFault a v

def TopPassage (d a u w t δ : Ω) :=
  Passage a u w t δ ∧ (∀ z, d < z → z < u → Reach z t → z = a) ∧
    (∀ {n : ℕ} {x y : ℕ → Ω} {i : ℕ}, E n x y → w < y n → y n < δ →
      i < n → d ≤ x i → x i < u → x i = y i) ∧
    ∀ l, t ⋖ l → ∃ x y, u < x ∧ HighPair a t l x y

theorem MovingInterval.recurrent_split
    (K : PriorPassages RecurrentActions q d t δ)
    (D : MovingInterval hreg q d a p c t δ b r u w v)
    (L : ¬Step u) (maximal : ∀ z, ControlledLimit hreg q d a p c t δ b r z → z ≤ u)
    (N : ¬Passable RecurrentActions d t δ) :
    c = t ∧ ((v < t ∧ LimitPassage hreg a d v t δ) ∨ (v = t ∧ TopPassage d a u w t δ)) := by
  have H := D.inside hreg L
  rcases D.upper.eq_or_lt with h|h
  · obtain ⟨g,Y⟩ := D.at_end hreg h H
    subst v
    exact ⟨Y,.inr ⟨rfl,D.end_passage hreg rfl g,fun _ => D.end_gap hreg rfl g,
      fun e k b j => D.quiet_end hreg rfl g e k b j,fun _ => D.high_pair hreg rfl g⟩⟩
  obtain ⟨j,Z,k,⟨l,M⟩,P,V⟩ := D.final_limit hreg K H h maximal N
  obtain ⟨rfl,R⟩ := D.limit_pass hreg Z k M P
  exact ⟨rfl,.inl ⟨h,j,l,Z,D.stuck.immediate hreg M,M,P,R,V,D.limit_endpoint hreg Z k V⟩⟩

theorem ProperBand.recurrent_failure (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorPassages RecurrentActions q d t δ)
    (N : ¬Passable RecurrentActions d t δ) :
    c = t ∧ ∃ b r u w v, MovingInterval hreg q d a p c t δ b r u w v ∧ ¬Step u ∧
      ((v < t ∧ LimitPassage hreg a d v t δ) ∨ (v = t ∧ TopPassage d a u w t δ)) := by
  obtain ⟨b,r,_,L,k,_,⟨s,Q⟩,_⟩ := B.first_limit_input hreg U M J K N
    (fun _ A => A.recurrent)
  obtain ⟨u,⟨Y,w,D⟩,R⟩ := greatest_control hreg B U K J M L Q k
  obtain ⟨v,T⟩ := D.interval hreg
  obtain ⟨g,H⟩ := T.recurrent_split hreg K Y (fun _ h => R h) N
  exact ⟨g,b,s,u,w,v,T,Y,H⟩

theorem recurrent_failure_in_gap (gap : S < C) :
    ∃ q d a p t δ b r u w v, δ ≤ S ∧ PriorPassages RecurrentActions q d t δ ∧
      ¬Passable RecurrentActions d t δ ∧
      MovingInterval hreg q d a p t t δ b r u w v ∧ ¬Step u ∧
      ((v < t ∧ LimitPassage hreg a d v t δ) ∨ (v = t ∧ TopPassage d a u w t δ)) := by
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base,fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_,_,_,_,e,s,v,j,g,l,u⟩ := X.witness
  obtain ⟨d,U,_,K,N⟩ := V.minimal.first_unpassed hreg V.base RecurrentActions e s v j g l u
  obtain ⟨a,p,c,B,M⟩ := U.proper_band hreg
  obtain ⟨rfl,b,r,z,w,V,R⟩ := B.recurrent_failure hreg U M J K N
  exact ⟨_,_,_,_,_,_,b,r,z,w,V,h,K,N,R⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.recurrent_split
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.recurrent_failure
#print axioms LogicUnity.CrossRepo.JointPinsClosure.recurrent_failure_in_gap
