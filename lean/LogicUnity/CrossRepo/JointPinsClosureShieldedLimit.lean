import LogicUnity.CrossRepo.JointPinsClosureShieldedInput

/-!
# Producing the cofinal fixed levels at a limit of finite successors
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

include hreg in
theorem LayerEnd.not_step (L : LayerEnd j u) : ¬Step u := by
  rintro ⟨z,W⟩
  obtain ⟨_,g,k⟩ := L.limit hreg W.lt
  exact W.2 g k

theorem LayerEnd.shields (L : LayerEnd j u) (U : QuietObstruction q d t δ)
    (k : u ≤ t) (s : a ≤ j)
    (A : ∀ z, j < z → z < u → ShieldedLevel d a δ z) :
    ShieldsBelow hreg d a δ u := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro z g
  obtain ⟨x,m,y⟩ := L.limit hreg (max_lt g L.lt)
  obtain ⟨l,h⟩ := max_lt_iff.mp m
  have v := s.trans_lt h
  by_cases Q : AnyMotion (o) d x
  · obtain ⟨b,W⟩ := exists_covBy_of_noMaxOrder x
    have V := (le_of_not_gt (W.2 y)).lt_of_ne (fun e => L.not_step hreg ⟨_,e ▸ W⟩)
    refine ⟨_,(l.trans W.lt).le,v.trans W.lt,V,A _ (h.trans W.lt) V,?_⟩
    rintro ⟨_,H⟩
    obtain ⟨_,M⟩ := Q
    exact M.1.ne (U.quiet_at hreg H (V.le.trans k) _ _ _ (M.trim W).2 rfl 1
      (by decide) U.limit.1.le)
  exact ⟨_,l.le,v,y,A _ h y,Q⟩

theorem ProperBand.first_shields (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (L : LayerEnd a b) (k : b ≤ c) :
    ShieldsBelow hreg d a δ b := by
  refine L.shields hreg U (k.trans B.high) le_rfl ?_
  intro z h g
  refine ⟨((L.all _ g).resolve_left h.not_gt).level,?_⟩
  intro n x y i e s v l j m H
  rcases lt_or_ge (x i) a with f|f
  · exact B.first.hold hreg e (h.trans s).le v l j f H
  exact B.finite_touch hreg U e v l f (m.trans (g.le.trans k))
    ((L.all _ (m.trans_lt g)).resolve_left f.not_gt) H

theorem ProperBand.first_shielded (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : UniqueInputs hreg d a c)
    (J : LeastObstructionBound δ) (M : Motion (o) p d a)
    (L : LayerEnd a b) (N : Motion (o) r d b) (k : b ≤ c) :
    ShieldedInput hreg q d a p c t δ b r b r :=
  ⟨B,U,K,J,M,L,N,le_rfl,k,U.immediate hreg N,N,L.not_step hreg,
    B.first_shields hreg U L k⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LayerEnd.not_step
#print axioms LogicUnity.CrossRepo.JointPinsClosure.LayerEnd.shields
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.first_shields
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.first_shielded
