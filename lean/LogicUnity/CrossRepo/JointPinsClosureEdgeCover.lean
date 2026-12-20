import LogicUnity.CrossRepo.JointPinsClosureEdgeFollowing

/-!
# Passing the first failure of the one-step interior test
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

theorem ProperBand.edge_cover (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages EdgeActions q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (R : AnyMotion (o) d u) (k : u ≤ c) (g : a ≤ v) (h : v < u) :
    PrefixLevel a v ∨ ∃ w, AnyMotion (o) d w ∧ Age a w v := by
  classical
  rcases lt_or_ge v b with l|l
  · exact .inl ((L.all _ l).resolve_left g.not_gt).level
  obtain ⟨w,m,w',W,J⟩ := B.edge_greatest_before hreg U K M L ⟨_,N⟩ l (h.le.trans k)
  by_cases A : Age a w v
  · exact .inr ⟨_,W,A⟩
  have y := L.lt.trans_le m
  have X : ∃ z, w ≤ z ∧ z < v ∧ PrefixLevel a z := by
    by_contra! H
    exact A (age_no_level hreg y w' H)
  obtain ⟨s,⟨ws,sv,S'⟩,H⟩ := (@wellFounded_lt Ω _ _).has_min
    {z | w ≤ z ∧ z < v ∧ PrefixLevel a z} X
  have T := age_no_level hreg y ws (fun _ z l p => H _ ⟨z,l.trans sv,p⟩ l)
  obtain ⟨s',z,D,E,_,V⟩ := B.edge_following hreg U K M L N R k W m T S' (sv.trans h)
  have z' : v < z := by
    have H' : s ≤ s' := D.elim Eq.ge (fun r => r.1.le)
    exact lt_of_not_ge fun t => ((ws.trans H').trans_lt E.lt).not_ge (J _ V t)
  have q' := E.le_of_lt z'
  rcases D with rfl|⟨e,_⟩
  · exact (sv.not_ge q').elim
  have Q := le_antisymm q' (le_of_not_gt (e.2 sv))
  exact .inl (Q.symm ▸ S'.next e)

theorem ProperBand.edge_no_age (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages EdgeActions q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (R : AnyMotion (o) d u) (k : u ≤ c) (h : v < u) (A : Age a v u) : False := by
  rcases B.edge_cover hreg U K M L N R k A.lo.le h with V|⟨w,W,T⟩
  · exact h.not_ge (V.blocks A le_rfl)
  exact B.separate hreg U K M R k W (T.le.trans_lt h) (E.comp T A)

theorem ProperBand.edge_before_mover (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages EdgeActions q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (R : AnyMotion (o) d u) (k : u ≤ c) (h : u ⋖ w) :
    InnerSteps a w := by
  intro s x y j l D m n p A
  have H := h.le_of_lt p
  have g := (D.1.trans (D.hi.trans (m.trans n))).trans_le H
  obtain ⟨z,W,T⟩ := (B.edge_cover hreg U K M L N R k D.lo.le g).resolve_left
    (fun V => D.1.not_ge (V.blocks (age_motion D) le_rfl))
  exact B.reflect_steps hreg U K M R k W (T.le.trans_lt g) T.lo D (.inr T) m n H A

theorem ProperBand.edge_pass (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorPassages EdgeActions q d t δ)
    (N : ¬Passable EdgeActions d t δ) :
    ∃ b r u w v, CappedEnd hreg q d a p c t δ b r u w v ∧
      c = t ∧ Passage d a v t δ ∧ InnerSteps a w ∧ Age a w v ∧
      InnerSteps a v ∧ ¬EdgeActions a w := by
  obtain ⟨b,r,u,w,D⟩ := B.capped_band hreg U M J K N
    (fun _ F _ _ _ _ M g l _ => F _ _ _ M (g.trans l).le)
    (fun _ => B.edge_greatest hreg U K M)
  have T := B.edge_before_mover hreg U K M D.layer D.next ⟨_,D.motion⟩ D.low D.step
  obtain ⟨v,A,Y,H⟩ := D.inner_cap hreg T
  have R := Y.total hreg
  exact ⟨_,_,_,_,_,Y,R.1,R.2,T,A,H,fun L => N ⟨_,_,R.2,.inr (L.transport A)⟩⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.edge_cover
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.edge_no_age
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.edge_before_mover
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.edge_pass
