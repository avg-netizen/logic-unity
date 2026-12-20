import LogicUnity.CrossRepo.JointPinsClosureLevelFollowing

/-!
# Prefix levels at every activated roof through a moving input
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


variable {u w v z' : Ω}

theorem ProperBand.level_cover (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages LevelActions q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (R : AnyMotion (o) d u) (k : u ≤ c) (g : a ≤ v) (h : v < u) :
    PrefixLevel a v ∨ ∃ w, AnyMotion (o) d w ∧ Age a w v := by
  classical
  rcases lt_or_ge v b with l|l
  · exact .inl ((L.all _ l).resolve_left g.not_gt).level
  obtain ⟨w,m,w',W,J⟩ := B.level_greatest_before hreg U K M L ⟨_,N⟩ l (h.le.trans k)
  by_cases A : Age a w v
  · exact .inr ⟨_,W,A⟩
  have y := L.lt.trans_le m
  have X : ∃ z, w ≤ z ∧ z < v ∧ PrefixLevel a z := by
    by_contra! H
    exact A (age_no_level hreg y w' H)
  obtain ⟨s,⟨ws,sv,S'⟩,H⟩ := (@wellFounded_lt Ω _ _).has_min
    {z | w ≤ z ∧ z < v ∧ PrefixLevel a z} X
  have T := age_no_level hreg y ws (fun _ z l p => H _ ⟨z,l.trans sv,p⟩ l)
  obtain ⟨s',z,D,E,_,V⟩ := B.level_following hreg U K M L N R k W m T S' (sv.trans h)
  have z' : v < z := by
    have H' : s ≤ s' := D.elim Eq.ge (fun r => r.1.le)
    exact lt_of_not_ge fun t => ((ws.trans H').trans_lt E.lt).not_ge (J _ V t)
  have q' := E.le_of_lt z'
  rcases D with rfl|⟨e,_⟩
  · exact (sv.not_ge q').elim
  have Q := le_antisymm q' (le_of_not_gt (e.2 sv))
  exact .inl (Q.symm ▸ S'.next e)

theorem ProperBand.level_no_age (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages LevelActions q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (R : AnyMotion (o) d u) (k : u ≤ c) (h : v < u) (A : Age a v u) : False := by
  rcases B.level_cover hreg U K M L N R k A.lo.le h with V|⟨w,W,T⟩
  · exact h.not_ge (V.blocks A le_rfl)
  exact B.separate hreg U K M R k W (T.le.trans_lt h) (E.comp T A)


theorem ProperBand.level_before_mover (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages LevelActions q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (R : AnyMotion (o) d u) (k : u ≤ c) (h : u ⋖ w) :
    LevelActions a w := by
  intro s x y D l
  have j := h.le_of_lt (D.hi.trans_le l)
  have f := D.1.trans_le j
  have y' := j.lt_of_ne (fun e => B.level_no_age hreg U K M L N R k f (e ▸ age_motion D))
  obtain ⟨z,W,A⟩ := (B.level_cover hreg U K M L N R k D.lo.le f).resolve_left
    (fun V => D.1.not_ge (V.blocks (age_motion D) le_rfl))
  have Y : s ≤ u := by
    rcases l.eq_or_lt with v|v
    · have J : LevelActions a u := by
        intro s' x' y'' D' e
        have g := D'.1.trans_le (D'.hi.le.trans e)
        obtain ⟨t,T,H⟩ := (B.level_cover hreg U K M L N R k D'.lo.le g).resolve_left
          (fun l => D'.1.not_ge (l.blocks (age_motion D') le_rfl))
        exact B.reflect_level hreg U K M R k T (H.le.trans_lt g) H.lo D' (.inr H) e
      exact ((J.immediate hreg D y').2 y' (h.lt.trans_eq v.symm)).elim
    exact h.le_of_lt v
  exact B.reflect_level hreg U K M R k W (A.le.trans_lt f) A.lo D (.inr A) Y

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.level_cover
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.level_no_age
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.level_before_mover
