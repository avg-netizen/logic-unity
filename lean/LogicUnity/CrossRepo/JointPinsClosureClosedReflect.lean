import LogicUnity.CrossRepo.JointPinsClosureClosedActions

/-!
# Reflection of a long motion and of a reach through an activated roof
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

theorem ProperBand.closed_immediate (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages ClosedActions q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d r) (h : r ≤ c)
    (V : AnyMotion (o) d b) (m : b < r) (g : a < b)
    (D : Motion a u w v) (s : w ≤ b ∨ Age a b w) (z : u ≤ r) : v ⋖ u := by
  classical
  refine ⟨D.hi,?_⟩
  intro l i j
  let F : Finset Ω := {v,l,u}
  obtain ⟨_,_,T,_,D',X,_,_,_,H,_,_⟩ :=
    B.reflect_action hreg U K M N h V m g D s z F (by
      intro k q
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at q
      rcases q with rfl|rfl|rfl
      exacts [D.hi.le.trans z,j.le.trans z,z])
  have L : l ∈ F := by simp [F]
  exact (T.immediate _ _ _ D' X).2 (H.mono _ (by simp [F]) _ L i)
    (H.mono _ L _ (by simp [F]) j)

theorem ProperBand.closed_stop (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages ClosedActions q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d r) (h : r ≤ c)
    (V : AnyMotion (o) d b) (m : b < r) (g : a < b)
    (D : Motion a u w v) (s : w ≤ b ∨ Age a b w) (p' : u < j) (z : j ≤ r)
    (A : Reach v j) : False := by
  classical
  let F : Finset Ω := {v,u,j}
  obtain ⟨_,f,T,Q,D',X,_,_,_,H,_,_⟩ :=
    B.reflect_action hreg U K M N h V m g D s (p'.le.trans z) F (by
      intro k q
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at q
      rcases q with rfl|rfl|rfl
      exacts [(D.hi.trans p').le.trans z,p'.le.trans z,z])
  have L : j ∈ F := by simp [F]
  have Z : Reach (f v) (f j) := H.keep _ _ _ A (fun _ _ => ⟨by simp [F],L⟩)
  exact T.stop _ _ _ _ D' (H.mono _ (by simp [F]) _ L p')
    (Q.blocks (Z.param (D'.lo.trans D'.1)) (D'.hi.le.trans X)) Z

include hreg in
theorem first_level_before (g : a < j) (k : j ≤ u) (H : ¬Age a j u) :
    ∃ s, j ≤ s ∧ s < u ∧ Age a j s ∧ PrefixLevel a s := by
  obtain ⟨s,⟨l,h,T⟩,Q⟩ := (@wellFounded_lt Ω _ _).has_min
    {s | j ≤ s ∧ s < u ∧ PrefixLevel a s} (missing_age hreg g k H)
  exact ⟨_,l,h,age_no_level hreg g l (fun _ v w D => Q _ ⟨v,w.trans h,D⟩ w),T⟩

include hreg in
theorem immediate_from_limit (D : Motion a l j k) (p : k < u)
    (H : ¬Age a k u)
    (T : ∀ s ≤ u, Motion a s j k → k ⋖ s) : k ⋖ l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨x,y⟩ := exists_covBy_of_noMaxOrder k
  obtain ⟨s,L,h,V,W⟩ := first_level_before hreg (D.lo.trans D.1) p.le H
  have S' := motion_roof_age (D.trim y) y
  have f := L.lt_of_ne (fun e => y.lt.not_ge ((show PrefixLevel a k from e.symm ▸ W).blocks
    S' D.1.le))
  rcases le_or_gt l u with z|z
  · exact T _ z D
  obtain ⟨s',E⟩ := exists_covBy_of_noMaxOrder s
  have B := high_shorten D W V f (h.trans z) E
  exact ((T _ (le_of_not_gt (E.2 h)) B.motion).2 f E.lt).elim

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.closed_immediate
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.closed_stop
#print axioms LogicUnity.CrossRepo.JointPinsClosure.first_level_before
#print axioms LogicUnity.CrossRepo.JointPinsClosure.immediate_from_limit
