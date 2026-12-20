import LogicUnity.CrossRepo.JointPinsClosureEdgeReset

/-!
# A closure law expressed solely in terms of moving edges

Any failed successor must either move to its predecessor or admit
a concrete finite failure of the reset at an incident proper pair.
If the successor is input-rigid, such a pair necessarily crosses
the whole interval to its first trap.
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


open JointPinsSuccInsertInduction (CanSlideUp leastTrap
  canSlideUp_of_lowerPin_and_not_fixedParam)

theorem ClosedReset.age (D : ClosedReset q p a) (w : q ⋖ p) (l : p < a) (V : Age q a b) :
    Age p a b := by
  classical
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j k h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact l
  · intro i j k h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact l.trans_le V.le
  · intro i h
    interval_cases i
    exacts [le_rfl,V.le]
  intro F low
  obtain ⟨B,L,C',U⟩ := close_test (insert q (insert p F))
  have Q : q ∈ B := L (by simp)
  have P : p ∈ B := L (by simp)
  have Z : F ⊆ B := fun _ m => L (by simp [m])
  obtain ⟨f,H⟩ := E.respond V B (by
    intro z m
    obtain ⟨s,r,k⟩ := U _ m
    refine k.trans_lt ?_
    simp only [Finset.mem_insert] at r
    rcases r with rfl|rfl|r
    exacts [V.lo.trans_le V.le,l.trans_le V.le,low _ r])
  have G : PosCopy a q B f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have fq : f q = q := H.pin 0 (by decide) Q
  have K := (D q B f G C' Q P fq).restrict Z
  refine ⟨_,K.mono,?_,?_,K.bound,K.keep⟩
  · intro z m u
    rcases (w.le_of_lt u).eq_or_lt with rfl|t
    · exact (Function.update_of_ne w.lt.ne _ _).trans fq
    exact K.fix _ m t
  intro i h m
  interval_cases i
  · exact Function.update_self ..
  exact (lt_irrefl b (low _ m)).elim

include hreg in
theorem successor_edges (w : q ⋖ p) (l : p < a) (V : FixedParam a q)
    (N : ∀ c, ¬Motion (o) c q p) (D : EdgeReset q p) : FixedParam a p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra K
  have A := canSlideUp_of_lowerPin_and_not_fixedParam
    (fun _ h => V.mono_left (w.le_of_lt h)) l ⟨q,w.lt⟩ ((lowerPin_of_covBy w).below _) K
  have I : InputRigid (o) q :=
    fun _ _ M => K (successor_of_motion hreg w l V M)
  exact K (fun _ h => (reset_of_edges hreg A w I N D a).age w l (V _ h))

include hreg in
theorem successor_rigid (w : q ⋖ p) (l : p < a) (V : FixedParam a q)
    (J : InputRigid (o) p)
    (L : ∀ b r, Motion (o) b p r → r ≤ leastTrap l.le) : FixedParam a p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra K
  have A := canSlideUp_of_lowerPin_and_not_fixedParam
    (fun _ h => V.mono_left (w.le_of_lt h)) l ⟨q,w.lt⟩ ((lowerPin_of_covBy w).below _) K
  have I : InputRigid (o) q :=
    fun _ _ M => K (successor_of_motion hreg w l V M)
  refine K (successor_edges hreg w l V (fun _ => J _ q) ?_)
  intro u b F f H D Q P Z n x y e M i j h k
  have W := descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
    (e.shape.right _ _ j le_rfl) h
  rcases k with X|Y
  · exact (h.ne (prior_rigid_interval hreg A w I J l.le e j X
      (L _ _ (X ▸ W)))).elim
  exact (J _ _ (Y ▸ W)).elim

theorem failure_incident (gap : S < C) (w : q ⋖ leastFailParam hreg gap) :
    (∃ b r, Motion (o) b r (leastFailParam hreg gap)) ∨
    ∃ b r, Motion (o) b (leastFailParam hreg gap) r ∧
      leastTrap (leastFailParam_lt_stageOne hreg gap).le < r := by
  by_contra! N
  exact leastFailParam_not_fixedParam hreg gap
    (successor_rigid hreg w (leastFailParam_lt_stageOne hreg gap)
      (fixedParam_of_lt_leastFailParam hreg gap w.lt) N.1 N.2)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.successor_edges
#print axioms LogicUnity.CrossRepo.JointPinsClosure.successor_rigid
#print axioms LogicUnity.CrossRepo.JointPinsClosure.failure_incident
