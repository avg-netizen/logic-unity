import LogicUnity.CrossRepo.DotEClosureTerminalAbsorption

namespace LogicUnity.CrossRepo.DotEClosureTerminalSweep
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneBarriers
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsSlidingDichotomy
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open LogicUnity.CrossRepo.JointPinsClosure
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit (QuietObstruction)
open LogicUnity.CrossRepo.JointPinsClosureTerminalPin
open LogicUnity.CrossRepo.DotEClosureTerminalGuard
open LogicUnity.CrossRepo.JointPinsClosureNoJumpBranch
open LogicUnity.CrossRepo.GeminiEClosureHorizon

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv : Ω}

/-- Reach-closed interval with only immediate marked movements under its own roof.
No single-pin, finite multiplicity, activity of its root, or successor assumption. -/
structure ClosedImmediate (d t δ p c : Ω) : Prop where
  low : d<p
  bound : c≤t
  top : IsGreatest {z | Reach p z} c
  immediate : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ→Ω⦄, E n x y → y n≤c →
    Marked (Response n x y E E) (y n) d d → i<n → p≤x i → x i<y i → y i⋖y n

/-- Arbitrarily many intervals may cover the same root. -/
def ImmediateCovered (d t δ z : Ω) : Prop :=
  ∃ p c, p≤z ∧ z≤c ∧ ClosedImmediate d t δ p c

variable (hreg : OmegaRegular Ω)
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
  (U : QuietObstruction q d t δ)
include hreg B U

/-- A **single** finite witness excludes an image of d from every
reach-closed immediate interval, simultaneously. It is the old
nonimmediate pin, not a choice of a test per interval. The image
roof is forced into the component by preserving Reach d b_pin. -/
theorem covered_base_exclusion :
    ∃ A : Finset Ω, (∀ z∈A,z<r) ∧
      ∀ ⦃F s b f⦄, A⊆F→PosCopy s b F f→¬ImmediateCovered d t δ (f d) := by
  classical
  obtain ⟨b_pin,br,a₁,p₁,w₁,k₁,da₁,_,_,a₁w₁,w₁k₁,k₁b,H_pin,_⟩:=B.pin
  have w₁b : w₁<b_pin := w₁k₁.trans k₁b
  have a₁b : a₁<b_pin := a₁w₁.trans w₁b
  have db : d<b_pin := da₁.trans a₁b
  have bt : b_pin≤t := br.le.trans (B.top.longer.le.trans B.top.bound)
  have Rdb : Reach d b_pin := (U.limit.reach hreg U.lt.le).2.lower db.le bt
  let A : Finset Ω := {d,a₁,w₁,k₁,b_pin}
  refine ⟨A,?_,?_⟩
  · intro z hz
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    exacts [db.trans br,a₁b.trans br,w₁b.trans br,k₁b.trans br,br]
  intro F s b f I P H
  obtain ⟨p',c',pf,fc,C⟩:=H
  have dF : d∈F := I (by simp [A])
  have aF : a₁∈F := I (by simp [A])
  have wF : w₁∈F := I (by simp [A])
  have kF : k₁∈F := I (by simp [A])
  have bF : b_pin∈F := I (by simp [A])
  have Rf : Reach (f d) (f b_pin) :=
    P.keep 0 _ _ Rdb (fun _ _=>⟨dF,bF⟩)
  have fb : f b_pin≤c' := C.top.2 (reach_trans ((show Reach p' c' from C.top.1).lower pf fc) Rf)
  have df : d<f d := C.low.trans_le pf
  have fa := P.mono _ dF _ aF da₁
  have fw := P.mono _ aF _ wF a₁w₁
  have Q := H_pin.map P aF wF bF
  have Mot : Motion d (f b_pin) (f a₁) (f w₁) := Q.motion (df.trans fa) fw
  have V : f b_pin<δ := (fb.trans C.bound).trans_lt U.base.bound
  have M := QuietObstruction.anchored hreg U le_rfl Mot V
    (Mot.hi.le.trans (fb.trans C.bound))
  have K := C.immediate Mot.2 fb M (i:=1) (by decide) (pf.trans fa.le) fw
  exact K.2 (P.mono _ wF _ kF w₁k₁) (P.mono _ kF _ bF k₁b)

variable (L : LayerEnd c j)
  (T : TerminalCofinalPin d j l t δ v wv lv)
  (Xmax : MaxCofinalCover (botElem hreg) d r t δ)
include L T Xmax

/-- The first absorbed component supplies the new arbitrary-family
certificate, including the marked condition without an activity premise. -/
theorem first_component_closed_immediate : ClosedImmediate d t δ v lv := by
  refine ⟨T.guard_tail.low,T.le_l.trans B.top.bound,T.greatest,?_⟩
  intro n i x y e V M s vx move
  have yw : y i≤wv := T.step.le_of_lt ((e.shape.right _ _ s le_rfl).trans_le V)
  have V' : y n<δ := (V.trans (T.le_l.trans B.top.bound)).trans_lt U.base.bound
  rcases yw.eq_or_lt with eq|lt
  · have h : y n=lv := V.antisymm (le_of_not_gt (T.step.2 (eq ▸ e.shape.right _ _ s le_rfl)))
    rw [eq,h]
    exact T.step
  exact (move.ne (terminal_no_interior_move hreg B U Xmax L T e V' s M vx lt)).elim

#print axioms covered_base_exclusion
#print axioms first_component_closed_immediate
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
