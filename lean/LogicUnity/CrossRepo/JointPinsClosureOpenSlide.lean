import LogicUnity.CrossRepo.JointPinsClosureBasePrior

/-!
# Open predecessors and finite moving inputs

Finite moving inputs have no earlier movement, every earlier
coordinate is below the base, and the moving pin is the final
proper one. No recurrence at the base is assumed.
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


open JointPinsSuccInsertInduction (CanSlideUp leastTrap)
variable {i : ℕ}

structure OpenSlide (z q p a : Ω) : Prop where
  step : q ⋖ p
  bound : p ≤ a
  slide : CanSlideUp a p
  rigid : InputRigid z q
  lift : TerminalLift q p

theorem OpenSlide.floor (D : OpenSlide (o) q p a) : FiniteFloor (o) q :=
  D.lift.finite_floor hreg D.step D.slide D.rigid D.bound

theorem OpenSlide.terminal (D : OpenSlide (o) q p a)
    (U : FiniteLayer q b) : TerminalLift q b :=
  D.lift.finite hreg D.step D.slide D.rigid D.bound U

theorem OpenSlide.moving (D : OpenSlide (o) q p a) (e : E n x y) (j : i < n)
    (V : FiniteLayer q (y i)) (k : x i < y i) : MovingTail hreg q n x y i := by
  have R := D.floor hreg
  have U := R.pass hreg e j V
  obtain ⟨w,M,_,G⟩ := R.moving hreg U e j k
  have H := R.lower hreg U e j k
  have T : i+1 = n := le_antisymm j (le_of_not_gt fun l =>
    w.2 (e.shape.right _ _ (Nat.lt_succ_self i) l.le) (e.shape.right _ _ l le_rfl))
  have L (s) (t : s < i) : y s < q := lt_of_not_ge fun z =>
    (G _ t).not_ge (R.pass hreg e (t.trans j)
      (V.lower z (e.shape.right _ _ t j.le).le)).le
  have W := (D.terminal hreg V).fixed_prior D.step D.slide H j
    (Function.update_self ..) (U.le.trans_lt k) w L
  refine ⟨j,T,w,U,V,k,fun s t => ⟨?_,G _ t⟩,M⟩
  simpa [t.ne] using W _ t

theorem OpenSlide.fixed_immediate (D : OpenSlide (o) q p a) (e : E n x y)
    (j : i < n) (V : FiniteLayer q (y i)) (k : x i = y i)
    (w : y i ⋖ y n) (C' : Compresses (Response n x y E E) (y n) q (y i)) :
    ∀ t ≤ n, x t = y t := by
  have X := V.le.trans_eq k.symm
  have G (t) (h : t < i) : x t = y t := by
    rcases X.eq_or_lt with r|l
    · exact slide_before D.slide D.step e h j r.symm (k.symm.trans r.symm)
    have U : FiniteLayer q (x i) := k.symm ▸ V
    obtain ⟨_,H⟩ := U.replace l e j w C'
    have M := D.moving hreg H j V ((Function.update_self i q x).trans_lt (l.trans_eq k))
    simpa [h.ne] using (M.low _ h).1
  intro t h
  rcases h.eq_or_lt with rfl|h
  · exact (e.shape.le _ le_rfl).eq_or_lt.resolve_right fun l =>
      w.2 (k.symm.trans_lt (e.shape.left _ _ j le_rfl)) l
  by_cases s : t = i
  · exact s.symm ▸ k
  exact G _ (last_index e.shape j w h.le (e.shape.right _ _ h le_rfl) s)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenSlide.moving
#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenSlide.fixed_immediate
