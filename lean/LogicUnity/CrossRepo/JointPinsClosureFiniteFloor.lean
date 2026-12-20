import LogicUnity.CrossRepo.JointPinsClosureExactImage

/-!
# A lower bound for all motions from the finite interval

It suffices to check the first two inputs. All higher finite points
are reached from p by a terminal substitution.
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


open JointPinsSuccInsertInduction (CanSlideUp leastTrap leastTrap_gt_and_limit)
variable {i : ℕ}

def FiniteFloor (z q : Ω) :=
  ∀ b c d, FiniteLayer q b → Motion z c d b → q ≤ d

include hreg in
theorem TerminalLift.pull_motion (L : TerminalLift q p) (u : q ≤ p)
    (M : Motion (o) c d p) (l : d < q) : AnyMotion (o) d q := by
  classical
  by_contra I
  obtain ⟨A,W,K⟩ := nonmoving_test hreg M.lo l I
  let f := Function.update id q p
  have Z : f q = p := Function.update_self ..
  have g := M.lo.trans l
  have P : PosCopy c (o) A f := by
    refine ⟨OrderOn.top (f:=id) (fun _ _ _ _ h => h) W u,
      fun z _ h => (no_bottom hreg z h).elim,?_,?_⟩
    · intro z m
      rcases (W _ m).eq_or_lt with rfl|v
      · exact Z.trans_lt M.hi
      exact (show f z = z from Function.update_of_ne v.ne _ _).trans_lt
        (v.trans (u.trans_lt M.hi))
    exact fun _ _ _ e R => L _ _ _ e (W _ (R _ le_rfl).2)
  exact K A (fun _ m => m) _ _ _ P (Function.update_of_ne g.ne _ _) ⟨c,Z.symm ▸ M⟩

include hreg in
theorem terminal_finite (A : CanSlideUp a p) (u : q ⋖ p) (I : InputRigid (o) q)
    (l : p ≤ a) (V : FiniteLayer q b) (g : p ≤ b) : TerminalLift p b := by
  obtain ⟨h,_,D⟩ := leastTrap_gt_and_limit l A
  exact fun _ _ _ e k => slide_up_top hreg A u I l g
    (V.below (u.lt.trans h) D).le e k

include hreg in
theorem finite_floor (A : CanSlideUp a p) (u : q ⋖ p) (I : InputRigid (o) q)
    (l : p ≤ a) (N : ∀ c d, Motion (o) c d p → q ≤ d) : FiniteFloor (o) q := by
  intro b c d V M
  rcases V.le.eq_or_lt with rfl|k
  · exact (I _ _ M).elim
  by_contra! h
  have g := le_of_not_gt (u.2 k)
  obtain ⟨r,J⟩ := (terminal_finite hreg A u I l V g).pull_motion hreg g M (h.trans u.lt)
  exact h.not_ge (N _ _ J)

include hreg in
theorem TerminalLift.finite_floor (L : TerminalLift q p) (u : q ⋖ p)
    (A : CanSlideUp a p) (I : InputRigid (o) q) (l : p ≤ a) : FiniteFloor (o) q :=
  JointPinsClosure.finite_floor hreg A u I l (fun _ _ M => (L.input hreg u I M).ge)

include hreg in
theorem FiniteFloor.pass (D : FiniteFloor (o) q) (e : E n x y)
    (j : i < n) (U : FiniteLayer q (y i)) : FiniteLayer q (x i) := by
  have h := e.shape.le _ j.le
  refine U.lower ?_ h
  rcases h.eq_or_lt with k|k
  · exact U.le.trans_eq k.symm
  exact D _ _ _ U (descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
    (e.shape.right _ _ j le_rfl) k)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.finite_floor
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteFloor.pass
