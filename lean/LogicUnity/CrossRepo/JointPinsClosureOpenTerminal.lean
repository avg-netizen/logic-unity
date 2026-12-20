import LogicUnity.CrossRepo.JointPinsClosureSuccessorLift

/-!
# Which rows obstruct lifting a successor

At a sliding successor, lifting all terminal tests is
equivalent to extending every nonidentity row at the
predecessor to some larger right endpoint with the
entire left row unchanged.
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


open JointPinsSuccInsertInduction (CanSlideUp)
variable {i : ℕ} {r : Ω}

def OpenTerminal (q : Ω) :=
  ∀ n (x y : ℕ → Ω), E n x y → y n = q → (∃ i ≤ n, x i < y i) →
    ∃ r, q < r ∧ E n x (Function.update y n r)

theorem OpenTerminal.lift (D : OpenTerminal q) (u : q ⋖ p) : TerminalLift q p := by
  classical
  intro n x y e l
  let f := Function.update id q p
  have A (i) (j : i < n) := (e.shape.right _ _ j le_rfl).trans_le l
  have X (i) (j : i < n) : f (x i) = x i :=
    Function.update_of_ne ((e.shape.le _ j.le).trans_lt (A i j)).ne _ _
  have Y (i) (j : i < n) : f (y i) = y i := Function.update_of_ne (A i j).ne _ _
  rcases l.eq_or_lt with L|L
  case inr =>
    refine e.congr ?_ ?_
    · intro i j
      rcases j.eq_or_lt with rfl|k
      · exact (show f (x i) = x i from
          Function.update_of_ne ((e.shape.le _ le_rfl).trans_lt L).ne _ _).symm
      exact (X _ k).symm
    intro i j
    rcases j.eq_or_lt with rfl|k
    · exact (show f (y i) = y i from Function.update_of_ne L.ne _ _).symm
    exact (Y _ k).symm
  have B : f (y n) = p := L.symm ▸ (show f q = p from Function.update_self ..)
  have G (i) (j : i < n) := (A _ j).trans u.lt
  by_cases W : ∃ i ≤ n, x i < y i
  · obtain ⟨r,v,H⟩ := D _ _ _ e L W
    have m := (e.shape.le _ le_rfl).trans_eq L
    have J : x n ≤ f (x n) ∧ f (x n) ≤ p ∧ (0 < n ∨ f (x n) = x n) := by
      rcases m.eq_or_lt with d|d
      · have a : f (x n) = p := by rw [d]; exact Function.update_self ..
        refine ⟨d.le.trans (u.le.trans a.ge),a.le,.inl ?_⟩
        obtain ⟨i,j,k⟩ := W
        exact Nat.zero_lt_of_lt (j.lt_of_ne fun h => k.ne (h.symm ▸ d.trans L.symm))
      have a : f (x n) = x n := Function.update_of_ne d.ne _ _
      exact ⟨a.ge,a.le.trans (d.trans u.lt).le,.inr a⟩
    have V := H.weaken J.1 J.2.1 ((le_of_not_gt (u.2 v)).trans_eq
      (Function.update_self n r y).symm)
      (fun _ k => (Function.update_of_ne k.ne r y).trans_lt (G _ k)) J.2.2
    rw [Function.update_idem] at V
    refine V.congr ?_ ?_
    · intro i j
      rcases j.eq_or_lt with rfl|k
      · exact Function.update_self ..
      exact (Function.update_of_ne k.ne _ _).trans (X _ k).symm
    intro i j
    rcases j.eq_or_lt with rfl|k
    · exact (Function.update_self ..).trans B.symm
    exact (Function.update_of_ne k.ne _ _).trans (Y _ k).symm
  have H : ∀ i j, i < j → j ≤ n → (f ∘ y) i < (f ∘ y) j := by
    intro i j h k
    refine (Y _ (h.trans_le k)).trans_lt ?_
    rcases k.eq_or_lt with rfl|k
    · exact (G _ h).trans_eq B.symm
    exact (e.shape.right _ _ h k.le).trans_eq (Y _ k).symm
  exact (E.refl H).congr (fun _ k => congrArg f
    ((e.shape.le _ k).eq_or_lt.resolve_right fun h => W ⟨_,k,h⟩).symm) (fun _ _ => rfl)

theorem TerminalLift.open_at (L : TerminalLift q p) (u : q ⋖ p)
    (A : CanSlideUp a p) : OpenTerminal q := by
  classical
  intro n x y e l D
  let f := Function.update id q p
  have Z : f q = p := Function.update_self ..
  have Y : f (y n) = p := (congrArg f l).trans Z
  have V := L n x y e l.le
  have G (i) (j : i < n) := (e.shape.right _ _ j le_rfl).trans_eq l
  have X (i) (j : i < n) : f (x i) = x i :=
    Function.update_of_ne ((e.shape.le _ j.le).trans_lt (G i j)).ne _ _
  have K (i) (j : i < n) : f (y i) = y i := Function.update_of_ne (G i j).ne _ _
  refine ⟨p,u.lt,?_⟩
  have B (i) (j : i ≤ n) : (f ∘ y) i = Function.update y n p i := by
    rcases j.eq_or_lt with rfl|k
    · exact Y.trans (Function.update_self i p y).symm
    exact (K _ k).trans (Function.update_of_ne k.ne _ _).symm
  rcases ((e.shape.le _ le_rfl).trans_eq l).eq_or_lt with z|z
  · obtain ⟨i,j,h⟩ := D
    have k := j.lt_of_ne fun d => h.ne (d.symm ▸ z.trans l.symm)
    have W := slide_lower A u V ((congrArg f z).trans Z) Y
      (fun _ h => (K _ h).trans_lt (G _ h))
      ⟨i,k,(X _ k).trans_lt (h.trans_eq (K _ k).symm)⟩
    refine W.congr ?_ B
    intro i j
    rcases j.eq_or_lt with rfl|k
    · exact (Function.update_self ..).trans z.symm
    exact (Function.update_of_ne k.ne _ _).trans (X _ k)
  refine V.congr ?_ B
  intro i j
  rcases j.eq_or_lt with rfl|k
  · exact Function.update_of_ne z.ne _ _
  exact X _ k

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenTerminal.lift
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TerminalLift.open_at
