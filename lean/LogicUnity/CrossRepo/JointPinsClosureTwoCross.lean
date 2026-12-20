import LogicUnity.CrossRepo.JointPinsClosureTwoAbove

/-!
# Terminal crossings after the first limiting start

A terminal pair starting in the first three points and crossing
the second successor cannot have a proper input in that layer.
Any such input would pin the source and hence the terminal pair.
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


variable {F : Finset Ω} {f : Ω → Ω}

theorem TwoSteps.low (L : TwoSteps q d p b t S) (e : E n x y)
    (r : d ≤ x n) (h : x n ≤ b) (k : b < y n) (u : y n ≤ t) :
    ∀ i < n, y i < d := by
  intro i j
  by_contra! z
  have J := (e.shape.right _ _ j le_rfl).le.trans u
  have R := (L.high hreg).lower z J
  have g : d ≤ x i := by
    rcases (e.shape.le _ j.le).eq_or_lt with w|w
    · exact z.trans_eq w.symm
    exact incoming_floor hreg (L.rigid hreg) R
      (descend hreg e (JointPinsCoreHardWalls.reach_refl _) j (e.shape.right _ _ j le_rfl) w)
  have m := (e.shape.left _ _ j le_rfl).le
  have X := L.hold hreg e (u.trans_lt L.base.bound) k j
    ((L.band hreg).lower g (m.trans h))
  exact (h.trans_lt k).ne (marked_finite e (anchor_mark e j rfl X.symm) le_rfl
    (((L.band hreg).lower r h).suffix g m))

theorem TwoSteps.zero (L : TwoSteps q d p b t S)
    (R : Reach a c) (l : d ≤ a) (u : a ≤ b) (k : b < c) : d = a := by
  have g := u.trans_lt k
  rcases u.eq_or_lt with rfl|u
  · exact (JointPinsQFreeResetReduction.not_reach_of_covBy_lt L.two g R).elim
  rcases (L.two.le_of_lt u).eq_or_lt with rfl|h
  · exact (JointPinsQFreeResetReduction.not_reach_of_covBy_lt L.one g R).elim
  exact le_antisymm l (L.one.le_of_lt h)

theorem TwoSteps.inner (L : TwoSteps q d p b t S)
    (e : E n x y) (m : On F n x y) (K : TwoCopy d b t a F f)
    (r : d ≤ x n) (h : x n ≤ b) (k : b < y n) (u : y n ≤ t) :
    At n x y (x n) (f (y n)) := by
  have D := (L.band hreg).le
  have fd : f d ≤ f b := (K.copy.mono _ K.root _ K.high (L.one.lt.trans L.two.lt)).le
  have R : Reach (f d) (f (y n)) :=
    K.copy.keep _ _ _ ((L.high hreg).lower (D.trans k.le) u)
      (fun _ _ => ⟨K.root,(m _ le_rfl).2⟩)
  have T := JointPinsCoreHardWalls.reach_trans
    ((L.high hreg).lower K.floor (fd.trans K.ceiling)) R
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · have U : Reach (x 0) (y 0) :=
      e.congr (by intro i j; interval_cases i; rfl) (by intro i j; interval_cases i; rfl)
    have z := L.zero hreg U r h k
    refine E.congr T ?_ ?_ <;> intro i j <;> interval_cases i <;> simp [z]
  have Y := L.low hreg e r h k u
  have W := K.copy.keep _ _ _ e m
  have v : d ≤ f (x n) := by
    rcases r.eq_or_lt with z|z
    exacts [K.floor.trans_eq (congrArg f z),K.floor.trans (K.copy.mono _ K.root _ (m _ le_rfl).1 z).le]
  have w (i) (j : i < n) : (f ∘ y) i < d :=
    (K.copy.fix _ (m _ j.le).2 (Y _ j)).trans_lt (Y _ j)
  have B := (h.trans K.raised).trans (K.copy.mono _ K.high _ (m _ le_rfl).2 k).le
  have Z := shorten_terminal W pos T v w r B le_rfl
  refine E.congr Z ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp
  · simp [j.ne,K.copy.fix _ (m _ j.le).1 ((e.shape.le _ j.le).trans_lt (Y _ j))]
  · simp
  simp [j.ne,K.copy.fix _ (m _ j.le).2 (Y _ j)]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TwoSteps.inner
