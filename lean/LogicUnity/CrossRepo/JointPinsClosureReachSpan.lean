import LogicUnity.CrossRepo.JointPinsClosureAfterSteps

/-!
# Finite lengths of reachable intervals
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

omit [WellFoundedLT Ω] in
theorem span_of_steps (H : IterSucc n a b) : Span n a b := by
  induction n generalizing b with
  | zero => exact (iterSucc_zero.mp H).le
  | succ n ih =>
    obtain ⟨_,V,W⟩ := H
    exact ⟨_,ih V,W.lt⟩

omit [WellFoundedLT Ω] in
theorem Span.steps_le (H : Span n a c) (G : IterSucc n a b) : b ≤ c := by
  induction n generalizing b c with
  | zero => exact (iterSucc_zero.mp G).symm.le.trans H.le
  | succ n ih =>
    obtain ⟨_,s,t⟩ := H
    obtain ⟨_,i,j⟩ := G
    exact le_of_not_gt (j.2 ((ih s i).trans_lt t))

omit [WellFoundedLT Ω] in
theorem Span.max_steps (H : Span n a c) (G : IterSucc m a c) : n ≤ m :=
  le_of_not_gt fun v =>
    let ⟨_,A,B⟩ := H.lower (Nat.succ_le_of_lt v)
    B.not_ge (A.steps_le G)

theorem steps_exist [NoMaxOrder Ω] (a : Ω) (n : ℕ) : ∃ b, IterSucc n a b := by
  induction n with
  | zero => exact ⟨_,iterSucc_zero.mpr rfl⟩
  | succ n ih =>
    obtain ⟨b,B⟩ := ih
    obtain ⟨_,H⟩ := exists_covBy_of_noMaxOrder b
    exact ⟨_,_,B,H⟩

/-- The interval reached from a contains n strict steps. -/
def ReachSpan (n : ℕ) (a : Ω) :=
  ∃ b, Reach a b ∧ Span n a b

theorem ReachSpan.base (a : Ω) : ReachSpan 0 a :=
  ⟨a,JointPinsCoreHardWalls.reach_refl _,le_rfl⟩

theorem ReachSpan.lower (H : ReachSpan n a) (h : m ≤ n) : ReachSpan m a :=
  let ⟨_,R,T⟩ := H
  ⟨_,R,T.lower h⟩

theorem ReachSpan.at_steps (H : ReachSpan n a) (T : IterSucc n a b) : Reach a b :=
  let ⟨_,R,G⟩ := H
  R.lower (iterSucc_le T) (G.steps_le T)

theorem ReachSpan.greatest (H : ReachSpan n a) (N : ¬ReachSpan (n+1) a) :
    ∃ b, IterSucc n a b ∧ IsGreatest {z | Reach a z} b := by
  obtain ⟨b,R,G⟩ := H
  refine ⟨b,G.length (fun L => N ⟨_,R,L⟩),R,?_⟩
  intro z Z
  exact le_of_not_gt fun t => N ⟨_,Z,b,G,t⟩

theorem finite_reach_of_gap (N : ¬∀ n, ReachSpan n a) :
    ∃ n b, IterSucc n a b ∧ IsGreatest {z | Reach a z} b := by
  push Not at N
  obtain ⟨n,H,T⟩ := (@wellFounded_lt ℕ _ _).has_min {n | ¬ReachSpan n a} N
  cases n with
  | zero => exact (H (ReachSpan.base _)).elim
  | succ n =>
    have G : ReachSpan n a := by
      by_contra B
      exact T n B (Nat.lt_succ_self _)
    exact ⟨_,G.greatest H⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.span_of_steps
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Span.steps_le
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Span.max_steps
#print axioms LogicUnity.CrossRepo.JointPinsClosure.steps_exist
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ReachSpan.base
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ReachSpan.lower
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ReachSpan.at_steps
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ReachSpan.greatest
#print axioms LogicUnity.CrossRepo.JointPinsClosure.finite_reach_of_gap
