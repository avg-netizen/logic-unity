import LogicUnity.CrossRepo.JointPinsClosureReachSpan
import LogicUnity.CrossRepo.JointPinsClosureFiniteLayer
import LogicUnity.CrossRepo.JointPinsClosureLowerTests

/-!
# Order-preserving translation of a finite successor block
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

/-- Translation of every finite successor block based at j to the
corresponding block at r. It is used only on supports missing [r,j). -/
structure FiniteShift (j r : Ω) (f : Ω → Ω) : Prop where
  fix : ∀ x, x < j → f x = x
  shift : ∀ {n x}, IterSucc n j x → IterSucc n r (f x)

theorem finite_shift [NoMaxOrder Ω] (j r : Ω) : ∃ f, FiniteShift j r f := by
  classical
  have H (x : Ω) : ∃ y, (x < j → y = x) ∧ ∀ n, IterSucc n j x → IterSucc n r y := by
    by_cases G : FiniteLayer j x
    · obtain ⟨m,M⟩ := G
      obtain ⟨y,Y⟩ := steps_exist r m
      refine ⟨y,fun h => (h.not_ge (iterSucc_le M)).elim,?_⟩
      intro n N
      have A := le_antisymm ((span_of_steps N).max_steps M) ((span_of_steps M).max_steps N)
      exact A.symm ▸ Y
    exact ⟨x,fun _ => rfl,fun _ N => (G ⟨_,N⟩).elim⟩
  choose f L T using H
  exact ⟨f,L,fun M => T _ _ M⟩

variable (D : FiniteShift j r f)
include D
omit [WellFoundedLT Ω]
theorem FiniteShift.base : f j = r :=
  (iterSucc_zero.mp (D.shift (iterSucc_zero.mpr rfl))).symm

theorem FiniteShift.succ (H : j ⋖ k) (G : r ⋖ l) : f k = l :=
  iterSucc_unique_right (D.shift (iterSucc_one.mpr H)) (iterSucc_one.mpr G)

theorem FiniteShift.le (H : FiniteLayer j k) : r ≤ f k :=
  let ⟨_,T⟩ := H
  iterSucc_le (D.shift T)

theorem FiniteShift.order (L : FiniteLayer j k) (B : ∀ x ∈ F, x ≤ k)
    (G : ∀ x ∈ F, x < j → x < r) : OrderOn F f := by
  intro x X y Y h
  rcases lt_or_ge y j with q|q
  · rwa [D.fix _ (h.trans q),D.fix _ q]
  have M := L.lower q (B _ Y)
  rcases lt_or_ge x j with p|p
  · exact (D.fix _ p).trans_lt ((G _ X p).trans_le (D.le M))
  obtain ⟨m,A⟩ := L.lower p (B _ X)
  obtain ⟨n,C'⟩ := M
  have t := lt_of_not_ge fun z => h.not_ge (iterSucc_mono z C' A)
  exact iterSucc_strictMono t (D.shift A) (D.shift C')

theorem FiniteShift.below (H : FiniteLayer j k)
    (A : r < j) (B : ¬Step j) (x : Ω) (q : x ≤ k) : f x < j := by
  rcases lt_or_ge x j with v|v
  · exact (D.fix _ v).trans_lt v
  obtain ⟨_,Q⟩ := H.lower v q
  have L : FiniteLayer r (f x) := ⟨_,D.shift Q⟩
  by_contra! g
  obtain ⟨s',S'⟩ := L.lower A.le g
  cases s' with
  | zero => exact A.ne (iterSucc_zero.mp S')
  | succ _ =>
    obtain ⟨_,_,c⟩ := S'
    exact B ⟨_,c⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.finite_shift
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteShift.base
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteShift.succ
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteShift.le
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteShift.order
#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteShift.below
