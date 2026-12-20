import LogicUnity.CrossRepo.JointPinsCardinalRelabelConvex
import Mathlib.Data.Nat.Sqrt

/-!
# One increasing map with isolated single omissions at every scale
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "δ" => Order.cof (Set.Iio (seed (M:=M) 1))

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open Full.Limit.Stages Full.Limit.Stages.Hierarchy


namespace Relabel
open Reindex (route route_append strict word match_word)
variable {L : Leveled} {l r : List ℕ} {n i j k p q : ℕ} {f g : ℕ → ℕ}

def Isolates (f : ℕ → ℕ) :=
  ∀ j n, ∃ a b : ℕ, ∀ i < n, f (i+a) = skipAt j i + b

theorem Isolates.late (p : Isolates f) (n : ℕ) : ¬Reindex.Tail f n := by
  intro t
  obtain ⟨a,b,h⟩ := p (n+1) (n+2)
  have d := h n (by omega)
  have e := h (n+1) (by omega)
  have l := t (n+a) (Nat.le_add_right _ _)
  rw [show n + a + 1 = n + 1 + a by omega] at l
  rw [skipAt,if_pos (Nat.lt_succ_self _)] at d
  rw [skipAt,if_neg (lt_irrefl _)] at e
  omega

def staircase (i : ℕ) := i + Nat.sqrt i

theorem staircase_mono : StrictMono staircase :=
  fun _ _ b => Nat.add_lt_add_of_lt_of_le b (Nat.sqrt_le_sqrt b.le)

theorem staircase_isolates : Isolates staircase := by
  intro j n
  let p := j + n
  let a := (p+1)*(p+1) - j
  have t : (p+1)*(p+1) = p*p + (2*p+1) := by simp [Nat.add_mul,Nat.mul_add,two_mul];omega
  have u : (p+1+1)*(p+1+1) = (p+1)*(p+1) + (2*(p+1)+1) := by
    simp [Nat.add_mul,Nat.mul_add,two_mul];omega
  have v : j ≤ p := Nat.le_add_right _ _
  have w : n ≤ p := Nat.le_add_left _ _
  have r : a + j = (p+1)*(p+1) := Nat.sub_add_cancel (by omega)
  refine ⟨a,a+p,fun i h => ?_⟩
  unfold staircase skipAt
  split
  · have s : p = Nat.sqrt (i+a) := Nat.eq_sqrt.mpr ⟨by omega,by omega⟩
    omega
  have s : p+1 = Nat.sqrt (i+a) := Nat.eq_sqrt.mpr ⟨by omega,by omega⟩
  omega

theorem Isolates.ne (p : Isolates f) : f ≠ id := by
  rintro rfl
  exact p.late 0 fun _ _ => rfl

theorem Isolates.next (p : Isolates f) : Isolates (f ∘ Nat.succ) := by
  intro j n
  obtain ⟨a,b,h⟩ := p (j+1) (n+1)
  refine ⟨a,b+1,fun i t => ?_⟩
  rw [Function.comp_apply,show (i+a).succ = i+1+a by omega,h _ (Nat.succ_lt_succ t)]
  simp only [skipAt,Nat.succ_lt_succ_iff]
  split <;> omega

end Relabel

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.Isolates.late
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.staircase_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.staircase_isolates
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.Isolates.ne
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Relabel.Isolates.next
