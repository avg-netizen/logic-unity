import LogicUnity.CrossRepo.JointPinsCardinalGapCoverage

/-!
# Several points meeting the same tests in a prescribed gap

Below the gap number one may choose a common point above any
previous bound by adding one closure set. This supplies an
increasing sequence of selectors inside the gap.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
namespace Blocks
variable {F H : Set (IterUlt M)} {p q : ℕ → ℕ}

namespace Wide
open Direct Full.Thin
open JointPinsRoom.Blocks (floor col)
variable {n i j : ℕ} {ι : Type u} {c : Cardinal.{u}} {A : Set (Set Ω)}

variable (b : #A < gapSize M n) (h : ∀ T ∈ A, T ∈ M.U)
include b h

theorem cofinal (x : I) (d : x < s (n+1)) :
    ∃ y : I, x < y ∧ y < s (n+1) ∧ ∀ T ∈ A, MemLift M T y := by
  haveI := infinite_base M
  obtain ⟨g,q,_⟩ := unaryAt_cofinal_below_nextSeed M n d
  let C := {y : Ω | ∀ a < y, g a < y}
  have e : C ∈ M.U := M.diag (fun a => Set.Ioi (g a)) (fun _ => M.tail _)
  have u : #(insert C A : Set (Set Ω)) < gapSize M n := by
    have l := (selector_bounds M).1.trans_le (gap_bounds M n).1
    let v := max (#Ω) (#A)
    have t : ℵ₀ ≤ v := (aleph0_le_mk Ω).trans (le_max_left _ _)
    exact (show #(insert C A : Set (Set Ω)) ≤ #A + 1 from mk_insert_le).trans_lt ((add_le_of_le t (le_max_right _ _)
      (one_le_aleph0.trans t)).trans_lt (max_lt l b))
  obtain ⟨y,a,k,r⟩ := hits_small M u (by
    rintro _ (rfl|w)
    · exact e
    exact h _ w)
  refine ⟨y,q.trans ?_,k,fun T m => r _ (.inr m)⟩
  apply (lt_iff_ae _ _).mpr
  refine (((unary_value M n g).inter (val_seed n)).inter
    (((lt_iff_ae _ _).mp a).inter (lift_ae.mp (r C (.inl rfl))))).mono ?_
  rintro t ⟨⟨e,d⟩,a,v⟩
  exact lt_of_eq_of_lt e (v _ (lt_of_eq_of_lt (Eq.symm d) a))

theorem chain :
    ∃ y : ℕ → I, y 0 = s n ∧ StrictMono y ∧ (∀ j, y j < s (n+1)) ∧
      ∀ j, ∀ T ∈ A, MemLift M T (y j) := by
  let D := {x : I // x < s (n+1) ∧ ∀ T ∈ A, MemLift M T x}
  have step (x : D) : ∃ y : D, x.val < y.val := by
    obtain ⟨y,l,k,r⟩ := cofinal b h x.val x.property.1
    exact ⟨⟨y,k,r⟩,l⟩
  choose f e using step
  let z : D := ⟨s n,seed_strictMono M (Nat.lt_succ_self _),
    fun T t => (memLift_seed M T n).mpr (h T t)⟩
  let y (j : ℕ) := f^[j] z
  refine ⟨fun j => (y j).val,rfl,strictMono_nat_of_lt_succ ?_,
    fun j => (y j).property.1,fun j => (y j).property.2⟩
  intro j
  dsimp only [y]
  rw [Function.iterate_succ_apply']
  exact e _

end Wide
end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.cofinal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.Wide.chain
