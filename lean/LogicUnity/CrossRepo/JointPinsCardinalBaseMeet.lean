import LogicUnity.CrossRepo.JointPinsCardinalGapMaximum
import LogicUnity.CrossRepo.FactLogicCore

/-!
# Simultaneous evaluation back in the original measured order

Each of fewer than κ many almost-everywhere tests holds on every
increasing sequence drawn from a common set of measure one. We can
choose this set inside the intersection of the two actual cores.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}


def Good (D : Set Ω) (t : ℕ → Ω) := StrictMono t ∧ ∀ i, t i ∈ D

theorem Good.mono (v : Good D t) (m : D ⊆ S) : Good S t :=
  ⟨v.1,fun i => m (v.2 i)⟩

theorem Good.reindex (v : Good D t) (d : StrictMono p) : Good D (t ∘ p) :=
  ⟨v.1.comp d,fun i => v.2 (p i)⟩

theorem many (M : NormalMeasure Ω) : ℵ₀ < #Ω := by
  haveI := (JointPinsCoreLocation.normalMeasure_omegaRegular M).uncountable
  exact aleph0_lt_mk_iff.mpr this

theorem common (b : #ι < #Ω) (T : ι → Set (ℕ → Ω)) (u : ∀ i, AE M (T i)) :
    ∃ D ∈ M.U, ∀ t, Good D t → ∀ i, t ∈ T i := by
  choose B h N v using fun i => large_box (u i)
  have l : #(Set.range B) < #Ω := mk_range_le.trans_lt b
  let D := {a | ∀ S ∈ Set.range B, a ∈ S}
  refine ⟨D,small_intersection (by rintro _ ⟨i,rfl⟩;exact h i) l,fun t d i => ?_⟩
  exact v i _ (fun j _ => d.2 j _ (Set.mem_range_self i)) (fun _ _ m _ => d.1 m)

theorem core_set (M : NormalMeasure Ω) : {a : Ω | Core a ∧ CoreI a} ∈ M.U :=
  M.U.inter_mem (core_of_measure M) (core_measure_one M)

theorem starts (v : D ∈ M.U) {a : Ω} (m : a ∈ D) : ∃ t, Good D t ∧ t 0 = a := by
  choose f h d using fun x => M.above v x
  let t (i : ℕ) := f^[i] a
  refine ⟨t,⟨strictMono_nat_of_lt_succ ?_,?_⟩,rfl⟩
  · intro i
    unfold t
    rw [Function.iterate_succ_apply']
    exact d _
  rintro (_|i)
  · exact m
  unfold t
  rw [Function.iterate_succ_apply']
  exact h _

end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.many
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.common
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.core_set
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.starts
