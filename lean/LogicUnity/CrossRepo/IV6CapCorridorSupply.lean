import LogicUnity.CrossRepo.IV6AdmissibleCapSupply
import LogicUnity.CrossRepo.IV6FiniteTowerBrackets
import LogicUnity.CrossRepo.TripleOmegaSuccessorLowerBand

/-! Separate existence of an outgoing cap in a calibrated corridor
from the ordinal term comparisons that place the selected endpoints
outside that corridor. The corridor can vary with the successful
partial assignment. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

def CofinalCapCorridor (hR : presents (·≤1) true R) (d : O) (lo hi : O→O) : Prop :=
  let B := nextEpsLevel hR d 1
  ∀ q < B,∃ y,q < y ∧ d < y ∧ y < B ∧ (ω:O)^y=y ∧
    lo y ≤ insideCap hR d 1 y ∧ insideCap hR d 1 y < hi y

def LocalCapCorridorFits (hR : presents (·≤1) true R) (a d : O) (F : Finset O)
    (i : SelectedAbove a F) (prev : {j : SelectedAbove a F // j < i}→O) (lo hi : O→O) : Prop :=
  let x := i.val.val.val
  ∀ y, d < y → y < nextEpsLevel hR d 1 → (ω:O)^y=y →
    let H := localTrialAtoms a d F i prev y
    (∀ z∈F,x∈F → z ≤ insideCap hR a 1 x →
      (∀ t∈F,t ≤ insideCap hR a 1 x → t≤z) → (EpsTerm.code z).val H ≤ lo y) ∧
    (∀ z∈F,x∈F → insideCap hR a 1 x < z → z < nextEpsLevel hR x 0 →
      (∀ t∈F,insideCap hR a 1 x < t → z≤t) → hi y ≤ (EpsTerm.code z).val H)

theorem admissible_local_epsilon_supply_of_corridors (hR : presents (·≤1) true R)
    {a d : O} {F : Finset O}
    (corridors :
      let B := nextEpsLevel hR d 1
      let P (i : SelectedAbove a F) (prev : {j : SelectedAbove a F // j < i}→O) (y : O) :=
        d < y ∧ (ω:O)^y=y ∧ localTrialBrackets hR a d F i prev y
      ∀ i prev, OrderedHistoryValid B P i prev →
        ∃ lo hi, CofinalCapCorridor hR d lo hi ∧ LocalCapCorridorFits hR a d F i prev lo hi) :
    AdmissibleLocalEpsilonSupply hR a d F := by
  classical
  intro i prev valid
  obtain ⟨lo,hi,cof,fit⟩ := corridors i prev valid
  let B := nextEpsLevel hR d 1
  let q := Finset.univ.sup prev
  have bp : 0<B := epsilon_pos (level_epsilon 1 (nextEpsLevel_isLeast hR d 1).1.1)
  have qb : q<B := (Finset.sup_lt_iff bp).mpr (fun j _=>valid.2.1 j)
  obtain ⟨y,qy,dy,yb,ey,l,h⟩ := cof q qb
  refine ⟨y,yb,(fun j=>(Finset.le_sup (f:=prev) (Finset.mem_univ j)).trans_lt qy),dy,ey,?_⟩
  obtain ⟨L,U⟩ := fit y dy yb ey
  exact ⟨fun z zF xF zc last=>(L z zF xF zc last).trans l,
    fun z zF xF cz close first=>h.trans_le (U z zF xF cz close first)⟩

theorem finite_tower_corridor (hR : presents (·≤1) true R) (d : O) (i : ℕ) :
    CofinalCapCorridor hR d (fun y=>multipleSuccessorPower y 2 (i+2))
      (fun y=>multipleSuccessorPower y 2 (i+3)) :=
  cofinal_adjacent_finite_tower_brackets hR d i

theorem third_successor_corridor (hR : presents (·≤1) true R) (d : O) :
    CofinalCapCorridor hR d (fun y=>multipleSuccessorPower y 3 1)
      (fun y=>multipleSuccessorPower y 3 1+omegaMultiplePower y 2) :=
  cofinal_triple_successor_to_lower_brackets hR d

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.admissible_local_epsilon_supply_of_corridors
