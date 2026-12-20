import LogicUnity.CrossRepo.JointPinsCardinalPairGlue

/-!
# Every invariant suborder inherits the comparison laws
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

namespace Duo
variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
variable {V : Moves α} {W : Moves β}
variable {a b d x y z : α} {F G T : Set α} {f : α → β}

theorem Laws.pull (K : Laws W) (m : StrictMono f)
    (j : ∀ i, f (V.J i) = W.J (f i)) (k : ∀ i, f (V.K i) = W.K (f i)) : Laws V := by
  have st (x : α) : W.Still (f x) ↔ V.Still x := by
    unfold Moves.Still
    rw [←j,←k,m.injective.eq_iff]
  have b (x y : α) : W.Before (f x) (f y) ↔ V.Before x y := by
    unfold Moves.Before
    rw [←j,←k,m.lt_iff_lt]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x
    rw [←m.le_iff_le,j,k]
    exact K.low _
  · intro x y h
    apply m.injective
    apply K.touch
    rw [←j,←k,h]
  · intro x y z h
    exact (K.apart (y:=f y) ((b _ _).mpr h)).imp (b _ _).mp (b _ _).mp
  · intro x
    rw [←st,j]
    exact K.square _
  · intro x
    rw [←st,k,K.next_fix,st]
  intro x y
  rw [←b,k,k,K.next_before,b]

variable {U : Moves ℕ} {p : ℕ → ℕ} {e : ℕ → IterUlt M}

theorem Address.laws (h : Address M U p e) : Laws U :=
  (Duo.laws M).pull h.mono h.J h.K

variable (M) in
theorem address_iff (a : Orbit U p) : (∃ e, Address M U p e) ↔ Laws U :=
  ⟨fun ⟨_,h⟩ => h.laws,fun h => address M h a⟩

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Laws.pull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.Address.laws
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.address_iff
