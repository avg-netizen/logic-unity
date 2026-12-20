import LogicUnity.CrossRepo.JointPinsFullLimitMap

/-!
Equal presentations in the finite comparison

Equality at a common extension agrees with sharing all predecessors.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type v} [LinearOrder X] {Y : Type*} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}


def Twin (x y : State X) : Prop := ¬ Less z x y ∧ ¬ Less z y x

theorem twin_common (l : x.1 ⊆ F) (r : y.1 ⊆ F) :
    Twin z x y ↔ grow z F x = grow z F y := by
  have e : (grow z F x).1 = (grow z F y).1 := by
    rw [support,support,Finset.union_eq_left.mpr l,Finset.union_eq_left.mpr r]
  rw [Twin,common z l r,common z r l,not_lt,not_lt]
  exact ⟨fun h => Prod.ext e (le_antisymm h.2 h.1),
    fun h => by rw [h];exact ⟨le_rfl,le_rfl⟩⟩

theorem twin_left (v : Twin z x y) (t : State X) : Less z x t ↔ Less z y t := by
  have q := (twin_common z (F:=x.1 ∪ y.1) Finset.subset_union_left Finset.subset_union_right).mp v
  rw [←left z (x.1 ∪ y.1) x, q,left]

theorem twin_right (v : Twin z x y) (t : State X) : Less z t x ↔ Less z t y := by
  have q := (twin_common z (F:=x.1 ∪ y.1) Finset.subset_union_left Finset.subset_union_right).mp v
  rw [←right z (x.1 ∪ y.1) t x, q,right]

theorem twin_self (x : State X) : Twin z x x := ⟨refl_false _ _,refl_false _ _⟩

theorem twin_grow (F : Finset X) (x : State X) : Twin z (grow z F x) x := by
  rw [Twin,left,right]
  exact twin_self z x

theorem twin_map (e : X ↪o Y) (x y : State X) :
    Twin z (map e x) (map e y) ↔ Twin z x y := by rw [Twin,less_map,less_map,Twin]

variable {z} in
theorem Twin.symm (e : Twin z x y) : Twin z y x := ⟨e.2,e.1⟩

variable {z} in
theorem Twin.trans (e : Twin z x y) (v : Twin z y t) : Twin z x t := by
  rw [Twin,twin_left z e,twin_right z e]
  exact v

theorem middle (x y t : State X) (l : Less z x t) : Less z x y ∨ Less z y t := by
  by_cases h : Less z x y
  · exact .inl h
  by_cases k : Less z y x
  · exact .inr (trans z k l)
  exact .inr ((twin_left z ⟨h,k⟩ t).mp l)

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.twin_common
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.twin_left
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.twin_right
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Twin.trans
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.twin_grow
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.twin_map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.middle
