import LogicUnity.CrossRepo.JointPinsWellorderOrbit

/-!
# Critical and Tables are equivalent

For every small linear order X, well-foundedness of the critical
comparison over X + ω implies well-foundedness of the table-entry
comparison over X. Append enough coordinates to make the current
bound internal to the finite padding, then append one more for each
right product.

Applying this to countable well-orders gives the equivalence of the
two all-orders assertions, without assuming either one.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

variable {X : Type} [LinearOrder X] (L : Leveled)

namespace Stages

theorem orbits_of_tail {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {B : EmbeddingAlgebra α} {r : Finset X → B.A}
    (v : Roots B r) (h : Rooted (X ⊕ₗ ℕ)) (j : ℕ) :
    OrbitWF B r j := by
  obtain ⟨_,_,_,_,s,w,_⟩ := id h
  exact orbit_transfer h.leveled v (w.padded (j+1)) (adaptive h.leveled w (Nat.lt_succ_self j))

theorem entries_of_tail (h : Rooted (X ⊕ₗ ℕ)) :
    WellFounded (Less (X:=X) (D:=system L) (gen L)) := by
  obtain ⟨_,_,_,B,s,w,c⟩ := id h
  have cof : ∀ x, ∃ i, x < gamma B (padded s 0 ∅) i := by
    simpa only [padded,endSupport,Finset.map_empty] using c
  exact entries_from_escape L (w.padded 0)
    (escape_from_orbits L (orbits_of_tail (w.padded 0) h) cof)

end Stages

theorem critical_tail
    (h : WellFounded (Less (X:=X ⊕ₗ ℕ) (D:=initial L) (root L))) :
    WellFounded (Less (X:=X) (D:=system L) (gen L)) :=
  Stages.entries_of_tail L (Stages.of_wellFounded _ h)

theorem tests_equal :
    CountableTest (D:=initial L) (root L) ↔ CountableTest (D:=system L) (gen L) := by
  refine ⟨fun h X _ _ _ => ?_,both L⟩
  haveI : WellFoundedLT (X ⊕ₗ ℕ) :=
    ⟨Sum.lex_wf (wellFounded_lt (α:=X)) (wellFounded_lt (α:=ℕ))⟩
  exact critical_tail L (from_countable _ h _)

theorem critical_tables : Critical ↔ Tables :=
  ⟨fun ⟨L,h⟩ => ⟨L,(tests_equal L).mp h⟩,lower⟩

theorem levels_steel : Enumerated (LevelsWF L) ↔ Enumerated (LiveWF L) :=
  (critical_chain L).symm.trans ((tests_equal L).trans (table_chain L))

theorem first_from_two
    (h : WellFounded (Less (X:=ℕ ⊕ₗ ℕ) (D:=initial L) (root L))) :
    AppMovingSameCapSubsumes.SameCapBlock L :=
  (first_slots L).mp (critical_tail L h)

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.critical_tail
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.tests_equal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.critical_tables
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.levels_steel
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.first_from_two
