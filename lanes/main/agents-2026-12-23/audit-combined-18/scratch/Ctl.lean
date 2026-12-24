import LogicUnity.CrossRepo.RoadMixedRecogNot
import LogicUnity.CrossRepo.RoadWeakBaseLgsStd
open LogicUnity.CrossRepo LogicUnity.CrossRepo.MixedRecog LogicUnity.CrossRepo.MixedRows
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
-- the witnesses: legal, both not canonical, the last row is the only difference and is a link; the list is not empty
example : (W 0).legal ∧ (W 1).legal := ⟨W_legal (by omega), W_legal (by omega)⟩
example : tp (canonical (W 1)) ≠ tp (W 1) ∧ tp (canonical (W 0)) ≠ tp (W 0) := by decide +kernel
example : (MixedRows.read (tp (W 0))).length = 38 ∨ (MixedRows.read (tp (W 0))).length > 20 := by decide +kernel
example : (tp (W 0)).getLast? ≠ (tp (W 1)).getLast? := by decide +kernel
-- the order is strict on recognized tapes: Less U U never holds
example (p : Mixed) (l : p.legal) (h : p.cmp p ≠ .lt) : ¬ Less (tp p) (tp p) := fun k => h ((less_tp l l).mp k)
-- a relation that also sees the rows themselves is not excluded: equality of tapes
example : ∀ U V, U = V → ¬ (Less V U ∧ ¬ Less V V) := fun _ _ e h => h.2 (e ▸ h.1)
#print axioms no_relation
#print axioms rcov_larger
#print axioms source_value
#print axioms WeakBase.Std.lg_bij
#print axioms WeakBase.Std.legal_nat
#check @WeakBase.Std.legal_nat
#check @PointerCover.Stack.Mixed.cmp
