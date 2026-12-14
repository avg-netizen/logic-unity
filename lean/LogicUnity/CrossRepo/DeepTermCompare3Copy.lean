import LogicUnity.CrossRepo.DeepTermCompare3

/-! # The first copy head over every threshold forest

A marker whose body is the bare copy head `copy nil nil` (stem `B 1 = push`) acts on the
incoming forest operator `F` as `x ↦ MH F (ω^ω^x) x`: a marker iterated a number of
times that depends on the argument. At the unit that reads it, this is the marker step
of `FOp3` with body value `ω^x` (`bare1_val`), so its value is computable in the binary
part of the notation for every `InF3` forest before it, thresholds included.

This covers `B 1` only at the unit that reads it. Nodes or markers after it need the
hierarchy over `push F`, whose closed form is ternary (`Calibrates (diagonal f) (push g)`):
not done here. -/
namespace LogicUnity.CrossRepo.DeepTermCompare3

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.FiniteArityVeblenCode (Code power power_spec)

local notation "cv" => LogicUnity.CrossRepo.FiniteArityVeblenCode.eval

/-- `copy nil nil` acts as `x ↦ MH g (ω^ω^x) x`. -/
theorem bare1_act (g : Op) (s : O) :
    (Term.copy .nil .nil : Body).eval.act g s = MH g (ω ^ ω ^ s) s := by
  rw [Term.copy_act]
  change LogicUnity.CrossRepo.DeepStem.deepStem 0 Delta 0 g s = _
  rw [LogicUnity.CrossRepo.DeepStem.deepStem_zero]
  change it Delta (ω ^ (0 + ω ^ s)) g s = _
  rw [zero_add]
  rfl

/-- **The bare copy head at a unit, after any `InF3` forest.** -/
theorem bare1_val {i : Items} {l : Forest} (hi : InF3 i = true) (hl : InF3 l = true) :
    (((nfp3 l).2.mark (power (nf3 i))).apply (nf3 i)).Good ∧
      cv (((nfp3 l).2.mark (power (nf3 i))).apply (nf3 i)) =
        (Term.unit i (.mark l (.copy .nil .nil))).eval.val := by
  obtain ⟨gi, vi, -, -⟩ := nfp3_spec i hi
  obtain ⟨-, -, -, ol⟩ := nfp3_spec l hl
  obtain ⟨fg, fo⟩ := ol rfl
  obtain ⟨pg, pv⟩ := power_spec gi
  obtain ⟨mg, mo⟩ := FOp3.mark_spec fg pg
  obtain ⟨g, v⟩ := FOp3.apply_spec mg gi
  refine ⟨g, ?_⟩
  change _ = (Term.copy .nil .nil : Body).eval.act l.eval.op i.eval.val
  rw [bare1_act]
  change cv (((nfp3 l).2.mark (power (nfp3 i).1)).apply (nfp3 i).1) = _
  rw [v, mo, pv, fo, vi]

end LogicUnity.CrossRepo.DeepTermCompare3

#print axioms LogicUnity.CrossRepo.DeepTermCompare3.bare1_val
