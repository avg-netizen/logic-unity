import LogicUnity.CrossRepo.RoadMixedRowsDef
import LogicUnity.CrossRepo.RoadWeakBaseLgsStd
import LogicUnity.CrossRepo.RoadWeakBaseUrdRead

/-!
# The kept rows of a recognized Mixed tape do not fix its value

`read U` (`RoadMixedRowsDef`) lists the kept rows of a tape with depth and label. On canonical tapes the covering `RCov`, a relation on these lists, never holds from a larger tape to a smaller one.
On all recognized tapes no such relation exists:
* **`same_read`**: two recognized tapes with 68 rows, the stem included, have the same list, and one is smaller than the other. They differ in the last row only, a link: it names the event 0 in one tape and the event 1 in the other. Between
  the named event and the link stands a kid, which closes the sections; so the depth of the link does not show what it names.
* **`no_relation`**: so each reflexive relation on these lists holds somewhere from a larger recognized tape to a smaller one. `rcov_larger`: `RCov` does so.
* `value_rows`: legal sources with the same rows have the same value (from `unique_reading`); `source_value`: the value that the parser returns for the tape of p is that of p.
The order is that of the values, `Mixed.cmp`. No rank occurs.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open LogicUnity.CrossRepo.BOPath.Above.Product (stem epsStep epsilon_jump)
open LogicUnity.CrossRepo.MixedRows (read RCov Lab)

/-- The tape of a source, over the base of the library. -/
def tp (p : Mixed) : Pat := p.tape (extendBase (epsStep 5))
theorem tp_t (p : Mixed) : tp p = stem ++ p.rows (TapeText.T 0) := rfl
/-- **U is recognized**: the parser returns a source. -/
def Rec (U : Pat) : Prop := (decode (epsStep 5) U).isSome = true
/-- V is smaller than U, by the values of the sources that the parser returns. -/
def Less (V U : Pat) : Prop := (source (epsStep 5) V).cmp (source (epsStep 5) U) = .lt

theorem tp_eps (p : Mixed) : p.tape epsStep = tp p := (stored epsilon_jump.toSegment).tape p
theorem rec_tp {p : Mixed} (l : p.legal) : Rec (tp p) := by rw [← tp_eps]; exact accepted epsilon_jump.toSegment l

/-- **Legal sources with the same rows have the same value.** -/
theorem value_rows {p q : Mixed} (l : p.legal) (k : q.legal) (h : p.rows (TapeText.T 0) = q.rows (TapeText.T 0)) : p.toExpr 0 = q.toExpr 0 := by
  open WeakBase WeakBase.Std in
  have e := Urd.unique_reading (𝔐 := standard) (k := nn 0) (l := nn 0) (leg_std.mpr ⟨p, l, rfl⟩) (leg_std.mpr ⟨q, k, rfl⟩) (by rw [RR_std, RR_std, h])
  exact WeakBase.Std.ce_inj ((WeakBase.Std.cp_std p 0).symm.trans (e.trans (WeakBase.Std.cp_std q 0)))
/-- The value that the parser returns for the tape of p. -/
theorem source_value {p : Mixed} (l : p.legal) : (source (epsStep 5) (tp p)).toExpr 0 = p.toExpr 0 := by
  obtain ⟨q, h⟩ := Option.isSome_iff_exists.mp (rec_tp l)
  obtain ⟨a, b⟩ := decoded epsilon_jump.toSegment h
  rw [tp_eps, tp_t, tp_t] at b
  rw [source, h]; exact value_rows a l (List.append_cancel_left b)
theorem less_tp {p q : Mixed} (l : p.legal) (k : q.legal) : Less (tp p) (tp q) ↔ p.cmp q = .lt := by
  rw [Less, Mixed.cmp, source_value l, source_value k, Mixed.cmp]

/-- One piece with one kid, the seed, and the events: kid, link to the event 0, kid, link to the event j. -/
def W (j : ℕ) : Mixed := .move .seed .seed 1 (fun _ => .seed) [0, 1, 0, 1 + j]
theorem W_legal {j : ℕ} (h : j < 3) : (W j).legal := by
  refine (TapeText.legal_t 1 .seed .seed .seed _ _).2.2.mpr ⟨trivial, trivial, fun _ => trivial, fun i hi => ?_⟩
  have hi : i < 4 := hi
  interval_cases i <;> (simp; try omega)
theorem W_less : (W 0).cmp (W 1) = .lt := by decide +kernel
theorem W_read : read (tp (W 0)) = read (tp (W 1)) := by decide +kernel
theorem W_rows : (tp (W 0)).length = 68 ∧ (tp (W 1)).length = 68 ∧ (tp (W 0)).dropLast = (tp (W 1)).dropLast := by decide +kernel

/-- **Two recognized tapes with the same kept rows, depths and labels, one smaller than the other.** -/
theorem same_read : ∃ U V : Pat, Rec U ∧ Rec V ∧ read U = read V ∧ Less V U :=
  ⟨_, _, rec_tp (W_legal (j := 1) (by omega)), rec_tp (W_legal (j := 0) (by omega)), W_read.symm, (less_tp (W_legal (by omega)) (W_legal (by omega))).mpr W_less⟩
/-- **No reflexive relation on these lists excludes "V is smaller than U" on all recognized tapes.** -/
theorem no_relation (R : List (ℕ × Lab) → List (ℕ × Lab) → Prop) (refl : ∀ X, R X X) : ¬ ∀ U V : Pat, Rec U → Rec V → R (read U) (read V) → ¬ Less V U := fun h => by
  obtain ⟨U, V, a, b, e, l⟩ := same_read
  exact h U V a b (e ▸ refl _) l
/-- The covering of canonical tapes fails on recognized ones. -/
theorem rcov_larger : ∃ U V : Pat, Rec U ∧ Rec V ∧ RCov U V ∧ Less V U := by
  obtain ⟨U, V, a, b, e, l⟩ := same_read
  exact ⟨U, V, a, b, by obtain ⟨f, h⟩ := RCov.refl U; exact ⟨f, e ▸ h⟩, l⟩

end LogicUnity.CrossRepo.MixedRecog
open LogicUnity.CrossRepo.MixedRecog
#print axioms value_rows
#print axioms source_value
#print axioms no_relation
#print axioms rcov_larger
