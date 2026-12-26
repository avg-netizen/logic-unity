-- Origin: alexander-open-problems-results, module Alexander313.Carlson.ComputablePointedPresentation; 70 of 151 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.PartialPointedComparison

/-! # ComputablePointedPresentation

22 of the 31 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.ComputablePointedPresentation:
`point`, `encodePoint`, `point_encodePoint`, `label`, `label_lt_coreBound`, `Answers`, `comparison`,
`comparison_computable`, `comparison_correct`.
-/

namespace Alexander313.Carlson.ComputablePointedPresentation

open Finite

abbrev Data := RationalPresentation × ℚ

/-- Validity uses the existing pattern checker and actual carrier membership. -/
def Valid (d : Data) : Prop := d.1.checkPattern = true ∧ d.2 ∈ d.1.U

instance (d : Data) : Decidable (Valid d) :=
  inferInstanceAs (Decidable (d.1.checkPattern = true ∧ d.2 ∈ d.1.U))

theorem valid_primrec : PrimrecPred Valid :=
  ((Primrec.eq.comp
    (PrimitiveRationalExactness.checkPattern_primrec.comp Primrec.fst)
    (Primrec.const true)).and
    (PrimitiveFiniteData.finset_mem.comp Primrec.snd
      (PrimitiveRationalPresentation.carrier_primrec.comp Primrec.fst))).of_eq
    fun _ => Iff.rfl

/-- A fixed valid replacement, not a semantic choice of an ordinal label. -/
def fallback : Data := (⟨{0}, {(0, 0)}, {(0, 0)}⟩, 0)

theorem fallback_valid : Valid fallback := by decide

/-- Failed decoding and decoded but invalid presentations are distinguished
before both are replaced by the same fixed valid data. -/
def rawData (n : ℕ) : Data := (Encodable.decode n).getD fallback

def data (n : ℕ) : Data := if Valid (rawData n) then rawData n else fallback

theorem rawData_primrec : Primrec rawData :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const fallback)

theorem data_primrec : Primrec data :=
  Primrec.ite (valid_primrec.comp rawData_primrec) rawData_primrec (Primrec.const fallback)

theorem data_valid (n : ℕ) : Valid (data n) := by
  unfold data
  split
  · assumption
  · exact fallback_valid

def point (n : ℕ) : PointedPattern :=
  ⟨⟨(data n).1, (RationalPresentation.checkPattern_eq_true _).mp (data_valid n).1⟩,
    (data n).2, (data_valid n).2⟩

def encodePoint (p : PointedPattern) : ℕ := Encodable.encode (p.seed.val, p.point)

theorem data_encodePoint (p : PointedPattern) :
    data (encodePoint p) = (p.seed.val, p.point) := by
  have hv : Valid (p.seed.val, p.point) :=
    ⟨(RationalPresentation.checkPattern_eq_true _).mpr p.seed.property, p.mem⟩
  simp only [data, rawData, encodePoint, Encodable.encodek, Option.getD_some, if_pos hv]

private theorem pointed_ext (p q : PointedPattern)
    (h : (p.seed.val, p.point) = (q.seed.val, q.point)) : p = q := by
  have hs : p.seed = q.seed := Subtype.ext (congrArg Prod.fst h)
  have hx : p.point = q.point := congrArg Prod.snd h
  cases p
  cases q
  cases hs
  cases hx
  rfl

theorem point_encodePoint (p : PointedPattern) : point (encodePoint p) = p := by
  apply pointed_ext (point (encodePoint p)) p
  dsimp only [point]
  rw [data_encodePoint]

/-- The semantic interpretation is used only in correctness proofs. -/
noncomputable def label (n : ℕ) : Ordinal.{0} := (point n).iota

theorem label_lt_coreBound (n : ℕ) : label n < coreBound := (point n).lt_coreBound

abbrev Answers := PartialPointedComparison.Answers

/-- All five answers are computed from finite data, with termination supplied
by the existing amalgamation theorem for the validated pointed inputs. -/
def comparison (m n : ℕ) : Answers :=
  PartialPointedComparison.answers (PointedPattern.compare (point m) (point n))

theorem comparison_computable : Computable₂ comparison := by
  have hi : Primrec (fun s : ℕ × ℕ => (data s.1, data s.2)) :=
    (data_primrec.comp Primrec.fst).pair (data_primrec.comp Primrec.snd)
  have h := PartialPointedComparison.compare_partrec.comp hi.to_comp
  exact h.of_eq fun s => PartialPointedComparison.compare_eq (point s.1) (point s.2)

theorem comparison_correct (m n : ℕ) :
    ((comparison m n).1 = true ↔ label m = label n) ∧
    ((comparison m n).2.1 = true ↔ label m ≤ label n) ∧
    ((comparison m n).2.2.1 = true ↔ label m < label n) ∧
    ((comparison m n).2.2.2.1 = true ↔ R1 (label m) (label n)) ∧
    ((comparison m n).2.2.2.2 = true ↔ R2 (label m) (label n)) :=
  PointedPattern.compare_correct (point m) (point n)

end Alexander313.Carlson.ComputablePointedPresentation
