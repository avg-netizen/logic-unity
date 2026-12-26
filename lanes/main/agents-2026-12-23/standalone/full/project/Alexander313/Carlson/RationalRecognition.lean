-- Origin: alexander-open-problems-results, module Alexander313.Carlson.RationalRecognition; 72 of 261 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.FiniteDerivationNormalization
import Alexander313.Carlson.RationalPresentation

/-! # RationalRecognition

10 of the 29 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.Finite.RationalPresentation:
`Alexander313.Carlson.Finite.RationalWitness`, `Alexander313.Carlson.Finite.RationalCertificate`,
`Alexander313.Carlson.Finite.RationalWitness.check`,
`Alexander313.Carlson.Finite.RationalWitness.check_eq_true`, `checkCertificate`, `checkGeneration`,
`checkGeneration_sound`, `checkGeneration_complete`.
-/

namespace Alexander313.Carlson.Finite

/-- Untrusted finite data for a rational derivation on one common grid. -/
structure RationalWitness (n : ℕ) where
  labels : Fin n → ℚ
  source : PatternCode n
  target : PatternCode n
  derivation : ℕ
  deriving Encodable

/-- The grid size is part of the natural-number certificate. -/
abbrev RationalCertificate := Σ n, RationalWitness n

namespace RationalWitness

variable {n : ℕ}

/-- Check the whole ordered grid, its two claimed rational endpoints,
and the finite derivation selected by `finiteCheck`. -/
def check (c : RationalWitness n)
    (finiteCheck : PatternCode n → PatternCode n → ℕ → Bool)
    (P Q : RationalPresentation) : Bool :=
  letI : Decidable (StrictMono c.labels) := by
    unfold StrictMono
    infer_instance
  decide (0 < n ∧ StrictMono c.labels ∧
    Str.IsIso c.source.toStr P.toStr c.labels ∧
    Str.IsIso c.target.toStr Q.toStr c.labels) &&
      finiteCheck c.source c.target c.derivation

@[simp] theorem check_eq_true (c : RationalWitness n)
    (finiteCheck : PatternCode n → PatternCode n → ℕ → Bool)
    (P Q : RationalPresentation) :
    c.check finiteCheck P Q = true ↔
      0 < n ∧ StrictMono c.labels ∧
        Str.IsIso c.source.toStr P.toStr c.labels ∧
        Str.IsIso c.target.toStr Q.toStr c.labels ∧
        finiteCheck c.source c.target c.derivation = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

end RationalWitness

namespace RationalPresentation

/-- Decode a common-grid witness and reject every failed decode or check. -/
def checkCertificate
    (finiteCheck : ∀ n, PatternCode n → PatternCode n → ℕ → Bool)
    (P Q : RationalPresentation) (code : ℕ) : Bool :=
  match Encodable.decode (α := RationalCertificate) code with
  | none => false
  | some c => c.2.check (finiteCheck c.1) P Q

theorem checkCertificate_eq_true
    (finiteCheck : ∀ n, PatternCode n → PatternCode n → ℕ → Bool)
    (P Q : RationalPresentation) (code : ℕ) :
    checkCertificate finiteCheck P Q code = true ↔
      ∃ c : RationalCertificate, Encodable.decode code = some c ∧
        c.2.check (finiteCheck c.1) P Q = true := by
  cases hd : Encodable.decode (α := RationalCertificate) code <;>
    simp [checkCertificate, hd]

/-- A known witness can be checked without evaluating its numeric encoding. -/
@[simp] theorem checkCertificate_encode
    (finiteCheck : ∀ n, PatternCode n → PatternCode n → ℕ → Bool)
    (P Q : RationalPresentation) (c : RationalCertificate) :
    checkCertificate finiteCheck P Q (Encodable.encode c) =
      c.2.check (finiteCheck c.1) P Q := by
  simp only [checkCertificate, Encodable.encodek]

/-- Recognize rational generation by restriction of an exact chain. -/
def checkGeneration (P Q : RationalPresentation) (code : ℕ) : Bool :=
  checkCertificate (fun n => @Alexander313.Carlson.Finite.checkGeneration n) P Q code

theorem checkGeneration_sound {P Q : RationalPresentation} {code : ℕ}
    (h : checkGeneration P Q code = true) : Str.Generates P.toStr Q.toStr := by
  obtain ⟨⟨n, c⟩, _, hc⟩ :=
    (checkCertificate_eq_true
      (fun n => @Alexander313.Carlson.Finite.checkGeneration n) P Q code).mp h
  obtain ⟨hn, hm, eP, eQ, hd⟩ := (RationalWitness.check_eq_true c _ P Q).mp hc
  exact checkGeneration_sound_of_labels hn hm eP eQ hd

/-- Every rational generation witness has an accepted natural-number code. -/
theorem checkGeneration_complete {P Q : RationalPresentation}
    (h : Str.Generates P.toStr Q.toStr) :
    ∃ code, checkGeneration P Q code = true := by
  obtain ⟨n, hn, labels, C, D, code, hm, eP, eQ, hc⟩ :=
    generates_finite_complete h
  let c : RationalCertificate := ⟨n, ⟨labels, C, D, code⟩⟩
  refine ⟨Encodable.encode c, ?_⟩
  rw [checkGeneration, checkCertificate_encode]
  exact (RationalWitness.check_eq_true _ _ P Q).mpr ⟨hn, hm, eP, eQ, hc⟩

end RationalPresentation

end Alexander313.Carlson.Finite
