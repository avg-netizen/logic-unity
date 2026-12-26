-- Origin: alexander-open-problems-results, module Alexander313.Carlson.FiniteRecognition; 20 of 135 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.FiniteCertificates

/-! # FiniteRecognition

4 of the 20 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.Finite:
`checkGeneration`, `checkGeneration_sound`, `checkGeneration_complete`.
-/

namespace Alexander313.Carlson.Finite

variable {n : ℕ}

/-- Decode, verify, and check both endpoints of a generation-by-restriction certificate. -/
def checkGeneration (P Q : PatternCode n) (code : ℕ) : Bool :=
  match Encodable.decode (α := GenerationCertificate n) code with
  | none => false
  | some c => c.check && decide (c.source = P ∧ c.target = Q)

theorem checkGeneration_eq_true (P Q : PatternCode n) (code : ℕ) :
    checkGeneration P Q code = true ↔ ∃ c : GenerationCertificate n,
      Encodable.decode code = some c ∧ c.check = true ∧ c.source = P ∧ c.target = Q := by
  cases hd : Encodable.decode (α := GenerationCertificate n) code <;>
    simp [checkGeneration, hd, Bool.and_eq_true]

theorem checkGeneration_sound {P Q : PatternCode n} {code : ℕ}
    (h : checkGeneration P Q code = true) : Str.Generates P.toStr Q.toStr := by
  obtain ⟨c, _, hc, hs, ht⟩ := (checkGeneration_eq_true P Q code).mp h
  simpa only [hs, ht] using c.sound hc

theorem checkGeneration_complete {P Q : PatternCode n} (h : Str.Generates P.toStr Q.toStr) :
    ∃ code : ℕ, checkGeneration P Q code = true := by
  obtain ⟨c, hc, hs, ht⟩ := GenerationCertificate.complete h
  refine ⟨Encodable.encode c, (checkGeneration_eq_true P Q _).mpr ?_⟩
  exact ⟨c, Encodable.encodek c, hc, PatternCode.toStr_injective hs,
    PatternCode.toStr_injective ht⟩

end Alexander313.Carlson.Finite
