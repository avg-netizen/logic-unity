-- Origin: alexander-open-problems-results, module Alexander313.Carlson.ComputableAmalgamation; 27 of 59 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.AmalgamationCertificates

/-! # ComputableAmalgamation

6 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.Finite.ComputableAmalgamation:
`leastCode`, `leastCode_check`, `emptyCertificate`, `compute`, `compute_amalgamation`.
-/

namespace Alexander313.Carlson.Finite.ComputableAmalgamation

open AmalgamationCertificate

variable {n : ℕ}

/-- The first code accepted by the original finite amalgamation verifier. -/
def leastCode (P : Fin n → RationalPresentation) (hP : ∀ i, (P i).toStr.IsPattern) : ℕ :=
  Nat.find (AmalgamationCertificate.exists_code P hP)

theorem leastCode_check (P : Fin n → RationalPresentation)
    (hP : ∀ i, (P i).toStr.IsPattern) :
    checkCode P (leastCode P hP) = true :=
  Nat.find_spec (AmalgamationCertificate.exists_code P hP)

/-- A total fallback for decoded data. It is never selected by a valid
pattern-family search, since malformed codes are rejected by the checker. -/
def emptyCertificate (n : ℕ) : AmalgamationCertificate n :=
  (⟨∅, ∅, ∅⟩, fun _ => [], fun _ => 0)

/-- Decode the first accepted certificate. Every computation used here
is an executable operation on finite data and natural numbers. -/
def compute (P : Fin n → RationalPresentation) (hP : ∀ i, (P i).toStr.IsPattern) :
    AmalgamationCertificate n :=
  (Encodable.decode (leastCode P hP)).getD (emptyCertificate n)

theorem compute_check (P : Fin n → RationalPresentation)
    (hP : ∀ i, (P i).toStr.IsPattern) : (compute P hP).check P = true := by
  obtain ⟨c, hd, hc⟩ := (checkCode_eq_true P (leastCode P hP)).mp (leastCode_check P hP)
  simpa only [compute, hd, Option.getD_some] using hc

/-- The computed finite target and stored maps satisfy the original
embedding, union and exactness conditions of Definition 15.8. -/
theorem compute_amalgamation (P : Fin n → RationalPresentation)
    (hP : ∀ i, (P i).toStr.IsPattern) :
    Str.Amalgamation (fun i => (P i).toStr) (compute P hP).1.toStr
      (compute P hP).maps :=
  check_sound (compute_check P hP)

end Alexander313.Carlson.Finite.ComputableAmalgamation
