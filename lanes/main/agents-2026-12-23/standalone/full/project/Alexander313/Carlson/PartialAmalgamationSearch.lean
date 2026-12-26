-- Origin: alexander-open-problems-results, module Alexander313.Carlson.PartialAmalgamationSearch; 18 of 60 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.ComputableAmalgamation
import Alexander313.Carlson.PrimitiveAmalgamationCertificates

/-! # PartialAmalgamationSearch

3 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.Finite.PartialAmalgamationSearch:
`search`, `search_partrec`, `search_eq_leastCode`.
-/

namespace Alexander313.Carlson.Finite.PartialAmalgamationSearch

open AmalgamationCertificate PrimitiveAmalgamationCertificates

variable {n : ℕ}

def search (P : Fin n → RationalPresentation) : Part ℕ :=
  Nat.rfind (fun code => Part.some (checkCode P code))

theorem search_partrec : Partrec (search (n := n)) :=
  Partrec.rfind checkCode_primrec.to_comp.partrec₂

theorem search_eq_leastCode (P : Fin n → RationalPresentation)
    (hP : ∀ i, (P i).toStr.IsPattern) :
    search P = Part.some (ComputableAmalgamation.leastCode P hP) := by
  apply Part.eq_some_iff.mpr
  apply Nat.mem_rfind.mpr
  refine ⟨?_, ?_⟩
  · simp only [Part.mem_some_iff]
    exact (ComputableAmalgamation.leastCode_check P hP).symm
  · intro m hm
    simp only [Part.mem_some_iff]
    have hn : checkCode P m ≠ true := Nat.find_min (AmalgamationCertificate.exists_code P hP) hm
    cases hb : checkCode P m with
    | false => rfl
    | true => exact (hn hb).elim

end Alexander313.Carlson.Finite.PartialAmalgamationSearch
