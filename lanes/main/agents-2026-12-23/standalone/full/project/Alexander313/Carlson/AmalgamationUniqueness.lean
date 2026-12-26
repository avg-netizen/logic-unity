-- Origin: alexander-open-problems-results, module Alexander313.Carlson.AmalgamationUniqueness; 4 of 75 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.AmalgamationExistence

/-! # AmalgamationUniqueness

1 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.Str:
`Amalgamation.mem`.
-/

noncomputable section

namespace Alexander313.Carlson.Str

variable {n : ℕ} {P : Fin n → Str ℚ} {Q Q' : Str ℚ}

variable {f f' : Fin n → ℚ → ℚ}

/-- Each supplied input embedding lands in the whole amalgamation. -/
theorem Amalgamation.mem (d : Amalgamation P Q f) (i : Fin n)
    {x : ℚ} (hx : x ∈ (P i).U) : f i x ∈ Q.U :=
  (d.exact i).isSub.1 ((d.embeddings i).mem hx)

end Alexander313.Carlson.Str

end
