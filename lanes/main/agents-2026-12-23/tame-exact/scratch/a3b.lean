/-- The finite check for `sound_not_needed`. -/
def checkG (r : Row × ℕ) (c : ℕ) : Bool :=
  let P := rootG r c++[sR 6]
  let A := (rawStep (rootG r c) 0).getD []
  let X := (M A).getD []
  OmegaLinedSeeds.patternSyntax P && decide (Raw.case P = .successor) && decide (P.length = 6) && decide (Raw.case (rootG r c) = .limit) && decide (stableOK (rootG r c) = false) &&
    decide (rawStep (rootG r c) 0 = some A ∧ Raw.case A = .M ∧ M A = some X ∧ ¬ A.dropLast <+: X)
