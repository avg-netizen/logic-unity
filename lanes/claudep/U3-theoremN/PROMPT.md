Read `lanes/claudep/RULES.md` first and follow it.

# Task: Theorem N in arbitrary dimension as a certificate reduction (Track C)

You are in `projects/logic-unity`. `lean/LogicUnity/Lanes/FableC1/Pumping.lean` proves LU-C-L5 in general (`pumping_real`: for a real matrix with natural entries, `A 0 0 ≥ 1` and absorbing last row, `MatGE (A^(n+c)) (A^n)` when `n ≥ d−1` and `1,…,d−1 ∣ c`). Theorem N (LU-C-T7) is Lean-checked for dimension at most 3 through certificates (`no_strict_of_cert`, `dim2_natural`, `dim3_natural`; find them with Grep under `lean/LogicUnity/TrackC` and `lean/LogicUnity/Lanes`).

1. State and prove the general reduction: if there is a derivation `◁ p xⁿ q ▷ →⁺ ◁ p x^(n+c) q ▷` in the system 𝒯 that uses all eleven rules, with `n ≥ d − 1` and `1,…,d−1 ∣ c`, then no natural matrix interpretation of dimension `d` orients all rules weakly and one strictly. Model it on how `dim3_natural` uses its certificate and `sq_sq_ge_sq_dim3`; read those proofs and the definitions they use, nothing else. New file `lean/LogicUnity/Lanes/FableC1/TheoremN.lean`.
2. Re-derive `dim3_natural` (or its statement) from the general reduction and the existing dimension-3 certificate, as a check that the reduction has the right shape.
3. Only if 1 and 2 compile: look for a dimension-4 certificate (`n ≥ 3`, `6 ∣ c`, for example `◁t1³▷ →⁺ ◁t1⁹▷`) with a search script in `lanes/claudep/U3-theoremN/`. Use the existing derivation-search or replay code if there is any (Grep `tracks/C-collatz/code` for the script that produced the 31 → 283 and 145 → 577 certificates). Give it a fixed budget of ten minutes of compute. A found certificate must be replayed in Lean to count; a failed search is reported as a bounded negative.

Stop rule: stop after step 2 if step 3 has no existing search code to reuse, otherwise after the ten-minute search. Write `lanes/claudep/U3-theoremN/REPORT.md` with exact statements, build commands and axioms, the register text for LU-C-T7, and the single next step. Do not edit existing files.
