# T3-screen report: openai/math families 378–384 against the question catalogue

Date 2026-12-13. Mirror at upstream `0a7d702b`. Stopped after step 4 as briefed.

## Result

Nine catalogue questions are answered and four are narrowed. Families 379, 381 and 384 answer no numbered question. Full reasoning: `thesis-catalog/research/openai-math-2026-12-13-screen.md`.

Nothing in this session is Lean-checked. No Lean was built, so there is no build status and no axiom listing to report. "Lean" below means the statement is in the family's scope document and Comparator challenge file; "manuscript" means it is a manuscript theorem the scope document does not list. Every reduction from a question to a theorem is a reading argument of mine unless a published theorem is named.

| Question | Family | Verdict | Rests on | Reduction |
|---|---|---|---|---|
| 4166 List 4-Coloring in 2^{o(n)} | 378 | Positive | Lean: #k-SAT in (L+1)^{O_k(1)}·2^{O_k(n(log log n)²/√log n)} | Mine: 4-CNF on 2n variables |
| 4170 ETH lower bound for independent set | 378 | Negative | Same | Mine: 3-CNF on O(n) variables with an adder circuit |
| 5001 strongly polynomial LP, real data | 380 | Positive | Manuscript theorem (real data); Lean covers rational data | Mine: standard form to inequality form |
| 498 deterministic mean-payoff games | 380 | Positive | Manuscript theorem "Values and optimal policies"; not in Lean | None needed |
| 497 simple stochastic games | 380 | Positive | Same manuscript theorem and its stated corollary; not in Lean | None needed |
| 1556 polynomial Hirsch | 380 | Negative | Lean `not_polynomialHirsch` | Mine: p(m,d) ≤ c(m+1)^k since d < m |
| 1815 Leopoldt (λ_{K,p} injective) | 382 | Positive | Lean `leopoldt` | Mine: rank form ⇔ injectivity form (standard) |
| 2417 Zilber–Pink in (ℂ*)ⁿ | 383 | Positive, one fact recalled and not checked | Lean / manuscript Theorem 1 (finitely many optimal subvarieties) | Mine; see decision 1 |
| 1510 squarefree values at primes | 383 | Positive given Pasten 2015, Theorem 1.1 | Lean `sharp_higher_abc` (number-field abc) | Pasten's theorem read in the held PDF; agreement of the two abc formulations is his remark plus my reading |
| 3112 finite logarithm not 𝒜-algebraic | 383 | Narrowed: irrational | Lean integer abc + Matsusaka–Seki 2026 Theorem 8.1 (held PDF) | Mine: the element is −2·log_𝒜(2) |
| 3511 free pro-p for almost all p | 382 | Narrowed: Leopoldt half holds for all p | Lean `leopoldt` | Mine |
| 354 MAX-k-SAT | 378 | Narrowed: 2^{o(n)} when clauses are O(n) | Lean | Mine |
| 4160 SETH-tight base for Hom(H) | 378 | Narrowed: SETH is false, the lower-bound half is empty | Lean | Mine |
| 1557, 139, 356, 1312, 1105 | 380, 378, 379, 383, 384 | Not a match (reasons in the records) | | |

Read and set aside without a record: 142, 305, 602, 996, 1315, 1401, 1520, 1806, 1822, 1931, 2021, 3106, 3444, 4165, 4169, 4558, 4560 (one line each in the note).

Five leads among thesis extracts that have no question number are listed in the note (ω = 2, strongly polynomial feasibility, abc, Mumford–Tate for abelian varieties, the attractor conjecture). No records were filed for them.

## What failed or deviated

- **The December 12 validator rejects the new count, as the brief foresaw.** Its only error is "Earlier claim records changed", which is its combined check that the count is 52. Running it rewrote `CHECKS.json` and `updates/2026-12-12/VALIDATION.json` with `passed: false`. I copied the passing versions of both, and the 52-record `CLAIMS.json`, to `updates/2026-12-13/archive/before-screen/` before running anything. I did not rewrite `CHECKS.json`, because it is outside the write area.
- **The sibling validator passes:** `updates/2026-12-13/validate.py` → `VALIDATION.json`, 70 records, the first 52 identical to the archived copy, 18 new, 26 links, no errors. It checks bookkeeping and quoted anchors, not mathematics.
- **Record ids carry the family** (`TH-497-380`, not `TH-497`). The October records already hold a `TH-497` (family 104, quasipolynomial, partial) and a `TH-2417-016` (not a match). Both are untouched; the new records for 497 and 2417 supersede them in substance.
- **`proof_status` differs from the December 12 records.** The new records use `upstream_result_stated_as_result`, with added fields `lean_artifact` and `reduction`, to follow the wording rule. TH-988 and TH-603 still read `upstream_claim_not_independently_verified`, and the December 12 note and README still use "claims" and "unchecked"; I did not edit them.
- **Path in the brief:** `thesis-catalog/data/questions.json` does not exist; the file is `thesis-catalog/data/doctoral-question-collections/questions.json`.
- **Search limits:** Grep skips the subject files that contain NUL bytes unless they are named, so I searched those by explicit path. The compressed stores (`conjectures/extracted.jsonl.gz`, held `.txt.gz` texts) were not searched; `zgrep` is not on the allow-list. The search was by keyword.

## Files changed

Created:
- `thesis-catalog/research/openai-math-2026-12-13-screen.md`
- `inverse/inquiries_external/openai-math/updates/2026-12-13/file_screen.py`, `validate.py`, `VALIDATION.json`, `question-snapshot.json`
- `inverse/inquiries_external/openai-math/updates/2026-12-13/archive/before-screen/` (`CLAIMS.json`, `CHECKS.json`, `VALIDATION.json`, `NOTE.json`)
- this report

Modified:
- `inverse/inquiries_external/openai-math/CLAIMS.json`: 18 records appended and a `december_13_2026_addendum` key added
- by the December 12 validator, as a side effect of running it: `CHECKS.json`, `updates/2026-12-12/VALIDATION.json` (both now `passed: false`) and `updates/2026-12-12/PROGRAMME-REFERENCES.json` (regenerated)

Not touched: `thesis-catalog/data/`, `projects/open-problems-catalog/`, any Git state.

## What the owner must decide

1. **Question 2417.** The answer needs (ℂ*)ⁿ, with torsion cosets as special subvarieties, to be a mixed Shimura variety in Pink's sense. I recall this from Pink's 2005 paper and did not verify it; the manuscript does not state the torus case. Confirm it, or downgrade `TH-2417-383` to partial.
2. **Question 4170.** Filed as negative because the lower bound asked for does not exist. Its wording is an implication from ETH, which is now vacuous. Negative, or moot?
3. **Questions 497, 498 and the real-data part of 5001** rest on manuscript theorems outside the Lean artifact. Should such answers enter the catalogue on the same footing as the Lean-covered ones?
4. **`CHECKS.json`** now says the mirror fails validation, only because the December 12 validator expects 52 records. Restore the archived copy, or have it point to `updates/2026-12-13/VALIDATION.json`.
5. **Whether to bring TH-988, TH-603 and the December 12 note in line with the wording rule**, and whether the thirteen answered or narrowed questions should get status notes or ledger entries.

## Single next step

Confirm the torus fact for question 2417 against Pink's paper (decision 1); it is the only verdict here that depends on something neither read nor derived.
