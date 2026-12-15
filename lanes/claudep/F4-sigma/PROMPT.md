# F4: decide σ = sup_n B(n) in pure R₂ (Lean + Wilken)

Read `lanes/claudep/RULES.md` first and follow it. Fresh session on a small API balance: read only what you need, stop at the halting condition. Lean only in NEW files `lean/LogicUnity/CrossRepo/RnSigmaExact*.lean`; report to `lanes/claudep/F4-sigma/REPORT.md`. Edit no existing file. Build only your own modules (from `lean/`, under `timeout`).

## Read first
- `tracks/A-reflection-algebra/notes/A-R1062.md` and `lean/LogicUnity/CrossRepo/RnWilkenLandmarksSibling.lean`: B(n) is the least b+n with r < c < b, c <₂ b, and both r and c reaching b+n in row one; `iterationSup_le_iff`: σ ≤ E iff such a triple with b+n < E exists for every n. Also `RnWilkenLandmarks.lean` (κ_{ε₀} = ε₀, lh(ε₀) = ε₀·(ω+1)).
- `lanes/claudep/F3-wilken-landmarks/REPORT.md` (questioned σ = ε_ω; proposed pair at ε_ω·ω, ε_ω·(ω+1) gives only an upper bound for B(1); alternative σ = ε_{ω^ω}, conjectural).
- `tracks/A-reflection-algebra/notes/drafts/I1-WILKEN-LANDMARKS-draft.md` (PDF-checked landmarks, page refs; Corollary 4.6, Defs 3.37/3.43/3.44, lh(κ_α) = κ_α + dp(α)). PDF: `../inverse/logic-lineages/gunnar-wilken/papers/2021-pure-sigma2-elementarity-beyond-the-core.pdf` (read pages with the Read tool).
- Known in Lean: ε₀·ω^(ω²+ω) ≤ σ (RnSigmaOmegaBound), σ+1 < ν ≤ V(S_ω) (RnSigmaRefutation/RnSigmaOmegaBound), ν = lh(σ) (RnKappaIndexValue), shift theorems (RnSerialCalibrationShift `shift_iff`, RnTopPointUnconditional{Shift,} `iso_of_zero`, RnSharedExactShift `relative_shift`, RnAnFamilyLaws `ge_mul_omega`), R_k·ω^ω ≤ R_(k+1) (RnRootK*).

## User caution
Wilken's paper has small slips here and there. Use a printed value only if corroborated two ways (example + governing definition/lemma, or hand recomputation). Report Lean disagreement as "possible Wilken slip or misreading", quoting both sides.

## Task
Decide σ: determine by hand, from Wilken's classification (Cor. 4.6) and the triple criterion, the least witnesses for B(1), B(2), …, hence σ (candidates: ε_ω, ε_{ω^ω}, other). Then prove in Lean whichever bounds you can: an upper bound σ ≤ E by exhibiting triples below E for every n (via shift theorems), and a lower bound by excluding earlier triples. Target: σ exactly; at minimum, improve the lower bound beyond ε₀·ω^(ω²+ω) and state the exact candidate with the precise missing exclusion lemma.

## Halting
σ exact, or a strictly improved proved bound plus the exact missing lemma. Integrity: no `sorry`, no `native_decide` on universal claims, standard axioms; `#print axioms` for main theorems at the end of each file. Grade every claim Lean / paper / conjecture. REPORT.md: statements, results, build status, axioms, disagreements with Wilken, single next step. Final message: five-line summary.
