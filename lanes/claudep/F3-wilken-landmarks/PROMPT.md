# F3: pure-R₂ landmarks against Wilken 2021 (Lean)

Read `lanes/claudep/RULES.md` first and follow it. Fresh session on a small API balance: read only what you need, stop at the halting condition. Lean only in NEW files `lean/LogicUnity/CrossRepo/RnWilkenLandmarks*.lean`; report to `lanes/claudep/F3-wilken-landmarks/REPORT.md`. Edit no existing file. Build only your own modules (`lake build LogicUnity.CrossRepo.RnWilkenLandmarks...` from `lean/`, under `timeout`).

## Read first (only these, plus lemmas you need)
- `tracks/A-reflection-algebra/notes/drafts/I1-WILKEN-LANDMARKS-draft.md` — landmarks checked against the PDF, with page refs, Wilken's κ/dp/ν/lh recursions (Defs 3.37, 3.43, 3.44), OCR corrections, "safe Lean targets" vs "needs care".
- `tracks/A-reflection-algebra/notes/A-R1057.md` and `lean/LogicUnity/CrossRepo/RnKappaIndex{,Value}.lean` (κ-index law: `hardWall_iff_lh`, `lh_strictMono`, `valueIndex_eq_iff_kappaIndex`, `limit_next_value`, `iterationSup_next_value` — ν = lh(σ)).
- `I1-FRONTIER.md` (component 3/6/8 blocks) for the current R₂ state: σ = `RnLimitIterationCode.iterationSup` with ε₀·ω^(ω²+ω) ≤ σ (RnSigmaOmegaBound.lean), σ+1 < ν ≤ V(S_ω) < V(Q₂) (RnSigmaRefutation, RnSigmaOmegaBound), ι(T₁) = ε₀ (RnIndexCalibrationEpsilon), shift theorems (RnSerialCalibrationShift `shift_iff`, RnTopPointUnconditional{Shift,} `iso_of_zero`, RnSharedExactShift `relative_shift`, RnAnFamilyLaws `ge_mul_omega`).

## User caution
Wilken's paper has small slips here and there (nothing irreparable). Use a printed value as a Lean target only if it is corroborated two ways (an example and the governing definition/lemma, or a hand recomputation). If Lean disagrees with a printed value, report it as "possible Wilken slip or misreading", quoting both sides — not as a refutation.

## Targets, in order
1. lh(ε₀) = ε₀·(ω+1) in every `presents (· ≤ 2) false rows` (checker's derivation, not printed — prove it).
2. σ = ε_ω (σ = sup_n B(n)); i.e. the upper bound σ ≤ ε_ω (lower bound ε₀·ω^(ω²+ω) exists) — via ε_ω being ≤₁-minimal with κ_{ε_ω} = ε_ω and the B(n) roots/values below it.
3. ν = lh(ε_ω) = ε_ω·(ω+1)+1 (κ-index law gives ν = lh(σ)).
4. If reached: ι(ν) = ε_ω (so ε_ω < canonicalAnswer 2), and V(Q₂) = φ(2,0)·(ω²+2) or a clean bound toward it.
Do NOT work on the shared-root roots R_k / W(k,n) (another lane: RnRootK*).

## Halting
Stop after 3 (4 if cheap), or at the first disagreement or blocked step (report it at once, with both sides). Integrity: no `sorry`, no `native_decide` on universal claims, standard axioms; `#print axioms` for main theorems at the end of each file. Grade every claim Lean / paper / conjecture. REPORT.md: statements, results, build status, axioms, disagreements, single next step. Final message: five-line summary.
