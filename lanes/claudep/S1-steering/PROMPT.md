# Steering consult: the general I-1 programme in logic-unity (read-only)

Read `lanes/claudep/RULES.md` first and follow it. This is a **steering consult, not a proof task**: do not write Lean, do not build. Write only `lanes/claudep/S1-steering/REPORT.md`. Budget: be economical — read the files named below, skim others only if a specific question needs them; stop when the report is written.

## What "general I-1" means here
Carlson's original patterns-of-embeddings programme (extend patterns of resemblance to patterns coding embeddings that move ordinals; recursive finite-pattern calculus, core, iteration/comparison, notation systems mirroring the large-cardinal hierarchy), not merely "every Qi pattern has a rank". Defined in `I1-PROGRAMME.md` (repo root). Read it, especially: the component table (rows 1–12), "Priority (user, 2026-12-14)", "Method (user, 2026-12-14)", and "Current complete canonical-value boundary (2026-12-15)".

## Standing user direction
- Candidate A (Qi's basic Laver patterns + reflection certificates) is the focus while it progresses; broad sweeps of other regimes for ideas are welcome, but no translation of existing work into a new formalism without a named block it would break.
- Method: general laws proved in Lean; enumeration/computation only with a clear target and halting condition.
- Workforce: three Claude subagent lanes at a time, Astra (Codex) on the R_n correspondence, Gemini (web) sending blueprints and now compiling Lean.

## Digest of the last ~36 hours (A-R1019–A-R1053; notes in `tracks/A-reflection-algebra/notes/A-R10xx.md`)
**Gain 2 (the literal ordinal between Qi's stages; front for Qi's claimed r(p_BO)=ψ(Ω_ω)):**
- Lower bound now D_ω f0 (0) ≤ gain 2 (A-R1046), where f0 α = F_α(0), F₀ enumerates closed ordinals, F₀(0)=L(1)=large Veblen ordinal. Still below nextType(Λ₁)(0) ≤ Λ₂(0) < towerMinimum 2 < Bachmann–Howard (A-R1022/1023/1025).
- The lower-bound valuation family (evp/evq, per-point head readings) appears exhausted near D_ω: nesting depth it credits is syntactic (A-R1039 spine law), frames freeze (A-R1042); a cap lemma is partly proved (A-R1049).
- Upper bound: only gain 2 < ω₁ in Lean (A-R1041). Four frame-read semantics failed with concrete counterexamples (A-R1028/1036/1041/1044). A Buchholz-style collapse semantics (A-R1052) makes all 11 moves non-increasing on the real grammar and 10/11 limit laws hold; the last (unitLeaf) needs C(α) hull bookkeeping, proved unavoidable; a conditional bound gain 2 ≤ ω^ω^ψ₀(L_b,0) rests on a hypothesis probably false for the minimal hull. Agent heuristic: repaired bound ≈ ψ₀(ω^ω^(Ω₂+1)), above Bachmann–Howard. A lane is designing the collapse "header" now.
**Comparison/notations (component 6):** complete computable notation below L(1) (A-R1024); term comparison reaches L(1) semantically, the call-closed computable fragment still ends near S (A-R1026/1031); total computable normal form for all Candidate A unit forests below φ(2,0) (A-R1047, also Astra).
**R_n correspondence (pure order two, with Astra and Gemini):** first pure-R₂ pair (ε₀·ω, ε₀·(ω+1)) unconditional (A-R1032); serial T_k = ε₀·(ω·k+1) and the hard-wall shift theorem (A-R1040); universal hard walls, σ = sup B(n) attained by no code, A1 unconditional (A-R1043); A_n family to ε₀·ω^ω (A-R1045); chain up to C(2,0) (A-R1050); least positive covers exact at row 1 everywhere (A-R1037); revlex least covers (A-R1038); Astra: original ii3 2 at canonicalAnswer 2, Carlson-core converses (805fa51, ebb1b16); Gemini Lean: attained values = hard walls below Carlson's coreBound (A-R1048), ν ≠ v₅ (A-R1051). Encoder (A-R1053): the order-type-continuous Candidate A → R₂ encoder is unique and exists exactly below canonicalAnswer 2; extending existing families reduces to calibrating positions ι in the complete image (only ω^(ω+1) ≤ canonicalAnswer 2 proved). Lanes running: index calibration, exact W(k,n).
**Untouched or thin:** moving-embedding semantics beyond Candidate A (measurable/o(κ)/extenders), iteration/comparison of patterns, isominimal realizations/coverings for Candidate A itself, WQO transfer (Lineages II-4), pure R₃ (II-7), additive R₂⁺ (II-6), proof-theoretic calibration (I-2), two-sided large-cardinal strength.

## Questions for you (answer each, concretely, with reasons)
1. Is the current allocation right? Of the fronts above, which have the best ratio of programme value to expected effort for the next ~2 days, and which should be paused?
2. Gain 2: is pursuing an exact value (upper bound via collapse) worth it relative to other components, given the lower and upper bounds may end far apart? Is there a cheaper decisive question (e.g. gain 2 vs Bachmann–Howard) and a better route to it?
3. R_n correspondence: does the reduction to calibrating ι in the complete image look like the right next target, or is there a more structural route (e.g. via Carlson's core/coverings) that would also feed I-1's "recursive calculus and core" component for Candidate A?
4. What is the single biggest gap between the current state and Carlson's original programme (component table), and what is the smallest concrete theorem that would start closing it?
5. Any risks you see: places where results may be weaker than they look, scope creep, or work that would be wasted.
Give a ranked list of 3–6 recommended next lanes, each with a one-paragraph brief (target, halting condition, files to build on).

Write REPORT.md with: the answers, the ranked recommendations, and anything you would flag. Final message: five-line summary.
