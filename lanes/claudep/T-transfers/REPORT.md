# T-transfers — openai/math December 12 snapshot against Lineages and Unity

Session of 2026-12-12. Everything below is **reading or paper argument, not Lean-checked**, unless it says otherwise. I built no Lean and ran no Comparator. Under the owner's standing instruction the upstream headline results are taken as trustworthy inputs; their audit state is recorded in §2.

## 1. What was done

- Cloned `https://github.com/openai/math` (depth 1) to `inverse/inquiries_external/openai-math/updates/2026-12-12/upstream`. Commit `0a7d702ba75db81ba09de7600adeefcd637588c1`, 2026-12-12T09:28:30-08:00. The existing `upstream/` (at `1581d4cb`) was not touched. No import script was run.
- Wrote `inverse/inquiries_external/openai-math/updates/2026-12-12/README.md`: the seven families added since October 12 (378–384), counts (372 → 379 families, 719 → 748 manuscripts), changes to 032/079/109, and the status of family 382.
- Read the Schanuel manuscript's abstract, Theorem 1 and decidability corollary (`preprints/Schanuels-conjecture-December-11-2026/build/main.tex`), the Lean scope documents 382/383/384/378/244, and the Comparator statements `Schanuel.lean`, `EffectiveABC.lean`, `CurvePeriodApproximation.lean`, `ComplexLogarithms.lean`, `PadicLogarithms.lean`.
- Read the Lineages entries I-3, I-5, III-6 (`OPEN-PROBLEMS.md` rows and `notes/original-problem-status-2026-11-22.md` sections) and all of `tracks/C-collatz/PROGRAMME.md`; grepped `CONJECTURES.md`.
- One vault query: `vault_grep.py "Schanuel"`.

## 2. Family 382: what is claimed and at what grade

- **Full conjecture, not a case.** Theorem 1: for every z ∈ ℂ^m, trdeg_ℚ ℚ(z₁,…,z_m,e^{z₁},…,e^{z_m}) ≥ rk_ℚ z. A companion paper claims the p-adic conjecture on the disc of convergence of exp_p, for every prime.
- **Lean artifact present.** Comparator challenge `OAI.NumberTheory.Transcendence.schanuel` (permitted axioms `propext`, `Quot.sound`, `Classical.choice`) and a solution module importing a proof tree of about 880 files. A text search of that tree finds no `sorry`, no `axiom` declaration, no `native_decide`. I did not compile it.
- **Decidability of ℝ_exp is not in Lean.** `lean/docs/382.md` says so explicitly. It is a manuscript corollary: real Schanuel, then Berarducci–Gallinaro Theorem 14.4 (completeness of the axioms: ordered field, definable completeness, exp′ = exp, exp(0) = 1), then proof search. Macintyre–Wilkie is cited for the original reduction.
- **Audit state.** Upstream `formalization.yaml`: `review.status: unchecked`. No external audit recorded. Release is one day old.

## 3. Verdicts on the three touchpoints

### Touchpoint 1 — Schanuel ⇒ decidability of ℝ_exp, against III-6 and I-5

**Verdict (c), no transfer. The supervisor's reading is confirmed.**

- **III-6** (text: "Does DCF₀ satisfy property (2) of *Recursively presentable prime models*?… The full DCF₀ question is equivalent to decidability of constrained pairs over ℚ… The remaining unary decision problem is open"). DCF₀ is already decidable; the open part is deciding which pairs of differential polynomials over the constant field ℚ isolate a type. That is a question inside differential algebra, and a decision procedure for sentences about the real function exp does not express it. The exponential fact that does live in differential fields, Ax's functional Schanuel theorem, has been a theorem since 1971 and is not what 382 adds.
- **III-6, second clause** ("natural counterexamples to (1) and (2)"). Th(ℝ_exp) does not supply one either. Paper argument, unverified: in an o-minimal expansion of an ordered field every nonempty ∅-definable set contains a ∅-definable point, so a decidable such theory has a computable complete-formula selector (search for ψ with T ⊢ ∃!x ψ ∧ ∀x(ψ → φ)) and a decidably presentable prime model dcl(∅). Under 382, ℝ_exp is therefore a new natural *positive* instance of both properties, like RCF.
- **I-5** (first-order Vaught). Th(ℝ_exp) is o-minimal by Wilkie (1996) with no hypothesis, and Vaught's conjecture is known for o-minimal theories (Mayer 1988). Schanuel changes nothing there. Lineages' I-5 residual (the connected Borel decoder and model-spectrum bridge for the AFK-reduct completions) has no exponential or o-minimal ingredient.
- Lineages contains no entry on the real exponential field, o-minimality or Schanuel (grep: no hits in `OPEN-PROBLEMS.md` or the status notes).

### Touchpoint 2 — effective abc / p-adic Schanuel and Collatz cycles, against Track C

**Verdict (c), no transfer. One part of the supervisor's reading needs correcting: effective abc does not tighten cycle bounds; it is weaker than what Baker's method already gives.**

Setting. T as in `PROGRAMME.md`. Take a cycle of T in the positive integers with L elements, K of them odd, least element m.

1. *Cycle identity.* 2^L = ∏_{n odd in the cycle} (3 + 1/n). Hence 0 < Λ := L·log 2 − K·log 3 = Σ log(1 + 1/(3n)) < K/(3m).
2. *Baker-type statement (already in the literature).* Rhin (1987), in the form used by Simons–de Weger (2005): Λ ≥ exp(−13.3·(0.46057 + log L)). Constants quoted from memory; check the source before use. With step 1:

   **m < 153 · K · L^{13.3}.**

   The least element of a cycle is bounded by a polynomial in its length. Cycle-length lower bounds come from a different source: the verified range for m together with the continued fraction of log₂3 (Eliahou).
3. *What effective abc gives.* Apply abc to 3^K + D = 2^L with D = 2^L − 3^K. Since rad(3^K · D · 2^L) ≤ 6D, one gets D ≥ (1/6)·(2^L/K_ε)^{1/(1+ε)}, so Λ ≥ D/2^L ≥ 2^{−εL/(1+ε)}/(6·K_ε^{1/(1+ε)}) and

   **m < 2 · K · K_ε^{1/(1+ε)} · 2^{εL/(1+ε)}.**

   This is exponential in L where Rhin's bound is polynomial. For two fixed primes, linear forms in logarithms beat abc. In addition the upstream constant (`EffectiveABC.lean`) is K_ε = 3^(2^((2^(W^50))^3)) with W = 2^⌈64000(1+2ε)/ε⌉. So family 383 improves nothing here.
4. *What family 382 could give, and why it does not.* `CurvePeriodApproximation.irrationality_exponent` (Lean statement) says every irrational real in the field generated by iterated integrals on curves with algebraic endpoints has irrationality exponent 2. On my reading log 3/log 2 lies in that field (membership not checked in Lean). That yields Λ ≥ K^{−1−ε} for K ≥ K₀(ε) and so m < K^{2+ε}, a large improvement on K·L^{13.3}. But the statement is asymptotic with no K₀, so it constrains only cycles longer than an unknown bound and excludes nothing. The p-adic statements (`PadicLogarithms.logarithmMeasure`) are likewise existential in their constants, and the cycle inequality is archimedean.
5. *Track C contains no statement about cycles of T to improve.* "Cycle" occurs three times: the Finding 3 table of computed cycles of the neighbouring maps 3n−1, 3n+5, 5n+1, 7n+1 (a discrimination battery); "a pair or cycle with exponent difference divisible by 6" under Finding 5; and LU-C-C2's "cycle of such pairs" in `CONJECTURES.md`. The last two are cycles of derivations in the rewriting system 𝒯. The programme concerns which classes of termination orders cannot orient 𝒯, and it is parked (X0021).
6. A further reason it cannot enter Track C as an ingredient: the linear form L·log 2 − K·log 3 is the same for 3n−1 and 3n+5, which have nontrivial cycles. A bound on it alone fails requirement Q2 (Finding 3).

### Touchpoint 3 — family 244 (Partition Principle without Choice) against I-3

**Verdict (c), no transfer. The supervisor's "shared machinery at far weaker strength" is right as a description and gives nothing usable.**

- I-3 text: "Is 'there is a Reinhardt cardinal' (a nontrivial j: V → V) consistent with ZF?" Residual in the status note: "the actual embedding-extension and common-tail/coherence supplier, preservation of the required well-foundedness and definable witnesses, and the full ZF consistency question." The recorded work analyses the gap in McCallum's withdrawn inconsistency argument. No step in it is a symmetric-system construction, so there is no slot for a lemma from 244.
- Family 244 builds a symmetric extension of a countable transitive ZFC model (the Lean construction uses a ground with an inaccessible) satisfying PP + Choice for ordinal-indexed families + ¬AC, with no new countable sequences of ground elements. A Reinhardt cardinal has consistency strength above every known ZFC large cardinal (recalled from Goldberg's work, not rechecked), so no symmetric extension of that kind bears on it. The model also keeps a strong well-ordered choice principle, the kind of hypothesis the Kunen-style arguments use; this is an expectation, not something I checked.

## 4. Other families checked against Lineages and Unity

- **No openai/math family, old or new, concerns Laver tables, left-distributive algebras, ordinal analysis or Collatz** (grep of the old `INDEX.md` and the new `CONTENTS.md`).
- **Logic section, families 240–245** (all present since September, none previously compared with Lineages; `VAULT-CONNECTIONS.md` has no Lineages link and Lineages does not cite the repository):
  - 240 Shelah eventual categoricity for AECs — (c): III-1/III-2 concern maximal-model spectra and amalgamation in L^Q logics, and III-2 is already answered; Lineages has no categoricity entry.
  - 241 Rigidity of the Turing degrees — (c): I-6 is about orbits in the lattice of c.e. sets, a different structure; III-7 is already answered.
  - 242 Single-fold Diophantine representations — (c): no Lineages entry on Diophantine representation.
  - 243 Choiceless polynomial time — (c): finite model theory; no entry.
  - 244 — touchpoint 3.
  - 245 Weak ⇒ strong normalization for pure type systems — (c): II-5 asks for a termination ordering on Gödel's T of Bachmann–Howard height, not a normalization implication.
- **378 (ETH false)** against LU-C-C1 / C-Q3 (resolution size of DESC_k) — (c): a faster #SAT algorithm is not a resolution refutation, and its exponent n/√log n in the number of CNF variables is far above the sieve's 2^{0.95k}.
- **379–381, 384** — (c): no matching entry.

## 5. Leads outside the brief (owner's question catalogue, not Lineages or Unity)

The vault query found catalogue questions whose recorded status is "Schanuel-conditional". These are candidate answers of kind (a), **not verified by me**, and I edited nothing:

- **Q988** (`open-problems-catalog/problems/mathematics/logic-foundations-set-theory-part-1.md`): "Does satisfiability remain decidable after adjoining real exp(t)=e^t to L_poly?" Lemma that would plug in: *Th(ℝ, <, +, ·, exp) is decidable* (382 manuscript corollary; not in Lean). The reduction to an existential sentence over atom probabilities is my reading and needs checking.
- **Q603** (`…/computer_science_ai/theory-of-computation-algorithms-part-1.md`): big-O for weighted automata on bounded languages, "Known decidability assumes Schanuel's conjecture". Lemma: complex Schanuel (382; Lean statement shipped). Check whether the conditional theorem covers arbitrary ambiguity.
- The catalogue's statement file quotes "algebraic independence of e and π" as open (Aslanyan thesis); 382 ships it as a Lean statement (`AlgebraicIndependenceEPi.lean`).
- **Q2417** (Zilber's intersections-with-tori conjecture): 383's Zilber–Pink paper is for mixed Shimura varieties; whether (ℂ*)^n is in scope was not checked. Lead only.

## 6. Build status, failures, leftovers

- Lean: nothing built, no modules of mine. No axioms to report.
- The first compound shell command after the clone was refused by the allow-list; I switched to single commands and the file tools. Nothing was lost.
- The new checkout is 4.2 GB and 223,487 files, a nested Git repository under `updates/2026-12-12/upstream`. Left in place for the parent to track or ignore.
- Not done, by the brief: no import, no change to the mirror's other files, no edits to logic-lineages or logic-unity, no proofs. Scope documents 379–381 were not read.
- Quoted from memory and to be checked before reuse: Rhin's constants, the Mayer and Wilkie attributions, the Goldberg strength remark.

## 7. Single next step

Parent: run the mirror's standard import at `0a7d702b`, then file claim records for Q988 and Q603 as candidate answers conditional on family 382. Nothing in Lineages (I-3, I-5, III-6) or Track C needs to change.
