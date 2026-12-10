# logic-unity

Private. Opened 2026-12-09.

**The problem.** `projects/inverse/logic-lineages` has closed 24 of its 70 recorded
problems, mostly one at a time, while its six programme-defining questions and its
unifying directions (S1–S6) have not moved. An outside assessment (2026-12-09, quoted in
[CHARTER.md](CHARTER.md)) put the diagnosis as *calculator without a calculus*: many exact
answers, no new definition that makes a family of them fall out together. The Paper 19
P-vs-NP programme is the worked example: 170 rounds of verified special cases after the
one structural idea had stopped doing any work.

**What this repo is for.** Three definition-hunting tracks. Each one looks for a single
object or invariant that would turn a pile of separate hard calculations into
consequences, and each keeps a running list of what any such object must reproduce and
what is already known to kill candidates.

| Track | The object sought | Where it stands |
|---|---|---|
| [A — reflection algebra](tracks/A-reflection-algebra/PROGRAMME.md) | One algebraic/categorical notion of self-similarity with Laver tables, patterns of resemblance, dilators and idempotent ultrafilters as instances | A schema (structures whose own structure maps are morphisms of themselves), a calibration target with a known gap (Laver's `F`: above ε₀, below I3). Round 2: "embedding shelves" are Dougherty–Jech embedding algebras; no cheap version exists at any ordinal height (Theorem H); the two sides keep their strength in different places (order type vs growth). Round 3: they meet at ε₀ — Qi's notations for his lower bound on `F` are Carlson's order-1 patterns (Theorem D), with reflection on one side matching application on the other. Round 4: that lower bound needs no large cardinal — "A_∞ is free" alone implies it (Theorem Q), so PA does not prove freeness. Round 5: Qi's full pattern calculus implemented and checked against every printed pattern; the patterns do go beyond order 1 (one of them carries ε₀); how far is open and cannot be found by running the recursion. Round 6: the missing ordinal assignment is Qi's rank (his §4); he announces rank ψ(Ω_ω) for one pattern — the ordinal of Π¹₁-CA₀ and of Carlson's R₂ core — so the two calculi agree at level one by proof and at level two by announcement. Round 7: the rows that go beyond level one act as operators on notations (Proposition S), and ε₀ appears as the limit of iterating "deepen". Round 8: that value is proved — r(p_ep) = ε₀ — via a rewriting system on node rows and continuation rows and a replacement theorem; the boundary of level one inside the calculus is one nesting condition. Round 9: ranks above ε₀ — a continuation row with limit rows over it iterates t ↦ t + ω^t, and such patterns have exactly the ranks below φ(2,0) (Theorem J); ε₀ and φ(2,0) are also the first two landmarks of Σ₂-elementarity on the reflection side (Wilken). Round 10: LIN, Theorem O and the ordinal part of Theorem E are proved in Lean 4 (`lean/`); three supplied Lean targets were vacuous or trivially met and are recorded as such. Round 11: Theorem J, Theorem E (p_ep has rank ε₀) and the bound φ(2,0) for unit forests are proved in Lean; a row naming an inner continuation row is the first candidate for crossing φ(2,0). Round 12: the level-one bridge is one Lean theorem joining Qi's rank recursion with the verified theory of pure R₁ — rank γ on one side, least extent σ + P(γ) on the other, for every ordered forest. Round 13: Theorem J is complete in Lean (ranks of unit forests = ordinals below φ(2,0)); five-entry rows of step 2 are "transfer rows" with an explicit rule, and the round-11 candidate for φ(2,0) is withdrawn Round 14: an explicit eight-row pattern of rank φ(2,0) (p_ep plus a "generator row" and a limit row); the six-entry rows of step 2 in Qi's patterns have a rule, with a replacement theorem (hand proof, 8,196 cases checked) and the supremum kernel-checked in Lean Round 15: the operation behind φ(2,0) is, on values, "next fixed point of ε" (φ(2,β) ↦ φ(2,β+1)), an instance of a kernel-checked ladder lemma (hierarchy over a step = f(β+ω^c); diagonal = next Veblen function); conjecture: rows of step n ↔ φ(n,·), bound φ(ω,0) Round 16: the level-two valuation is a Lean definition with a fourth constructor; its values are exactly the ordinals below φ(3,0) (kernel-checked); the remaining conjecture is that Qi's rank equals it Round 17: that conjecture passes every computable test on all 73,914 small patterns with a generator row (operations stay in the class; successor +1; transient steps preserve the value; fundamental sequences increase below it) and equals the proved rank on the 8,196 where one is proved Round 18: the relocated base in its simplest case — k roots followed by a continuation row with critical point at the base turns the roots into transfer rows of a new unit; ranks ω^ω, ε₀ (a five-row pattern), φ(2,0) (a six-row pattern) for k = 1, 2, 3; replacement theorem for transfer rows checked on 31,922 sequences |
| [B — finite reflection](tracks/B-finite-reflection/PROGRAMME.md) | A resource-calibrated analogue of reflection rank for proof systems: why checking is cheap and refuting is dear | A dictionary infinite ↔ finite, the observation that finite reflection has two regimes, and a measured miniature of "a system cannot cheaply certify its own lower bounds". Round 2 (kill-test): a finite Pakhomov–Walsh theorem holds for Σ₁-reflection (Theorem F) and the proof breaks at one step for coNP statements; **the rank line is parked**, the rest continues through the bounded-Collatz bridge |
| [C — Collatz](tracks/C-collatz/PROGRAMME.md) | A well-founded invariant coupling the 2-adic, 3-adic and real sizes of `n`, or a proof that none of a given kind exists | Two no-go lemmas for natural invariant classes, a discrimination battery (3n+1 against 3n−1, 5n+1), and a correction: Goodstein-style independence is not available for 3n+1 itself. Round 2: in the Yolcu–Aaronson–Heule rewriting system, no potential that only counts digits can work at any ordinal height or dimension (Theorem P), and dimension one is impossible (Theorem L); dimension two is the first open case. Round 3: on a plain CNF with checked proofs, resolution-style refutations of the bounded Collatz statement track the residue sieve (about 10 conflicts per survivor, k up to 20), and the sieve is itself a refutation; that nothing shorter exists is conjecture LU-C-C1. Round 4: the conjecture survives two solvers to k = 22; survivor orbits do not merge; and counting cases is the wrong model — a few cubes cover everything, but closing one costs more than the whole sieve. Round 5: polynomially bounded (unitriangular) interpretations of the rewriting system are impossible in every dimension (Theorem U). Round 6: the wider polynomially bounded class (triangular, diagonal 0 or 1) is impossible in dimension ≤ 8, certified by Collatz orbits that return to the same string with a longer block (Theorem K). Round 7: the same certificates work without any assumption on the matrices — the system is self-embedding (Theorem S), and no natural matrix interpretation of dimension ≤ 3 exists (Theorem N). Round 8: the certificate, Theorems S, U, P and natural dimension 2 are proved in Lean 4 (`lean/`); the first Lean statement of Theorem P was false and is corrected; real dimension 2 is open. Round 9: real entries — in every dimension a strict rule needs f, 1 and one of 0, 2 to contract somewhere and both markers to use intermediate states (Lean); what is left of real dimension 2 is "a power of the size with discounted corrections". Round 10: real dimension 2 is closed (`Target_Dim2General`, Lean) — the segment 5 → 8 forces that appending 2s cannot lower the potential, and 27 reaches 251 Round 11: Theorem N for dimension 3 is kernel-checked in Lean; two conditions at the ends of a string (inserting 2 before ▷, or f and t after ◁, without loss) exclude an interpretation in every dimension over the reals |
| [D — equational reflection](tracks/D-equational-reflection/PROGRAMME.md) | (added by the user, 2026-12-09) Which equational laws besides left self-distributivity produce reflection-like growth; knowing machines indexed by the algebra | Round 1: on one-generator seeded tables, right self-distributivity leaves the single table a·b = a+1, two-sided is impossible, medial with identity is addition, and a single property ("flat": left translation commutes with successor) holds in all neighbouring classes and in no left self-distributive table — all kernel-checked. One supplied target was mis-normalized and is corrected Round 2: the supplied knowledge frame is unconstrained and its naive strengthenings are degenerate; under elementarity the left law is the coherence condition; on every finite seeded left self-distributive table a relation invariant under all applications is constant (one row is constant), while addition and — by the literature — the free algebra keep equality invariant Round 3: stratified invariance (invariance under applications that fix the sentence) is exactly invariance under adding the level — the residue tower mod 2^k, the same for the Laver table and for addition; it does not reproduce ≤₁. Proposed: D-II closed by three constraints Round 4: ternary left self-distributivity is the left law on pairs and the automorphism-twisted law is the left law for a·σ(b) (kernel-checked); a translation twist leaves no seeded table at N = 2, 4, 8. **Track closed**: both halves of its ending condition are met |

Nothing here is claimed as a result about P vs NP or Collatz. Round 1 produced
constraints, test batteries and small exact computations.

## Layout

- [CHARTER.md](CHARTER.md) — aim, the working rule that keeps this from becoming another
  ticket queue, status grades, provenance.
- [CONJECTURES.md](CONJECTURES.md) — register of conjectures, questions and refutations.
- [BRIDGES.md](BRIDGES.md) — links between tracks.
- [WORKLOG.md](WORKLOG.md) — dated record.
- `tracks/<track>/PROGRAMME.md` — target, requirements, candidates, next steps.
- `tracks/<track>/notes/` — round notes with results.
- `tracks/<track>/code/`, `results/` — executable experiments and their outputs.
- `sources/` — extracted text of papers read in full (kept for checking quotations).
- `supervisor/` — continuation brief and per-round `PROGRESS.json`.
- `lanes/briefs/` — draft briefs for long-running collaborator lanes (none launched).
- `tests/` — `pytest tests` re-checks the small facts the notes rely on.

## Reproduce

```
source ~/.local/share/python-env/bin/activate
./run_all.sh          # regenerates tracks/*/results (B takes a few minutes; needs cadical)
pytest -q tests
```

## Relation to other repos

Reads from, and never writes to: `projects/inverse/logic-lineages` (problem register,
lane results, collected papers), `projects/inverse/paper19-complexity` (postmortem),
`projects/thesis-catalog/research/millennium-lanes/B15-pnp` (paused). Results inherited
from those are marked INHERITED with a path.
