# Track D — equational reflection & algebraic introspection

Opened 2026-12-09 at the user's request to house the two genuinely new research directions
revealed by Bridge B5 ("reflection = application") and Bridge B3 ("height vs. cost") that
are **not** encompassed by Tracks A, B, or C.

## Scope boundary (no overlap with A, B, C)

- **Track A** calibrates the specific Laver/Qi calculus against Carlson–Wilken $R_1, R_2, \dots$.
- **Track B** (rank line parked) and **Track C** handle finite proof complexity and Collatz
  matrix interpretations.
- **Track D** asks two questions strictly outside A, B, and C:
  1. **D-I — Equational ordinal analysis (beyond LD).** Why does one equational law—left
     self-distributivity $a * (b * c) = (a * b) * (a * c)$—internally compile transfinite
     reflection ordinals ($\varepsilon_0, \varphi(2,0), \dots$) out of a height-$\omega$
     finite-quotient tower, whereas associativity does not? Which *other* equational laws
     (two-sided LD, medial/entropic, twisted/non-dyadic LD, $k$-ary self-distributivity,
     self-applicative combinatory laws) have non-trivial **equational reflection strength**,
     and what algebraic criterion separates flat varieties from ordinal-generating ones?
  2. **D-II — Algebraic introspection (equational knowing machines).** Carlson invented
     $\le_1$ in 1983 to prove Reinhardt's Strong Mechanistic Thesis ($K_\alpha \varphi \leftrightarrow K_\beta \varphi$
     for $\alpha \le_1 \beta$). Now that `bridge_level1_semantic` (Track A, Lean 4) proves
     LD application *is* $\le_1$ up to $\varepsilon_0$, can stratified epistemic arithmetic
     and multi-agent knowing machines (`logic-lineages` `I-4`, `S1`, `S2`) be formulated
     directly over an equational reflection algebra—and what new consistent epistemic
     configurations (or unified impossibility theorems for Reinhardt's two parallel walls:
     $j: V \to V$ + AC vs. known factivity + exact code) emerge when you move from
     canonical forests ($<\varepsilon_0$) to unit forests ($<\varphi(2,0)$)?

## Constraints & starter facts

- **D-C1 (`associative_cyclic_table_is_add`, PROVED in Lean, `LogicUnity.TrackD.Targets`).**
  An associative table on $\{1, \dots, N\}$ with $a * 1 \equiv a + 1 \pmod N$ is forced to
  be addition mod $N$: every row has period $N$, with zero super-linear growth.
- **D-C2 (`no_idempotent_cyclic_table`, PROVED in Lean).** Idempotence ($a*a = a$) is
  incompatible with the successor seed $a*1 = a+1$ for $N \ge 2$ (racks/quandles need a
  different seed than Laver tables).
- **Inherited from `logic-lineages` (`I-1`, `I-4`, `II-11`, `S1`, `S2`):** Read-only source
  baseline for:
  - **`I-1` finite-arity threshold** (`projects/inverse/logic-lineages/claude-thread/ROUNDS-2026-11-17/A/R10-I-1.md`, reviewed in `notes/opus-wind-down-review-2026-11-18.md`): arity 2 fails to reconstruct an elementary embedding even with full projection, whereas **arity 3** is the sharp minimum threshold (composition/pairing). Direct signpost for ternary vs. binary laws in D-I/D-II.
  - **Knowing-machine profiles (`I-4`, `II-11`, `S1`, `S2`):** 18 of 32 standard profiles realized; no recursive descending chains; Alexander's 3-1-3 Lean package.

## Candidate definitions & questions

- **LU-D-Q1 (Equational reflection boundary — kill-test for D-I).** Classify cyclic/seeded
  finite quotient towers for neighboring equational varieties:
  - *Two-sided self-distributivity* (both left and right SD);
  - *Medial / entropic law* $(a*b)*(c*d) = (a*c)*(b*d)$;
  - *Twisted / near-LD laws* and *non-dyadic Laver-table laws* (connecting to `III-25`);
  - *$k$-ary self-distributivity* ($f(a, f(b_1, \dots)) = f(f(a, b_1), \dots)$).
  Which collapse to flat/periodic behavior, which reduce to binary LD, and does any
  genuinely distinct equational law produce fast-growing reflection towers?
- **LU-D-D1 (Equational reflection strength).** Given a finite-quotient seeded variety
  $\mathcal{V}$, define its *reflection strength* via the proof-theoretic ordinal of
  "its canonical quotient periods are unbounded" (or the highest Carlson/unit-forest
  hierarchy internally realizable in its free algebra). Calibration: Associative = $0$/flat;
  Binary LD $\ge \varepsilon_0$ (proved, Theorem Q) and $\ge \varphi(2,0)$ structurally
  (Theorem J), conjecturally $\ge \psi(\Omega_\omega)$.
- **LU-D-Q2 (Algebraic knowing machines — kill-test for D-II).** Formulate an
  LD-/forest-indexed modal arithmetic (`K_a φ ↔ K_b φ` along the algebraic copying order)
  in Lean 4. Does Carlson's consistency proof for EA + SMT run directly over canonical
  forests / LD terms, and does upgrading to **unit forests** (Theorem J, up to $\varphi(2,0)$)
  yield a cleaner consistency proof for a stronger epistemic configuration (e.g., SMT +
  cross-agent code knowledge or `S1` from `logic-lineages`)?
- **LU-D-Q3 (Unified Reinhardt wall).** Is there a single abstract Lean theorem over a
  reflexive/self-applicative structure whose specializations yield both a finite/algebraic
  shadow of Kunen's obstruction (no total self-embedding respecting a choice/selector) and
  the Reinhardt–Alexander epistemic dichotomy (no truthful knower knowing both factivity
  and its exact code)?

## Next steps (Lean-anchored, quick Python checks only)

1. **D-I first kill-test (`LU-D-Q1`):** Check two-sided LD, medial, and ternary SD on
   seeded tables (`a * 1 = a + 1`) — prove collapse or exact structure universally in
   `lean/LogicUnity/TrackD/`.
2. **D-II first kill-test (`LU-D-Q2`):** Read Carlson 2000 (*Knowledge, machines, and the
   consistency of Reinhardt's SMT*, in `logic-lineages/timothy-j-carlson/text/`) against
   `LogicUnity.TrackA.BridgeLevel1` and test whether the collapsing axioms lift cleanly from
   `R₁` forests to `UnitForest` (Theorem J).
3. **D-Q3:** Draft a candidate abstract "total self-description obstruction" in
   `lean/LogicUnity/TrackD/` and test whether both Reinhardt walls instantiate it without
   degenerating into a vacuous diagonal lemma.

## Status after D-R01 (2026-12-09)

[notes/D-R01.md](notes/D-R01.md). Kernel-checked in `lean/LogicUnity/TrackD/ProofsSeeded.lean`:

- **LU-D-K1**: a right self-distributive seeded table is a * b = a + 1; no two-sided
  self-distributive seeded table for N ≥ 2 (no identity hypothesis needed).
- **LU-D-K2**: medial + right identity ⇒ addition (`Target_Medial_Flat` proved); medial
  alone ⇒ determined by column 0.
- **LU-D-D2**: flatness ((a+1) * b = a * b + 1). Flat: the right, associative-with-identity
  and medial-with-identity classes. Never flat: left self-distributive seeded tables.
- `Target_TwoSidedLD_Impossible` is proved but was mis-normalized: a * 0 = a excludes the
  Laver tables (they have a * 0 = 0) and by itself contradicts the left law.

Next for D-I: k-ary and twisted left self-distributivity; two generators. D-II not begun.

## Status after D-R02 (2026-12-09)

[notes/D-R02.md](notes/D-R02.md). Kernel-checked in `lean/LogicUnity/TrackD/ProofsFrames.lean`:

- `AlgebraicEpistemicFrame` constrains nothing; index collapse along application without
  a condition on the sentence is degenerate on every seeded table (**LU-D-K4**).
- **LU-D-D3**: elementary frames, K_{a*b}(a·φ) ↔ K_b φ; with a coherent action the two
  sides of the left law know the same sentences — the law is the coherence condition.
- **LU-D-K5** (the finite wall): in a seeded left self-distributive table row 0 is the
  identity and row −1 is constant; every relation invariant under all left translations
  is constant; no left cancellation for N ≥ 2. Where left translations are injective
  (addition) equality is invariant.

Next: the stratified self-frame on Laver tables against `bridge_level1`; D-I laws with
three operations along the dyadic tower; the epistemic half of LU-D-Q3.

## Status after D-R03 (2026-12-09)

[notes/D-R03.md](notes/D-R03.md). Kernel-checked in `lean/LogicUnity/TrackD/ProofsStratified.lean`:

- **LU-D-K6**: on a seeded left self-distributive table, a predicate invariant under
  application of all elements of a level A is invariant under adding them
  (`strat_additive`); with the elements of A acting trivially modulo A the converse holds
  (`additive_strat`); on the flat table the two notions coincide (`flat_strat_iff`). On
  the Laver tables the multiples of 2^k satisfy both hypotheses (`dyadic_level_ideal`,
  `dyadic_level_fix`, upstream language).
- Answer to LU-D-Q5: stratified knowledge = residue mod 2^k, the same for the Laver table
  and for addition; it does not reproduce ≤₁.

Verdict proposed for D-II (to be decided by the supervisor): closed by LU-D-K4, K5, K6
for single-element indices; the one positive statement is `ElementaryFrame` with the left
law as coherence condition. Remaining on the track: D-I (ternary / twisted laws).

## Status after D-R04 (2026-12-09): TRACK CLOSED

[notes/D-R04.md](notes/D-R04.md).

- **D-II closed** (supervisor's decision, steering note of 22:33): constraints LU-D-K4,
  K5, K6; positive statement `ElementaryFrame` + `elementary_ld_agree`.
- **D-I closed**: LU-D-K1, K2, D2 and **LU-D-K7** — ternary left self-distributivity is
  the left law on pairs (`ternary_iff_pairs`); the twisted law for an automorphism is the
  left law for a * σ(b) (`twisted_iff_ld`); a translation twist leaves no seeded table at
  N = 2, 4, 8 (executed).
- The ending condition below is met on both halves. Residual questions are listed in
  D-R04 §3 and in `CONJECTURES.md`; no further rounds are planned here.

## What would end the track

If every neighboring equational variety either collapses to flat periodicity or reduces
trivially to binary LD (so binary LD is a lone curiosity rather than a general equational
phenomenon), **and** algebraic indexing of knowing machines turns out to be merely a
renaming of Carlson's ordinals with no new epistemic theorems or simplifications, record
both negatives as CONSTRAINTS and close Track D cleanly.
