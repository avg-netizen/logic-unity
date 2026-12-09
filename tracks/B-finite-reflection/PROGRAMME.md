# Track B — finite reflection

> **Status after round 2 (2026-12-09): the reflection-rank line is parked.** The kill-test
> LU-B-Q1 was run ([notes/B-R02.md](notes/B-R02.md)). A finite counterpart of
> Pakhomov–Walsh's theorem exists (Theorem F) but only for Σ₁-reflection, where it is the
> classical analysis at bounded proof length; for coNP statements the proof breaks at one
> step and is not repaired by assuming Pudlák's conjecture. What stays live is candidate
> D3 and bridge B2 (worked under Track C). The text below is kept as the record of the
> programme, with the round-2 findings added.

## The problem

In the infinite setting the lineage has a working measure of how much a theory can say
about itself: reflection rank, which for sound theories equals the proof-theoretic ordinal
(Pakhomov–Walsh). Proof complexity has the same questions at finite scale and no such
measure. The Paper 19 postmortem shows what happens without one: a reduction, then 167
rounds of special cases.

The decision this track serves: is there a quantity defined on proof systems (or on
tautologies relative to a proof system) that behaves like a rank — monotone under
simulation, strictly raised by a "jump", computable where separations are already known —
and that is not a natural property in the Razborov–Rudich sense? Round 1 sets up the
dictionary, finds where such a rank can and cannot be non-trivial, and measures the
phenomenon at toy scale.

This is not a continuation of `paper19-complexity`. No tractable classes, no consumers.

## The dictionary

| Infinite | Finite | Status of the finite side |
|---|---|---|
| T does not prove Con(T) | T proves the finite consistency statements Con_T(n) with proofs of size polynomial in n, but not much shorter | Pudlák (LITERATURE memory) |
| T does not prove Con(T + Con(T)) | T has no polynomial-size proofs of Con_{T+Con(T)}(n) | Pudlák's conjecture; open |
| No theory proves all true Π₁ sentences | No proof system is optimal: for every S there is T whose finite consistency S cannot prove shortly | conjecture CON^N of Krajíček–Pudlák; implies NP ≠ coNP; open (LITERATURE read: abstracts) |
| Reflection RFN(T) is strictly stronger than T | Depends on the regime — see below | — |
| Reflection rank = proof-theoretic ordinal | **nothing** | the target |
| Paris–Harrington, Goodstein: natural true unprovable statements | candidate hard tautologies: proof-complexity generators, circuit lower-bound formulas | Krajíček, Razborov, Pich–Santhanam (LITERATURE read: abstract) |
| Reinhardt–Alexander: no knower has known factivity and its exact code | natural proofs; and "no system cheaply proves its own lower bounds" | see "The finite dichotomy" |

## Finding 1: finite reflection has two regimes

Write RFN(P) for the propositional reflection principle of a proof system P ("if π is a
P-refutation of F then F is unsatisfiable", as a family of formulas).

- **Weak regime.** Resolution has no short refutations of the negation of its own
  reflection principle: Garlík 2019 gives exponential lower bounds (LITERATURE read:
  abstract and summary). Res(2) does have polynomial-size ones (Atserias–Bonet 2004, as
  cited by Garlík; LITERATURE read at second hand). So here the jump P ↦ P + RFN(P) is
  strict, and RFN(Res) *separates* Res from Res(2) exponentially.
- **Strong regime.** Frege and Extended Frege prove their own reflection principles in
  polynomial size (Cook 1975; Buss 1991 — LITERATURE memory). The jump is trivial. What
  remains hard for a strong system is the finite consistency of *stronger theories* and
  lower-bound statements about itself, which is where every open question sits.

Consequence for the search: a finite reflection rank can be calibrated only in the weak
regime, where separations are theorems, and must then be extended across the collapse at
Frege. A definition that is non-trivial only above Frege cannot be tested; one that is
non-trivial only below it says nothing about P vs NP. This is the track's version of S5
in logic-lineages ("first do it for R₁, where everything should come out at ε₀").

## Finding 2: the finite Gödel sentence is a lower-bound statement

In the infinite case the unprovable sentence is "there is no T-proof of 0 = 1". The
faithful finite analogue is not RFN but REF: "F has no P-refutation of size s". For
resolution this is a theorem: for every unsatisfiable F, resolution needs exponential size
to refute a statement that F has a resolution refutation (Garlík 2019; exact parameters
and encoding in the paper, not yet read here). Atserias–Müller's NP-hardness of automating
resolution rests on a lower bound of this kind for a relativized encoding; Garlík settled
the plain one. In that encoding resolution cannot cheaply certify any of its own lower
bounds.

Round 1 measures this at toy scale ([notes/B-R01.md](notes/B-R01.md)): for small
unsatisfiable F with least refutation length L, the cost to a resolution-based solver of
certifying "no refutation with s lines" multiplies by roughly 3–10 for each added line,
while F itself is refuted almost for free. EXECUTED, pilot only.

## The finite dichotomy (SPECULATION, with the gaps named)

The assessment called the natural-proofs barrier "a finite Reinhardt–Alexander theorem".
Held to the hypotheses, the correspondence is looser than that:

| Reinhardt–Alexander | Natural proofs | Fit |
|---|---|---|
| the knower is truthful | the property is *useful*: whatever has it really is hard | good |
| it knows its own factivity | the lower-bound argument is formalizable where it applies | loose |
| it knows its exact code | the property is *constructive*: decidable by the class it speaks about | good — the certifier is inside what it certifies against |
| — | *largeness* | no counterpart |
| each alone is consistent (Carlson) | each two of three are attainable | parallel in form only |

A tighter candidate comes from Finding 2. In the strong regime "known factivity" is cheap
(EF proves RFN(EF)), so a finite dichotomy has to pair cheap self-soundness with something
else, and the natural second term is knowledge of one's own *limits*:

> **B-C1 (conjecture schema).** No proof system P that has short proofs of its own
> reflection principle has short proofs of all true statements "F has no P-proof of size
> s".

For resolution the second half fails already and the first half fails too, so the schema
only has content from Frege upward, where it is a form of "proof-size lower bounds for P
are hard for P" and is close to the Pich–Santhanam line and to non-automatability. It is
registered so that it can be compared with the Reinhardt–Alexander proof, not because it
is new.

## Finding 3 (round 2): where a finite rank exists and where it does not

Pakhomov–Walsh's no-descent proof uses soundness once: the top theory must be consistent
with the true statement that the tail of the sequence still descends. The class of that
statement fixes the soundness needed.

| Sequences | "the tail descends" is | Soundness needed | Result |
|---|---|---|---|
| sets of theories | Σ¹₁ | Π¹₁ | Pakhomov–Walsh 3.2 |
| r.e., proofs of any length | Π₂ | Π₃ | 3.4; false one level down (3.8) |
| r.e., descent provable in the base | — | consistency | 3.5; finite form: Theorem F′ |
| r.e., proofs of bounded length | Π₁ | Σ₁ | **Theorem F** |

- **Theorem F** (PROVED). With J(S) = S + RFN_Σ₁(S): no recursive sequence of r.e.
  extensions of EA, Σ₁-sound at the top, in which each theory has polynomial-length (or
  elementary-length) proofs of the finite Σ₁-reflection statements of J of the next.
  Constant sequence: a finite second incompleteness theorem for the Σ₁ jump.
- **The coNP regime.** For K(S) = S + Con(S) and short proofs of Con_K(S)(n), the same
  proof delivers only *consistency* of the lower theory, and consistency does not absorb a
  true Π₁ statement. Strengthening the jump gives Theorem F (no coNP content); making
  descent provable gives Theorem F′ (already covered by the infinite theorem); assuming
  Pudlák's conjecture does not help.

So requirement R6 below has an answer — the soundness class is Σ₁-soundness — and the
answer shows the rank lives where truth is carried by witnesses. A coNP statement has
none.

## Requirements on a candidate rank

(Kept for the record. R6 is answered by Finding 3; R2 and R3 cannot be met in the coNP
regime by the Pakhomov–Walsh route.)

- **R1. Monotone** under polynomial simulation.
- **R2. Jump.** Strictly raised by some operator J with a logical meaning, and J must not
  be P ↦ P + RFN(P) above Frege (Finding 1).
- **R3. Calibrated below Frege.** Returns the known order Res < Res(2), and the
  bounded-depth Frege hierarchy.
- **R4. Not natural.** Not a constructive, large property of truth tables; it should
  depend on the proof system and on global coherence of the formula.
- **R5. Says why.** The Paper 19 lesson: a rank that is just "least size of a proof" under
  another name is a reduction, not leverage.
- **R6. A soundness class.** Answered: Σ₁-soundness, with the Σ₁-reflection jump.

## Candidates

- **D1. Reflection ladder.** PARKED (round 2). Below Frege it remains a correct
  description of known separations; it is not a route to a rank above.
- **D2. Definitional rank.** Not pursued. No test was found that would distinguish it from
  proof size.
- **D3. Self-certification gap.** LIVE. g_P(F) = (least size of a P-proof that F has no
  P-proof shorter than its shortest one) / (that shortest size). A statement about one
  system, needing no order between systems; exponential for resolution by Garlík. Its
  next test is on a concrete family: the bounded Collatz tautologies (bridge B2).

## Next steps

1. **Bridge B2 / LU-C-Q3** (under Track C): done in C-R03 — plain CNF, checked proofs,
   the sieve verified as a refutation; conjecture LU-C-C1. Next on this family: D3 itself,
   the cost of certifying "DESC(k, J) has no refutation of size s".
2. **LU-B-Q2** (recorded, not scheduled): the surviving regime at polynomial scale is
   total search problems. Is there a reflection order on TFNP classes, well-founded by the
   argument of Theorem F with bounded-arithmetic witnessing in place of Σ₁-soundness?
3. Reading still owed if D3 is taken further: Garlík 2019 and Atserias–Bonet 2004 in full.

## What would reopen the rank line

A proof that short proofs of Con_K(S)(n) in T yield more than the consistency of K(S) —
some finite form of soundness for S that T's proofs transmit. Or a different jump on
proof systems for which "descends" is a statement the lower system can itself prove.
