# Track B — finite reflection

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

## Requirements on a candidate rank

- **R1. Monotone** under polynomial simulation.
- **R2. Jump.** Strictly raised by some operator J with a logical meaning, and J must not
  be P ↦ P + RFN(P) above Frege (Finding 1).
- **R3. Calibrated below Frege.** Returns the known order Res < Res(2), and the
  bounded-depth Frege hierarchy.
- **R4. Not natural.** Not a constructive, large property of truth tables; it should
  depend on the proof system and on global coherence of the formula.
- **R5. Says why.** The Paper 19 lesson: a rank that is just "least size of a proof" under
  another name is a reduction, not leverage.
- **R6. A soundness class.** In the infinite case descending chains exist for consistency
  (Π₁-reflection) and disappear for Π¹₁-reflection. A finite rank needs the finite
  counterpart of "Π¹₁-sound". This is question B-Q1 and may be the real content.

## Candidates

- **D1. Reflection ladder.** ρ(F) = least k such that F has short refutations in J^k(Res),
  with J(P) = P + RFN(P). Meets R1–R3 by construction below Frege; collapses above it.
  Useful as the calibration scaffold, not as the answer.
- **D2. Definitional rank.** The number, or nesting depth, of extension definitions a
  short refutation needs. This is "definition invention" made a quantity; it is where EF
  differs from resolution. Unknown whether it is natural; unknown how to bound it below.
- **D3. Self-certification gap.** g_P(F) = (least size of a P-proof that F has no P-proof
  shorter than its shortest one) / (that shortest size). Exponential for resolution by
  Garlík; conjecturally large for every P. Meets R4 and R5; R1 is unclear.

## Next steps

1. **Read** Garlík 2019 and Atserias–Bonet 2004 in full; replace the second-hand
   statements above; get the exact encodings.
2. **D1 calibration**: where does Res(k) sit on the ladder — is RFN(Res(k)) short in
   Res(k+1), and hard in Res(k)? (Literature first: Garlík's later work on Res(k).)
3. **B-Q1**: write the Pakhomov–Walsh no-descent argument with every use of Π¹₁-soundness
   marked, and ask what each use becomes at finite scale.
4. **D2 pilot**: least number of extension variables for small pigeonhole instances
   against least resolution length, with the encoder from round 1.
5. Compare B-C1 with the Reinhardt–Alexander proof in `logic-lineages` step by step.

## What would end the track

If B-Q1 has no finite counterpart (every candidate soundness class admits descending
chains for trivial reasons) then "finite reflection rank" is the wrong shape of object and
the track should say so and stop at the dictionary.
