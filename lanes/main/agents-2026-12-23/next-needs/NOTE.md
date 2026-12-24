# What the programme still needs, and what we can do about it

24 December 2026, Claude (Opus 5.6), subagent. Read: `I1-PROGRAMME.md`, `ROADMAP.md`, `ROADMAP-DETAILS.md`, the numbers and names in `BLOCKED-OPUS56.md`, and the notes named below. No new mathematics. "Row n" is a row of the blocked list, "question n" is in `ROADMAP.md`, "Open questions to the user".

**Answer.** Almost every named need is blocked for us or waits for the user. Five are free. Two of them (1 and 2) would add a theorem that the programme asks for; three (3 to 5) are small and mainly clear up what counts. None of the five finishes a level: Mixed also needs rows 11 and 12.

## 1. What is missing

**The twelve components**

| # | Component | Missing | State |
|---|---|---|---|
| 1 | Formalisms across the hierarchy | a calculus that says something about a measure; anything beyond one measure | rows 21, 22; user (question 6) |
| 2 | Embeddings from finite patterns | which maps the patterns determine on arbitrary points; whether least charts survive a completion | rows 12; 2, 8. **Free:** reading the definitions behind the negative half (target 5) |
| 3 | Core, least copies, recursive calculus | least copies for Mixed; closure on E and I; names for all tapes below H | rows 11; 4–6; 1, 7, 9, 10, 13–19 |
| 4 | Well-foundedness | ranks for all valid tapes without a large cardinal hypothesis | shelved by the user |
| 5 | Well-quasi-orders, incompleteness | a relation that respects ranks on all tapes; a reduction from a named proof system | rows 18, 19; **free** (target 2) |
| 6 | Comparison, notations | comparison of all valid tapes below H | rows as for 3. Better running times are free, but nothing uses them |
| 7 | Iteration and comparison | for Mixed, any statement; for several measures, everything | **free** (target 3); user (questions 2, 6) |
| 8 | Calibration | a lower bound for Mixed over RCA₀; an upper bound for the ranks of all tapes | **free** (target 1); the second is not blocked except for row 3, but nobody has an idea |
| 9 | Agreement of hierarchies | invariance of the core on E and I | rows 4–6 |
| 10 | Use in proof theory | a use that needs the calculus; whether the β-calculus on Mixed tapes counts | user (question A below) |
| 11 | Complement to inner models | a link from patterns to the measure or to finer structure | row 22; user (question 6) |
| 12 | One algebra for four families | one construction with maps in both directions; ptykes | row 20; ptykes wait behind the same gate |

**The six requirements for a finished level.** Mixed is the benchmark (decision 2). "Measure" means the best levels on one measure, `clos` and those with moving maps.

| # | Requirement | Mixed | Measure |
|---|---|---|---|
| 1 | Finite calculus, four results | least copies: row 11 | met for `clos` and some levels with maps |
| 2 | Which embeddings are recovered | row 12 | met for the same levels |
| 3 | Comparison under iteration | **free** (target 3) | holds, but only because the patterns see the indices alone |
| 4 | Strength from both sides | upper side: from KT(Σ), in Lean. Lower side: **free** (targets 1, 2) | `clos`: parts provable in RCA₀, nothing weaker tried. Levels with maps: `rep S` in part by hand, otherwise missing; worth doing only if such a level is to count (question 8) |
| 5 | Use in a proof | user (question A) | negative for the present levels (`use-in-proof`); a better level: rows 21, 22 |
| 6 | Decision 7 | no specification of closed structures: **free** in part (target 4) | met for `clos`; for `rep S` user (question 8) |

**Waiting for the user:** questions 1 to 8, and one that is not on the list:

- **Question A. Does the β-calculus on canonical Mixed tapes (A-R2313) meet requirement 5?** Our files disagree. Astra says that it counts (`lanes/astra/R-finite-proof-scope/REPLY.md`). The Mixed page says that it has not been judged, and that any presentation of the same order would serve. By the test in `use-in-proof` (the proof must need the calculus) it would fail. I recommend: it counts for component 10, not for requirement 5.

Of the old questions, 4 (an outside reader for the finite proof) matters most: it is the only thing that the paper proof still lacks.

## 2. Free targets, in order

"Chance" is my guess that the claim is reached, not a measurement.

**1. A lower bound for the order of Mixed, over RCA₀.** Components 8 and 5, requirement 4.
- *Claim:* RCA₀ derives: if no sequence of canonical codes descends, then no sequence of Cantor normal forms below ε₀ descends.
- *Settled by:* the sentence in Lean, as for `kt_cod_prv`; or a named lemma that fails for nonstandard notations. On ℕ it is known that the type of the order is above ε₀ (`eps_lt_type`); in RCA₀ I found nothing.
- *Used by:* target 2, and the Mixed page, where the lower side is now empty.
- *First step:* write a legal source for each notation (`RoadWeakBaseFinNota` has the notations, their order and sums in every model) and compare two of them with the order of sources.
- *Chance:* about 75 %.

**2. From a contradiction in a named proof system to a descending sequence of codes, over RCA₀.** Components 5, 8, 10; the only thing that the roadmap accepts as a basis for an independence claim (which is not part of the target).
- *Claim:* RCA₀ derives: if no sequence of canonical codes descends, a named finite system of arithmetic does not derive the empty sequent.
- *Settled by:* the sentence in Lean; or the step of the reduction that RCA₀ does not carry.
- *Exists:* the reduction outside RCA₀, with explicit steps (`PaUseGentzenDescent`, 3,239 lines; for pure words A-R2263). Its axiom rule admits every list of literals that is true at all values, so its derivations are no finite data that a program can check.
- *Used by:* component 5. It would reopen the pruned target PA-USE, whose condition is a named consumer.
- *First step:* replace the axiom rule by a finite list of axioms, name the system, and define its derivations as codes. Only after target 1.
- *Chance:* about 35 %; large.

**3. Comparison under iteration for Mixed.** Component 7, requirement 3.
- *Claim:* the copies of a Mixed tape among critical names are the same along any two well-orders and in any two stages of an iteration.
- *Settled by:* that theorem; or a tape whose copies change. Then the user says whether this form is enough, since it would hold because critical names see only the tables.
- *Exists:* probably most of it. `named_invariant` says that two embedding algebras with Laver's laws, on any two well-orders, show the same patterns on critical names. The Mixed page says "nothing" here.
- *Used by:* the table of requirements; it closes a line or shows that the requirement needs a better wording.
- *First step:* state charts of tapes as patterns of `named_invariant`. Arbitrary points are row 12 and not part of this.
- *Chance:* about 80 %, with little new content.

**4. What decision 7 asks of Mixed.** Component 3, requirement 6.
- *Claim:* an answer, yes or no, to two questions: do the charts of Mixed tapes meet the condition `Types` for two or more points, and do they meet `Few`; and a written definition of the closed sets of points for which a representation theorem would be asked.
- *Settled by:* the two answers in Lean and a definition fixed before any proof. Known: `Types` as it stands fails, for the trivial reason that no chart has one point (`charts_not_types`); two or more points, and `Few`, were not looked at (`test-content`).
- *Used by:* whoever takes row 11 or 12: it says what a finished Mixed would have to prove.
- *First step:* the two conditions for two or more points. If the definition of closed sets leads to rows 4–6, 11 or 12, stop there.
- *Chance:* the two answers 85 %; a definition worth keeping 30 %.

**5. Second reading of A-R2442 to A-R2444.** Component 2, target WITNESSES.
- *Claim:* the definitions say what the roadmap says: a least chart of a completion can come from a chart that is not least.
- *Settled by:* a reading note, or an error. No reading was found; the roadmap says "definitions not audited".
- *Used by:* WITNESSES, half of which rests on it.
- *First step:* the definitions in `RealizeCompletionForce{Lock,Reverse}` and `RealizeCompletionConverse`. The other half is rows 2 and 8 and is not read.
- *Chance:* about 90 % that a clear verdict comes out.

There is no sixth. Not listed, because no idea or no user exists: an upper bound for all ranks, faster comparison, a written derivation in RCA₀, moving rank maps without iterations, higher rows. The proofs that another model reports for row 10 and a part of row 9 are unchecked; who reads them is for the user to say.

## 3. Lines that should stop

| Line | Why | What is still to finish |
|---|---|---|
| Statements over RCA₀ on names without a measure (`clos`, `rep S`, restriction theorem, common lists, order types of names) | no component asks for more; the parts of the level are derivable, and the levels lack other things | `clos-list` and its reading |
| Relations between tapes read from the rows | the covering, its clash with the order, and good pairs are there, in every model and over every base | the reading of `cover-bases` |
| Base steps of Mixed tapes | the theorems hold for every base as defined; what remains is row 23 | nothing |
| Step counts and running times | polynomial bounds exist; nothing uses better ones | nothing |
| New levels on the points of iterates | such patterns see only the indices (`points_only`) | nothing; question 1 |
| Comparison of short levels L_δ[U] | nothing needs it | nothing; question 2 |
| Audits as a line of their own | useful only for results that a need rests on | `paper-read`, `audit-combined-27`, `pages-read` |

**If nothing is decided,** I would run target 1 with one agent, 3 and 5 with one each, let the other lines end, and not fill the free places.

## 4. What this page rests on

- I searched the notes and module names for each target; that a thing was not found does not prove that it does not exist. For target 3 the first hour should be spent on this question again.
- Blocked rows were read by number and name only.
- One outdated text: `ROADMAP-DETAILS.md`, 2b, "Lacks", still lists the result over RCA₀ as missing (section 5).
- No second reader.

## 5. Suggested texts

`ROADMAP-DETAILS.md`, stage 2b. Old: "a weak-base strength result (FINITE PROOF, at its stopping point); strength bounds from both sides". New: "an outside reader for the paper proof (FINITE PROOF); a lower bound over RCA₀, so strength bounds from both sides".

`ROADMAP.md`, "Open questions to the user", new row. "9. Does the β-calculus on canonical Mixed tapes (A-R2313) meet requirement 5, a use in an actual proof? | for component 10 yes, for requirement 5 no: any presentation of the same order would serve".
