# Roadmap review after the five free targets

24 December 2026, 08:35 CST. Claude (Opus 5.6), subagent. Paper only, no second reader. Rule: decision 8. "Row n": `BLOCKED-OPUS56.md`, read by number and name only. N:x is `lanes/main/agents-2026-12-23/x/NOTE.md`.

## 1. Answer

- **Two free targets remove a named obstruction** (section 3): a finite form of the covering principle with a fixed growth bound (component 5), and the exact case of Kruskal's theorem behind the covering (requirement 4). Both belong to the finite proof. I found no third.
- **The two gaps that hold up Mixed, least copies and recovery, have no free target.** For least copies the condition of your rule is met: the only route is parked with a written residual and no new attack. This should be reported as an impasse. No alternative meets the condition for a change of priority, so I recommend none.
- **Three agents can work sensibly**, not five: one for each target and one reader.
- **What remains: still about 80 %, range 70 to 90**, a judgement (section 5).

**Weak points of this page.** The chances are guesses. That something is not in the library was checked by searching names and notes only. Target 2 was tested by hand on its easiest case only.

## 2. Tables

**Requirements for a finished Mixed.** None is fully met.

| | Requirement | State |
|---|---|---|
| 1 | Finite calculus with least copies | least copies: **blocked**, row 11, and waits for exact values that are open in the literature; the other parts are there |
| 2 | Which embeddings are recovered | **blocked**, row 12; critical names and movers related by application are done |
| 3 | Comparison under iteration | proved on critical names, each stage with its own embeddings; **user**, question 3 |
| 4 | Strength from both sides | from above KT(Σ); from below ε₀, Γ₀, φ(1,0,0,0), and no contradiction in PAT. No arrow is reversed: **free**, target 2 |
| 5 | Use in a proof | none; **user**, question 4. The step to PAT is none either: it passes through ε₀, and any order of that size would serve |
| 6 | Decision 7 | charts fail `Types`; closed sets proposed for valid tapes. For Mixed, `mixed-sets` shows that the obvious descriptions on points fail, and has none to offer. Least copies: row 11 |

**Components of the programme** (`I1-PROGRAMME.md`, section 4). None is finished.

| | Component | After the last day |
|---|---|---|
| 1 | Formalisms across the hierarchy | nothing free; rows 21, 22; two measures: **user**, question 8; strong and above: no start |
| 2 | Embeddings from patterns | row 12; WITNESSES rows 2, 8; its refuted half now has a second reader |
| 3 | Core, least copies, recursive calculus | rows 1, 4–7, 9–11, 13–19 |
| 4 | Well-foundedness | shelved by the user |
| 5 | Wqo, concrete incompleteness | wqo of Mixed and its use against PAT over RCA₀ done; the finite form is **free**, target 1; rows 18, 19 for other tapes |
| 6 | Comparison, notations | as 3; useful running times are not blocked, but nothing needs them |
| 7 | Iteration, comparison of models | one measure: **user**, question 7; Mixed: question 3; mice: no start |
| 8 | Calibration | target 2 for Mixed; upper bound for all ranks: not blocked, no idea; width: row 3 |
| 9 | Agreement of hierarchies | rows 4–6 |
| 10 | Use in proof theory | cut elimination on tapes (A-R2313) and PAT done; an analysis at the full height of Mixed is open and has no first step |
| 11 | Complement to inner models | row 22; question 8 |
| 12 | One algebra for four families | row 20; ptykes wait behind it |

**Running:** `gentzen-coded`; the reading of `GtzTre` and `GtzRed`; `mixed-sets` (note written, needs a reader).

## 3. Free targets

**Target 1. A finite form with a fixed growth bound.** Components 5 and 10.
- *Obstruction, as named in A-R2263:* "No fixed growth control has been proved sufficient for the reduction." Front 5 of the programme asks for a concrete finite statement. Over RCA₀ we have so far only statements about infinite sequences.
- *Claim:* for a function B that is written down without mentioning derivations, RCA₀ derives: if for each k there is n such that among any n recognized tapes, the i-th of size at most B(k,i), an earlier one is covered by a later one, then PAT has no derivation of the empty sequent. And the finite statement is true in ℕ.
- *Settled by:* the sentence in Lean, or a step of the reduction whose growth no such B bounds.
- *Exists:* the reduction as a function of the model (`ch`, `step_empty`), codes for the notations (`nd_eps_prv`), `cov_clash`; for pure words outside RCA₀ the finite principle for every bound (`finite_test`).
- *First step:* bound the size of one reduction step. With B read off the reduction itself the claim should be easy and is worth little; it counts only with an explicit B, for example an iterated exponential. The bound k + i is a second step, by slowing the descent down.
- *Use:* the finite statement of component 5. It gives no claim of independence.
- *Estimate:* 900 to 1,400 lines, about one hour of one agent (`gentzen-rca` took 42 minutes). *Chance:* explicit B 65 %, bound k + i 35 %.

**Target 2. Which case of Kruskal's theorem is the covering?** Components 5 and 8, requirement 4.
- *Obstruction, as named in FINITE PROOF, "Missing":* "whether KT(Σ) is needed, and its strength".
- *Claim:* a smaller signature Σ′ is found such that RCA₀ derives: the covering principle for recognized tapes holds iff KT(Σ′).
- *Why Σ is probably too large* [hand]: trees of sources use b₀ and b₁ with two places, b₃ with one, only b₂ with three; the other places hold constants. So the part from above is easy.
- *Why the way back is not hopeless* [hand, not in Lean]: p, q and K in a legal source are arbitrary legal sources, and the covering of rows is the embedding of the trees (`prs_rows`, `tree_rows`). The source move p q (k) [0] has the tree b₂(p, q, k), so the covering principle gives KT for one constant and one ternary symbol.
- *Settled by:* the equivalence as a sentence; or both sides with two different signatures and the symbol that cannot be coded. Coding a second symbol without false embeddings is the risk; exponents (b₁) are restricted.
- *Use:* requirement 4 for the covering: the same named principle from above and below. It says nothing on the well-order alone, which may need less.
- *First step:* the case of one ternary symbol in Lean, then on paper a second symbol. Stop if no coding is found after that; no search by computer.
- *Estimate:* 600 to 1,500 lines, one to two hours of one agent. *Chance:* first case 90 %, equivalence 35 %.

**Looked at and not listed**

| Candidate | Why not |
|---|---|
| PA-USE | not reopened, but its remaining gaps are filled: a finite list of axioms in place of the rule for all true literals, and the reduction inside RCA₀. The row should say so (section 6) |
| Notations up to the full type τ of the codes | would mostly repeat the codes (N:lower-eps) |
| PAT derives no more than the usual system; a written derivation in RCA₀ | no user |
| A system of arithmetic matching φ(1,0,0,0) or τ | component 10 asks for it, but I know no first step |
| Track A | everything open leads to row 20; more actions on patterns give no link |
| Higher rows | gate: a moving consumer, or the reopening condition of WALLS3; neither is there |
| RECOVER for related movers | done (`app_observes_iff`, `reduced_observes`); the rest is row 12 |
| CLOSURE outside rows 4 to 6 | nothing is left there, and decision 1 asks for a new idea |
| Wilken's functions from SVO on; short levels L_δ[U] | no user |

## 4. The rule of decision 8

- **Least copies (requirement 1, component 3): impasse, to be reported.** The one route, MIXED-MINIMA, is parked with its residual, and no new attack is proposed. A second model may still take row 11; that is question 2, not a proof that the route fails.
- **Recovery, names below H, WITNESSES:** stopped for us by safeguards, not settled and not shown to fail. For our agents the effect is the same.
- **Closure, upper bound for all ranks:** no new idea.
- **Finite proof:** advances. It supplied parts of requirement 4 and component 5 during the last day.

*Alternatives, by the obstruction that each demonstrably removes.* Levels on one measure (`clos`, `mrp`) have representation theorems, but these address none of the gaps above. Two measures, Track A and higher rows have no such theorem for a named obstruction. **So the rule supports no change of priority.** What would move the two gaps is a decision on questions 1 and 2, not more of our work.

## 5. Agents, and what remains

**Agents.** One on target 1, one on target 2, one reader (for `mixed-sets`, `gentzen-coded`, then the two targets). When these end and no question is answered, stop; no new lines to fill the time.

**What remains of the programme: about 80 %, range 70 to 90, as before.** This is a judgement, not a count. Reasons: the last day completed parts of requirement 4 and of components 5 and 10, and gave a clearer statement of what requirement 6 asks. It did not move least copies, recovery or a needed use in a proof, and nothing exists from strong cardinals on. The gain is smaller than the uncertainty of the number. I would lower it only when Mixed passes requirement 1 or 2.

## For the user, in plain words

> In the last day we finished the five open tasks as far as we could. The main result: a weak base theory derives that, if our standard tables never form an endless descending sequence, a certain finite system of arithmetic has no contradiction. This system derives everything that ordinary Peano arithmetic derives. Two useful tasks are left for us. One turns this into a statement about finite lists of tables. The other asks exactly which case of Kruskal's theorem on trees lies behind the comparison of tables. They keep three agents busy, not five. They will not finish Mixed. Its two main gaps are that lowest copies are not known to exist, and that we do not know which maps the tables determine. Our agents are stopped at both, and for the first we have no new idea. We found no other line of work that would close them, so we do not recommend a change of direction. What helps most now are your answers to questions 1 and 2: may Astra read the paper proof, and which gap may another model try? About 80 % of the whole programme remains, as before; this is a rough judgement.

## 6. Suggested texts (each old text occurs once)

**`ROADMAP.md`.** Old: "Section 3 there names the lines that end because no need is left in them."
New: "Section 3 there names the lines that end because no need is left in them. Next (N:next-needs-2, section 3): (6) a finite form of the covering principle with a fixed growth bound, from which RCA₀ derives that PAT has no contradiction (component 5); (7) the case of Kruskal's theorem that is equivalent to the covering principle over RCA₀ (requirement 4). For least copies of Mixed the condition of decision 8 is met: an impasse, to be reported to the user; no alternative qualifies for a change of priority."

**`ROADMAP-DETAILS.md`, Pruned.** Old: "A-R1493 is about an axiom rule for all lists of literals true at all values, more than PA, and not formalized over PRA;"
New: "A-R1493 is about an axiom rule for all lists of literals true at all values, more than PA, and not formalized over PRA; for a finite list of axioms and over RCA₀ this is now done (PAT, `pat_of_eps`, `eps_pat_prv`);"
