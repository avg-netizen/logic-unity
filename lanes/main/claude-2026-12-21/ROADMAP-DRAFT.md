# Claude's independent draft for the roadmap revision

21 December 2026, written before reading Astra's `REPORT.md`. Sources: `ROADMAP.md`, the two progress reports, the 19 December assessment, spot reads of A-R1819, 1839, 2047, 2079, 2103, 2106, 2262, 2266, 2312, 2330, 2359 and today's lane. Where I rely on a progress report without opening the note I say [report].

## Judgement

1. The control case is finished as far as ordinals go: rank(p_BO) = Bheight = O = W = C = A (A-R1819), with a primitive recursive well-order of that type and translations to BO addresses (A-R1923) and a cut-elimination height use (A-R1924) [report for the last two]. CONE, HEIGHT, W = O and A = C leave the target lists.
2. The hypothesis side moved from "a normal measure" to "a nonidentity elementary self-map of V_λ": application algebra, total F, a derived measure and `∀ P, Valid P → Ranked P` (A-R1835–A-R1839). The roadmap's stage table does not have this.
3. There is now one restricted moving calculus with most of a level's requirements: Mixed (recognition from raw tapes, exact comparison, WQO, exact order type, strict rank hierarchy with gaps at the Hₙ). A-R2262 says outright that H = sup Hₙ is not claimed to bound the whole Qi calculus.
4. So the question that organizes what is left is not closure of E and I. It is: **do the valid tapes go beyond Mixed?** Either every valid ranked tape has rank below H (then unrestricted recognition and comparison reduce to Mixed up to rank), or some valid tape has rank ≥ H (then that tape names the next constructor). Nothing on the present lists states this.
5. The two closure lines (S_E = C_E, signed S_I = C_I) have taken several hundred notes since 18 December and each checkpoint renews the same "3–7 focused days" allowance. They are legitimate targets, but the roadmap should say what they are needed for now and when to stop.

## Audit of the present entries (my reading)

| Entry | State | Proposal |
|---|---|---|
| ALGEBRA | Application on an elementary enlargement, A-R1660; on actual rank maps A-R1835, 1841 [report]. The 18 December "next deliverable undecided" is overtaken. | Pruned as posed. What survives is RECOVER below. |
| JOINTPINS + stage-1 INVARIANCE | I: positive stage = positive core (A-R2312); signed open in two cases (A-R2318, 2319). E: gap reduced to a maximal accumulating protected limit (A-R2375). | Keep, restated, with a stop rule. |
| CONE | Done, A-R1800. | Pruned. |
| HEIGHT, HEIGHT COMPARISONS | Done, A-R1819. | Pruned. |
| WILKEN-BRIDGE | Its named consumer was HEIGHT. HEIGHT closed on 19 December; the Dot Wilken agreement work continued through 20 December (below SVO). | By the roadmap's rule it has no consumer now. Prune unless TRANSLATE (below) is adopted and names it. User decision. |
| WALLS3 | Parked (user). A-R2238, 2245–2251 work around it at order three [report]. | Stays parked. |
| MEASURE, DOUBLETREE, COMPILER, COITERATE, PA-USE, WEAKBASE | At their stopping points. | Pruned. |
| DESCENT | BO cone comparison effective (A-R1809, 1811) [report]. | Pruned for the cone; absorbed in UNRESTRICTED. |
| INVARIANCE, REALIZE, ADDITIVE, ALGEBRA (full), LADDER | LADDER untouched since A-R1610. REALIZE partly met by A-R1865 [report]. | LADDER stays Later; the rest fold into the targets below or are pruned. |

## Proposed targets

**Active**

1. **BEYOND-MIXED.** Claim to decide: every valid ranked tape has rank < H, H the least common fixed point above C of the Fₙ (A-R2262). Needed by components 3, 4, 6, 8: it is the upper calibration of Candidate A and the reduction of unrestricted comparison to the decidable one. Settles: a proof (by an invariant of raw calls bounded by grade), or a valid tape of rank ≥ H. Depends on: A-R2047 (R = S or S + ε₀), A-R2079 (R ≤ S_I⁺). First deliverable: is every valid tape rank-equal to a Mixed tape below the first boundary H₀?
2. **CLOSURE.** S_E = C_E and signed S_I = C_I, as now. Need restated: least copies with lower parameters fixed (3) and invariance of the core (9); it does not give the rank calibration, which is BEYOND-MIXED plus rank cofinality. Stop rule: when the residual case is a single configuration (it is now: E, the maximal accumulating protected limit; I, fixing the last cut or a recurring completion), one more round each, then write the residual as a standalone statement and park pending an idea. User decides whether to adopt the stop rule.
3. **MIXED-LEVEL.** Run Mixed against the completion test and close what is missing: pointwise-least (not only least-depth) realizations, agreement across bases/hierarchies as a categoricity statement, and a proof use at its own order type. Needed by: "a level counts as finished". Settles: each item proved or a counterexample inside Mixed (for least copies, the four-row example of A-R1806 suggests a counterexample is possible).

**Queue**

4. **RECOVER.** State and prove the theorem saying what finite patterns recover of a rank map. Evidence it is "the table data and nothing of the individual map": Critical and Tables are mover-free; A-R2106 gives many realizations from a whole critical orbit; A-R2361 gives the canonical factorization. Needed by component 2 and the completion test's "which embeddings the patterns recover". Settles: an exact invariant with a uniqueness theorem, or two movers separated by a finite pattern.
5. **INDEPENDENCE.** One concrete unprovability or consistency statement at a moving order type with a syntactic reduction in a named weak theory. Needed by 5 and 10. The present results are height computations and a semantic consistency implication (A-R2263).
6. **ALL-ORDERS**, reworded: bounds only (provable from an α-iterable map for each countable α; implies totality of F). No search for a counter-mover. Optional: Lean proof of Andretta–Dimonte Claim 4.2 on top of `RootTowerReflects`.

**Later**

7. **TRANSLATE.** Effective translation of names and witnesses between BO addresses, pure R₂ codes and Wilken's tracking chains, now that the ordinals agree. This is the only place the Wilken arithmetic agreement has a consumer.
8. **LADDER.** Unchanged. Stage 4 has no result. User decision whether it moves up now that Stage 5 has a model.
9. Order three and higher non-moving rows (the II-3 pairs with both values outside the interval; WALLS3).

## Decisions for the user

- Which file decides what is worked on: the roadmap or the running progress report.
- Adopt BEYOND-MIXED as the first target, ahead of closure?
- Stop rule for the closure lines.
- Wilken agreement: prune, or keep under TRANSLATE.
- LADDER: stay in Later?
- Accept Mixed as the level against which "finished" is first tested?

## Where I am least sure

- Whether BEYOND-MIXED is well posed as "rank < H": the supported bases vary, and A-R2079's R ≤ S_I⁺ is the only general upper bound I saw.
- Whether the closure lines have a consumer I am missing (rank cofinality needs S, not C).
- Whether RECOVER is already a theorem in the repo under another name.
