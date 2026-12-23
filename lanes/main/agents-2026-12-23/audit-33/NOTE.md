# Audit 33: `closedMovers_passes`, `decomp_passes`, `one_measure`

23 December 2026, Claude lane (Opus 5.6). I wrote none of the three results. No module was changed. Grades: [Lean] is in a library module, [Lean, scratch] is checked in `scratch/` of this folder, [hand] is argued here only.

Read: the statements, all definitions they rest on, and the proofs of the main steps (in full for `MeasBothGap`, `MeasBothBench` and `BenchExpDef`/`Lang`; for the others the statements and selected proofs). Not read: the proofs in `MeasNf*`, `AgreeDiag`, `AgreeCollapse`, `AgreeFix` line by line, and `MeasBothPat` (`gen_least`, `gen_in`), so these last two are still not audited.

## 1. Result

All three theorems are true as stated and have no hidden hypothesis. **The first is weaker than it sounds.** The second is right with the warning that already stands in ROADMAP.md. The third is a real theorem; one ROADMAP sentence leaves out a hypothesis.

## 2. `closedMovers_passes`

**What the level is.** A world is an infinite ordinal α with its order and nothing else. No measure, κ or iterate occurs in the statement; the link to one measure is in other theorems (the movers are the shifts of an iterate, `recover_facts`). A copy is an increasing tuple in α such that each partial map extends to an increasing map α → α.

**Is `Closed` acceptable?** As a definition yes: it is a finite test, primitive recursive, and does not mention copies. But it asks that the pattern hold already with the smallest gaps it can prove, so it fixes the least copy. Along ω this is all it does:

- **`closed_om` [Lean, scratch].** A pattern on m points is closed and occurs along ω iff the numbers 0, …, m−1 are a copy of it. So the least copy along ω is always 0, 1, …, m−1 (`least_om`).
- **`contains_om` [Lean, scratch].** If a closed Q that occurs along ω contains D, then the numbers of the points of D in Q are a copy of D. So a closed pattern over D is a copy of D, written in numerals, and `fill` along ω only adds all numbers below the last point. This is why `fill` depends on the copy.
- **`filled_passes` [Lean, scratch].** The same restriction makes any relation pass: take ℕ with < and any primitive recursive relation R, patterns of signed facts that hold for the points 0, …, m−1, and as embeddings the maps that keep < and R. All five parts hold, with a proof of a few lines. So along ω a pass says nothing about moving maps.
- **`gapD_least` [Lean, scratch].** `Closed` is narrower than "has a least copy". Four points, one map 0 ↦ 2, 2 ↦ 3: the least copy along ω is 0, 1, 2, 4, and the pattern is not closed. Along ω a closed pattern needs n + 1 points to name n, so it loses the short names that movers can give.

**Where there is content.** Above ω. A gap ω^(k+1) must be shown by a mover that moves by an earlier gap ω^k and fixes the point after it. Then the least copy is not an initial segment: for "0 ↦ 1, 2 fixed" it is 0, 1, ω (`towD_least` [Lean, scratch]). That the pattern forces these gaps in every copy (`gap_ge`), and that the places do not depend on α (`closed_least`), are real theorems about movers. All values lie below ω^ω. For α ≥ ω^ω every closed pattern occurs, with the same least copy, so Occ and Agree are immediate there.

**`Follows`.** g follows the shifts if it is increasing and for every increasing σ on α and finite F there is an increasing σ' on β with σ'(g x) = g(σ x) on F. This is "g carries copies to copies" for all patterns with movers, with the word copy written out. So `Recover` is nearly its own definition. What `follows_iff` adds is that the closed patterns are enough to test it; that uses `fill`. An independent description exists only from ω to ω: the increasing maps whose steps do not decrease (`follows_nat`). The maps were not chosen badly: they contain the inclusions of a shorter order in a longer one, and any two worlds embed in one (`closedMovers_common` [Lean, scratch]). But the increasing maps, which are the embeddings of the calculus without movers, are not recovered (`oneMover_not_recover`), and the level should not be quoted as recovering them.

**Compared with Carlson.** His sentence (2001, §13, as quoted in `lanes/main/roadmap-2026-12-17/CLAUDE-DRAFT.md`; I did not open the paper): "We intend to generalize R_n to structures with embeddings which move ordinals". There the embeddings are meant to enter the definition of a structure on the ordinals. Here the structure is the bare order, a mover keeps only the order, and no relation on the ordinals is defined from movers. What the two share is only that maps which move points occur in the finite patterns. It is a test case, not a first step of his programme in a proved sense.

**The most a fair sentence can claim.** For well-orders with nothing but order, there is a primitive recursive class of patterns with moving maps that passes the five parts; every copy of a pattern lies in a copy of one in the class; along ω the class only lists all smaller numbers, and the content is above ω.

## 3. `decomp_passes`

**Correct as stated**, for all regular uncountable θ and all well-orders I, also finite and empty ones. The worlds contain order, sums, "closed" (0, 1 and the seeds), 1, "indecomposable" and x·ω^(ω^j) = y for each j. The embeddings are the shifts by increasing maps of I, which is the natural choice and is defined without patterns. "Decomposed" is a condition on the facts: which points are sums of which. It does not contain the least copy: several indecomposable points with only their order given have copies that are not shifts of one another.

**Does the infinite list carry recovery by naming constants?** For the points without seeds, yes.

- **`const_named` [Lean, scratch].** For every point without a seed (0, 1, ω, ω^ω + 3, …) there is a decomposed pattern with a point that has this value in every copy, in every world. `powD_copy` is the case ω^(ω^j).
- **`empty_world` [Lean, scratch].** Along the empty I every point is such a constant, and the only embedding of this world into itself is the identity. There recovery is naming of constants and nothing else.
- For points with seeds: the seeds are recognised by "closed", and every point is a term over seeds and 1 in the operations + and x·ω^(ω^j). A map that keeps the operations is then determined by the seeds. So `Recover` says: the operations generate the world from the seeds. This is a natural fact, not a trick, but it is no surprise.
- With j < N exactly recovery fails, along every I (`decompN_not_recover`), and no single j can be left out (`each_needed`). So the infinite list is necessary in this language.

*A finite list might do* [hand, for `Recover` only]: replace all these relations by the one relation y = ω^x. Each ω^(ω^j) is named by j = 1 + … + 1, ω^j, ω^(ω^j); the seeds are fixed points of ω^x, and seed·ω^δ = ω^(seed + δ). Whether least copies and their comparison survive is not examined. This is a target.

"Exactly recovery fails", `direct_iff`, `cmpD_iff`, `nform_iff` and `finite_bound` agree with their words. Two limits to keep: that `direct` itself is primitive recursive is not proved (`directTest_primrec` is), and a normal pattern is canonical, not small.

## 4. `one_measure` and the theorems before it

| Theorem | Hypotheses met by | Verdict |
|---|---|---|
| `agree_club` | the structures of the filter game (`exists_level_card`), also for two different κ (`met` [Lean, scratch]) | right; κ and κ' need not be equal, which the words may say |
| `pred_notin` | the same | right. V_a contains only sets of its own stage (`stV_lev`), so the statement is not true for a trivial reason |
| `unique_of_common` | used in `measure_unique` | right; the hypothesis is on the maps |
| `measure_unique_explicit` | in Lean only normal measures on all subsets of κ | right, **but it also assumes that all iterates of length < θ are well-founded, for both structures** |
| `one_measure` | two normal measures on all subsets of a well-order of type κ; that there is one is a large cardinal hypothesis | right; for every ordinal d. It has content only if κ has two different normal measures |

**Against Jech 19.14(ii), as quoted in the lane's note.** He assumes D ∈ L[D] and that L[D] says "D is a normal measure on κ". `one_measure` assumes a normal measure on all subsets, which is more; `measure_unique_explicit` assumes L_δ[V] with large δ and well-founded iterates. The missing step is well-foundedness from the measure inside L[D] only. So Jech's (ii) is not proved, and neither statement here is empty by contradiction with what is in the library. The conclusion for levels L_d for every d matches his for the class. I did not open the book.

## 5. Sentences in ROADMAP.md

1. Paragraph on `Level.Passes`. Replace "**Closed patterns with moving maps pass all five parts** … for which recovery fails." by:

> For moving maps there is a primitive recursive class of patterns that passes all five parts, along all infinite ordinals (`closedMovers_passes`) [Lean, audit 33]; every copy of any pattern lies in a copy of one in the class (`fill`), which depends on the copy. **Along ω this says nothing about moving maps:** there a pattern is in the class iff the numbers 0, …, m−1 are already a copy, and with this restriction every primitive recursive relation passes (`closed_om`, `filled_passes`, `audit-33/scratch`). Content is above ω, where the maps must force each gap ω^k (`closed_least`; all values below ω^ω). The worlds have order only and no measure. The embeddings are the maps that follow the shifts (`Follows`), which is the condition "carries copies to copies" written out; from ω to ω they are the increasing maps with non-decreasing steps (`follows_nat`). For all increasing maps recovery fails.

2. Stage 3 row, "Comparison". Replace "κ determines V ∩ L_δ[V] if δ is large, δ ≥ (2^θ)⁺ with θ = (2^κ)⁺ (`measure_unique_explicit`)" by:

> κ determines V ∩ L_δ[V] among structures with δ ≥ (2^θ)⁺, θ = (2^κ)⁺, whose iterates of length below θ are well-founded (`measure_unique_explicit`; in Lean the only examples are normal measures on all subsets of κ)

and "[Lean, not audited]" after `one_measure` by "[Lean, audit 33]".

3. Stage 3 row, on `decomp_passes`. After "so the infinitely many relations are used, and `Passes` does not judge this" add:

> ; every point without a seed is a constant of the calculus, and recovery says that the operations generate each world from the seeds [Lean, audit 33]

4. Row ONE MEASURE. "uniqueness of the measure for one κ is proved for large δ (`measure_unique`, not audited)" becomes "uniqueness of the measure for one κ is proved for large δ and well-founded iterates (`measure_unique`, audit 33)".

5. In the list of what is missing for the calculus, "recovery with finitely many relations" can name a candidate: order, sum and y = ω^x [hand, only for recovery].

`gen_least` and `gen_in` keep "[Lean, not audited]". Since "closed" there means "given by a closed pattern of seeds", section 2 applies to them too: along ω the seeds of the least copy are the first m.

## 6. The page `lanes/main/stage-3/EXPOSITION.md`

Section 7: "Two structures: agreement and uniqueness". Section 8: the direct program, the bound for finite orders, and "A test for such a calculus" with both levels and their limits. Section 9: item 3 (one measure for one κ) and two items of the list of open questions. `scratch/names.py` (a copy of the script in `stage-3-names`, which now also looks into `MainBench*`): 220 names, 93 modules, no error, no `sorryAx`, at most the usual three axioms (`scratch/Names.log`).

## 7. Checks

`scratch/Movers.lean`, `scratch/Decomp.lean`, `scratch/Agree.lean`: exit 0 against the official library build, no `sorry`, at most `propext`, `Classical.choice`, `Quot.sound` (`scratch/checks.log`). Nothing here touches entry 21 of the blocked list: occurrence and minimal copies for sums with movers were not looked at.
