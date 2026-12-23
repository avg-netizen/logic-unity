# names-forgotten: what a named refinement must preserve when its names are dropped

23 December 2026, Claude lane (Opus 5.6). Question: ROADMAP, row NAMES FORGOTTEN (Astra, `lanes/astra/R-open-questions-2/REPLY.md`, last section). Grades: [Lean] is in a library module, [hand] is argued here only.
Not in it: Mixed, `Limit.Exact`, sums with moving maps, calculi with functions F. Nothing on strength.

**Answer.** Three things: (1) a program gives, from the raw pattern alone, finitely many named patterns with places for the raw points; (2) projections of their copies are raw copies; (3) every raw copy lies *above* a
projection. Then the minimal raw copies are exactly the minimal ones among the projected least copies, and the second score follows from the first one above. [Lean]

**The theorem itself is bookkeeping**, and this can be proved: a raw level has the second score in a world *iff* such a refinement by a level that passes the whole test exists there (`front_iff`). [Lean]

| Module (`lean/LogicUnity/CrossRepo/RoadCrossRootMainBenchForget…`) | Content |
|---|---|
| `Def` | `Proj`, `Fits`, `Refines`; `minimal_iff`, `minimal_least`, `below`, `occ`, `front`, `front_passes` |
| `Iff` | `front_iff`, `exhaust_iff`, `search`, `more`, `agree_minimal`, `Recover.iff_exact`, `completes`; six counterexamples |
| `Exp` | instances for one measure: `allx`, `sums`, `lab`; `not_first_score`; `not_exact` |

## 1. Weak points, first

- **Existence of a refinement is no evidence.** By `front_iff` it says no more than the second score. The names can be the entries of the list of minima itself.
- **The counterexamples to dropped hypotheses are artificial**: one point, one world, and the pattern "this program halts". They show that the hypotheses are needed for the theorem, not that they fail in a natural level.
- **"Completion" is my reading**: every copy of p is the restriction of a copy of p'. No instance of `completes` in a committed level is given, and it does not give completion for all raw copies (section 4).
- **The list `closings` does not save the main lemma.** It does not ask which copies are minimal, but it searches the same bounded set of names as the program for the minimal copies (`minCop`), and both rest on the same lemma
  (`lower_cnd`: every tuple can be pressed down to a bounded one). Along ω I see nothing new in it. New are the other index orders.
- The instance `lab_refines` gives nothing new about `lab`: its proof uses the second score of `lab`.
- Not audited by another agent.

## 2. Definition (`Refines F w w' φ`)

N is the named level, R the raw one, w and w' worlds of them, φ : points of w → points of w' keeps and reflects the order. A reference for a raw pattern p is a pattern q of N and a list l of places of q, one for each point of p.
A copy c of q is projected to φ ∘ c ∘ l. F gives a finite list of references for each p, with

- *fits*: the places are places of q, and their number is right;
- *sound*: each projection of a copy of q is a copy of p;
- *exhaust*: for each copy d of p there is a projection d' ≤ d of a copy of a reference on the list.

**What has to be computable, from the raw pattern alone: only F.** Not the copy, not the projection of points, not φ. F may not depend on a copy; it may depend on the world, but in the instances it does not.

*Exhaust* is weaker than "every raw copy is a projection", and it has to be: that is false for `fin` over `lab` for every finite list (`not_exact`, from `not_exhausted`). Given *sound* and a minimal copy below each raw copy, it
says exactly that every **minimal** raw copy is a projection (`exhaust_iff`).

## 3. Which parts of `Passes` pass from N to R [Lean]

| Part | Passes? | |
|---|---|---|
| occurrence decidable (`Occ`) | yes, F computable | `Refines.occ` |
| second score (`Front`) | yes, F computable | `Refines.front`, `front_passes` |
| below each copy a minimal one | yes, lists finite | `Refines.below` |
| least copies, comparison, agreement | **no** | `not_first_score` |
| in place of agreement | yes: the same references give the minimal copies in two worlds, if N agrees and the same references occur | `agree_minimal` |
| recovery | **no** in general (`not_first_score`); yes if each level refines the other one *exactly*, each copy being itself a projection | `Recover.iff_exact` |

`not_first_score`: `decomp` passes the whole test and refines the level with order and sums (`sums`) by one program along every well-order; there `Least`, `Compare`, `Agree` and `Recover` fail along each of them.
For recovery the references need be neither finitely many nor computable.

## 4. Completion [Lean]

If every copy of each reference q of p extends to a copy of some q', and the projections of these extensions are extensions in R, then **below every raw copy of p there is one that extends to a copy of p'** (`completes`). The given raw
copy need not extend: `not_all_completed` is an example with a named level that passes the test. If each raw copy is itself a projection of such a copy, all of them extend (`completes_exact`).

## 5. Which hypotheses are needed [Lean]

In all rows the raw level does not have the second score; in the first four the named level passes the whole test, and in the last one the raw level refines itself.

| Dropped | Example |
|---|---|
| finitely many references | `need_finite`: infinitely many, listed by a program; sound, every raw copy is a projection |
| F computable | `need_computable`: at most one reference for each pattern; sound, exhausting |
| exhaust | `need_exhaust`: the empty lists |
| sound | `need_sound`: one and the same reference for all patterns |
| second score above | `need_above`: F computable, sound, exhausting |

## 6. When a list of refinements is a real gain

No property of F alone can say it, because of `front_iff`. It is a matter of the proof. What can be asked [hand]:

1. **The list is found without asking for minimal copies.** `Refines.search` [Lean] gives the form: a program names finitely many candidates; a decidable condition makes a candidate sound; below each raw copy lies a projection of
   such a candidate. Minimality is left to the comparison of names above. The content is the last clause.
2. **N passes for reasons of its own**, not through a list of minima of R.
3. One F for all worlds. A list of minima belongs to one world at first.

| List | 1 | 2 | 3 |
|---|---|---|---|
| `rfn` (`names_forgotten`, `fin` over `lab`) | **no**: made from the minimal copies along ω | yes | yes |
| `closings` (`closings_spec`, `decomp` over `allx`) | **yes**: closures of *all* copies in a bounded set of tuples of names | yes | yes, by `closing_below` |

So `closings_spec` does give a list that does not go through the minimal copies. It states this along ω only. `closing_below` [Lean, new] gives it along every linear order: name the points, move the finitely many seeds to an initial part
of ω, press down there, close, and move back.

## 7. Instances [Lean]

- **`allx`**: all finite sets of signed facts about order, sums and all maps x·ω^(ω^j). `allx_refines`: `decomp` refines it in every world by one primitive recursive F. So **the second score holds in every world** (`allx_front`), and in worlds with
  infinite index orders the same references give the minimal copies (`allx_minima`). `allx_recover`: recovery, by exact references in both directions.
- **`sums`**: `sums_front_all`: **the second score along every well-order**; it was known along ω (`sums_front`).
- **`lab`**: `lab_refines`, from `names_forgotten`, which is used and not proved again.

## 8. Mixed, one paragraph

To count a named success towards Mixed, one would have to show *exhaust* together with computability: a program that finds, from the raw pattern alone, finitely many named patterns whose projected copies are copies and lie below every
intended copy. The names may not be read off from the realization or from a given copy, since then F is not a function of the raw pattern. Whether this holds is not discussed here (rows 1 and 11 of `lanes/main/BLOCKED-OPUS56.md`).

## 9. Checks

Official build of the three modules: 4051 jobs, EXIT 0 (`scratch/build.log`). `#print axioms` for all 92 declarations: only `propext`, `Classical.choice`, `Quot.sound` (`scratch/Ax.lean`, `Ax.log`). No `sorry`, no `native_decide`, no new axiom.
No existing module is changed.

## 10. Suggested text for ROADMAP, row NAMES FORGOTTEN

> Answered in general [Lean, not audited] (`agents-2026-12-23/names-forgotten/NOTE.md`): a program that finds from the raw pattern alone finitely many named patterns, whose projected copies are copies and lie below every raw copy, carries
> decidable occurrence and the second score from the named to the raw level; the minimal raw copies are the minimal projected least copies. Least copies, comparison, agreement and recovery do not pass (`not_first_score`). Each hypothesis is needed.
> The theorem is bookkeeping: the second score is equivalent to the existence of such a refinement (`front_iff`). A list is a gain only if it is found without the minimal copies. `closings` is such a list for one measure (`closing_below`), and
> gives the second score for all patterns with order, sums and all maps in every world. For Mixed the finite list from the raw pattern alone is what would have to be shown (rows 1 and 11 of the blocked list).
