# mixed-sets: the points of a chart do not show its tape

24 December 2026, Claude (Opus 5.6), subagent. No second reader. Plan with its reasons: `PLAN.md`. Lean: `RoadMixedSet{Link,Def,Fit,Beg}` in `lean/LogicUnity/CrossRepo/`, new; no existing module was changed. Points are critical names, written as numbers. The base is ε unless another is named.

## 1. Weak or missing, first

1. **The question of the target has no positive answer.** I have no description of the Mixed sets on points with a reason of its own, and I do not know whether there is a natural one. What is proved is why the obvious ways fail.
2. "A program decides it" is true and says little: the program (`mixedSetB`) tries all tables of the right length and asks the parser for each. It is far too slow to be run on a chart of a Mixed tape.
3. `no_local` excludes descriptions by a property of the *beginnings* of a list. It does not exclude a condition that also uses the total number of points or the later points.
4. `beginning` and `no_local` need that Mixed tapes have charts, hence total F, which is known only from a large cardinal. The same holds for `fit_chart`. Without it `fit_sub` and `outside` remain proved, but nothing shows that the charts they speak of exist.
5. `outside` does not say that the tape outside Mixed has a rank, or which.
6. Not in Lean: that every Mixed set is a chart of a Mixed tape whose links all name kids (`PLAN.md`, B, last sentence) [hand, nested case only looked at]; that the part of a chart that belongs to a sub-term is a chart of the sub-term (D) [computed for some tapes].

## 2. Statements

`Admitted U xs`: xs is a chart of U. `InLanguage epsStep U`: U is Mixed over ε. `MixedSet xs`: xs is a chart of some Mixed tape. `Clo xs`: xs is closed, that is, a chart of some valid tape. `M w`: the tape of *move s s (s) w*, s the seed.

| | Theorem | Statement | Hypothesis |
|---|---|---|---|
| 0 | `link` | From x₀→x₁→x₂ and the rows (x₀,x₁,x₂,c,e,e')/3 and (x₀,x₁,x₂,e,n,n')/3 follows (x₀,x₁,x₂,c,n,n')/3, if c < e < e' ≤ n < n' and x₀ < x₁ < x₂ < e | none |
| 0 | `link_tape` | In a tape with a link at e that names c > 2, a later link that names e may be changed to name c; each chart stays a chart | none |
| 1 | `mixedSet_same` | For increasing lists with the same rows (`SameRows`): both are Mixed sets or neither is | none |
| 1 | `mixedSetB_iff` | The program `mixedSetB` decides `MixedSet` | none |
| 2 | `outside` | For each tape U that is Mixed over a base T there is a table V of the same length that is Mixed over no base, is valid if U is, and has all charts of U | none (U is valid over ε: `mixed_valid`) |
| 3a | `fit_sub` | **Inclusion:** each chart of `M [0,1,2]` is a chart of `M [0,1,1]` | none |
| 3b | `fit_rank` | **Ranks:** both are Mixed with 47 rows, both have a rank, and that of the first is larger | none |
| 3c | `fit_chart` | **Existence:** `M [0,1,2]` has a chart | total F |
| 3d | `far_sub`, `far_rank` | The same two statements for `M [0,1,1,2]` and `M [0,1,1,1]`, 48 rows | none |
| 4 | `beginning` | Some Mixed set has a beginning of 11 points that is closed and not Mixed | total F |
| 4 | `no_local` | For no property Q of lists are the Mixed sets the lists with at least four points of which all beginnings with at least four points have Q | total F |
| 4 | `clo_local` | The closed sets are of this kind | none |

**The case e' < n of the link lemma.** In `fit_sub` the link stands directly after the row that it names, so e' = n. In `far_sub` it stands two places after it: the row at 46 names 25, the link at 48 names 46, so e' is the point 47 and n the point 48. Numbers: `scratch/lemma2.py` also counts maps that send x₂ beyond the table, and lets c lie below x₂; with names below 8, 11 and 14 it finds 14, 101 and 358 cases, of which 7, 57 and 237 have e' < n, no failure (`lemma2.log`). There n' lies beyond the table, so these are no checks of rows with a known n'.

**How the ranks in 3b are compared.** By `Mixed.cmp`, the library's order of Mixed terms, evaluated by the kernel, and `cmp_lt_iff`, which says that it is the order of the ranks.

## 3. Proofs in short

* `link`: k, f, g are words for the three rows and p = g·k. Then p has critical place e and e→n→n', and p·f sends x₀→c, x₁→n, x₂→p(e') with n < p(e') ≤ p(n) = n'. The last point is raised to n' (`raise_row` of `RoadMixedDseCharts`).
* `outside`: row 4 gives k: x₀→x₃, x₁→x₄, x₂→x₅, row 5 gives h: x₃→x₄→x₅→x₆. Then h·k gives `(0,1,2,4,5,6)/3`, which takes the place of row 5. A Mixed tape over any base has `(3,4,5,6)` there (`factor_front`).
* `beginning`: a Mixed tape has 8 rows or at least 24 (`mixed_length`, from `beyond`), so none has 9.

## 4. Claim 5 (parts): is there a user?

I looked at the requirements and free targets in `next-needs`, section 7 of the Mixed page and the candidates of `PLAN.md`. **I found no user.** The only use would be the first half of candidate (ii), which is not independent, or a comparison of least charts of a tape with those of its parts, which is row 11. Its line, relations between tapes read from the rows, is among those that `next-needs` wants to end. By your rule we leave it. The computed cases stay in `scratch/part3.log`.

## 5. What a reader must check

`MixedSet` and `mixedSetB` (`Def`); that `no_local` says what the table says; `link_at` and `swap_row` (`Fit`), on which 2 and 3 rest; that `M w` is the tape of the page: its last rows are printed in `AxX.log` and agree with the page for the word 01.

## 6. Checks

* Official build of the four modules (395 lines): 6990 jobs, exit 0, no warning in them (`build-summary.log`).
* Axioms: all 41 named declarations use at most propext, Classical.choice, Quot.sound (`AxX.log`). No `sorry`, no `native_decide`; the finite facts are decided by the kernel (`decide +kernel`).
* `leanchecker` on the four modules: exit 0 (`kernel-summary.log`). The older modules were not replayed.
* Before the proofs, the inclusion of 3a was computed from rows on places (`link.log`), and the opposite inclusion was not derived there; that it fails is not shown.

Not checked: the older modules by reading. Limits: `TypesC` for Mixed through 3a would compare least last points, row 11, not touched; rows 12 and 18 not reached. No safeguard stop.

## 7. Suggested texts

`scratch/corr.py`, old and new: `ROADMAP.md` (one place), `ROADMAP-DETAILS.md` (one), Mixed page (two). The sentence "Second: …" for the user is changed in `../audit-closed/NOTE.md`, section 5, my own note and the only place where I found the paragraph in this wording.
