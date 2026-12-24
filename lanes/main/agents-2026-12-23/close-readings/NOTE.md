# close-readings: second reading for two closings (24 December)

Claude (Opus 5.6), second reader. Read: `RoadCrossRootMainPlainLal`, `PlainCla`, their proof modules, `CoitLal*`, `CoitCla*`, the definitions they use; the six modules `RoadCrossRootMainBenchElf*`; the notes close-a, low-all, exponent-lift.
No theorem is wrong. Both lines can be closed; in both the text has to say more than it does now.

## 1. What is wrong or too strong in the texts

ONE MEASURE (a):
1. Table in close-a, row "well-founded along well-orders … or lengths ≥ κ⁺ of L[V] (part of `two_kappas`)". `two_kappas` gives this only for the stages along one θ = (2^|κ'|)⁺. The sentence itself is true: `wf_long` [Lean, new, `RoadCrossRootMainPlainLong`]:
   V normal on κ at a limit δ ≥ κ⁺ of L[V], then the iterates along all well-orders are well-founded. V need not be a measure on all subsets.
2. Same table, "below it there is disagreement". `disagree_below` gives, for each e < κ⁺ of L[V], a small level *longer than e* that disagrees. It does not say that this level is shorter than κ⁺ of L[V].
3. ROADMAP.md on `short_to_measure` leaves out two hypotheses: δ' ≥ κ'⁺ of L[V'], and that the iterate of length κ' is well-founded. ROADMAP-DETAILS.md has them. (δ < κ' is no extra condition for a short first level, since then |δ| ≤ |κ| < κ'.)
4. Comments, no change asked for: `KappaFormPlus` asks that κ is infinite; not needed (`kappa_form_plus'` [Lean, new]). The comment of `subsets_compare` in `CoitLalBoth` names ω·δ = δ and ω·δ' = δ', the hypothesis is only that both are limits.

Ladder of mover calculi:
5. "So this line gives known notations" holds for the step repeated **from order alone**. The step takes any `Cal γ`, and `Cal` does not ask that a calculus comes from order or movers. "Calculi of another form are not covered" (the text at the start of this reading) hides this: there are calculi of exactly this form with larger ceilings.
   `any_ceiling` [Lean, new, `RoadCrossRootMainBenchElfCst`]: if f lists the ordinals below ρ without repetition and a program compares f k and f l, there is a `Cal (ω + ρ + ω)`, with the five parts, `Few`, and names exactly below its ceiling. All points below ω + ρ are constants.
   `above_eps`: with ρ = ε₀ the step goes on above ε₀; the list for ε₀ is a hypothesis there, true by Cantor normal forms [hand]. Such a calculus is worthless as a result, its names are those of the list. It shows that ε₀ comes from the start and not from the interface or the five parts.
6. The docstring of `tower_pat` ("a pattern is the same thing as a finite set of normal forms") says more than the theorem, which is injectivity. Which sets occur is not a theorem. ROADMAP-DETAILS.md ("is determined by") is right.
7. ROADMAP-DETAILS.md on `lift_closed` leaves out that S is finite.

## 2. ONE MEASURE (a)

**Statements.** `HasWitnesses`, `HasMap`, `succL`, `SmallAt`, `cut` say what their comments say. `HasMap` allows maps from a part of κ, as its comment says. `succL` is the least e without a map; such e exist (the true κ⁺), so it is no junk value.

**Can the hypotheses be met?** Yes [hand]: a normal measure on all subsets of κ meets those of the condensation theorems, `two_kappas` (V' = V, κ' = κ), `kappa_form`; iterations exist (`limit_iterations_exist`); `short_to_measure` is met by a countable level collapsed from a measure (`SmallLevel`); `large_part` by X = L_δ[V],
and with κ not a subset of X by the Rowbottom argument in close-a, section 4, which I checked by hand. If there is no measurable cardinal, those theorems that assume a normal measure on all subsets are empty; the condensation theorems and `two_kappas` are not tied to one.

**Decisive steps read, no gap found:** `truth_family`, `fu_sound`, `lv_sound`, `lv_exists`, `condensation_all`, `condensation_normal`, `kap_in`, `same_iff`, `small_part`, `wf_len`, `jm_onto`, `kp_same`, `level_two_plus` (low-all); `dv_sound`, `dg_mem`, `kap_mul`, `kap_closed`, `onto_succ`, `plus_om`, and all of `PlainLalProof`, `PlainClaProof` (close-a).

**The table of close-a, section 6, line by line.** Statements compared with the row:

| Row | Result |
| --- | --- |
| Iterates exist | right |
| Well-founded | true, but the cited theorem gives less; cite `wf_long` (point 1) |
| Well-founded iterate is a level | right |
| Length θ, comparable, club of stages | right |
| One measure for κ | right; here κ⁺ is the true κ⁺ |
| Exact bound | `agree_exact` right, V normal on all subsets; "below it" too strong (point 2) |
| Two critical points | right |
| Short second level | right; library form only, no plain statement; lengths with ω·d = d, κ' is the image of κ at the first stage of the short level |
| Short first level | right; the hypotheses are in sections 1 and 3 there, not in the row |
| Collapse | right; V' = V if κ ⊆ X needs V to be a family of subsets of κ, or V normal; the normal case needs δ > κ |
| V' = V if X ∩ κ ∈ V | right |
| κ = ω^(ω^a) | right |
| Successor δ | right |

**Verdict: can be closed as answered.** The text must say: (i) the comparison along θ is for all limits δ and assumes well-founded iterates; (ii) two given measures are compared from κ⁺ of L[U] and κ'⁺ of L[U'] on; (iii) shorter lengths are settled only in the cases of the list, and the list goes to "Parked, open".

## 3. The ladder of mover calculi

**Definitions and statements** (`Cal`, `Cal.passes`, `few_level`, `names`, `ceiling`, `lift`, `lift_closed`, `embL_iff`, `tower_*`, `ord_*`, `suc_*`): right, apart from points 5 to 7. Key steps read, no gap found: `build`, `hullL`, `embL_iff`, `embedL`, `jointL`, `uniqL`, `lift_sets`, `suc_same`.
Limits: `tower_all`, `tower_cmp`, `towerNote` are for universe 0; one normal form can have several names (pattern, place), so "the names are the normal forms" is about their values; `suc_same` is for nonempty S; the first lift of order is `mrp` with 0 fixed and sizes seen from 0, not `mrp` itself.
The towers from `suc` (ceilings ω², ω^(ω²), …) also stay below ε₀ [hand]; `tower_*` does not state it.

**Verdict: can be closed, in the sense "no further level by this step".** The text must say that ε₀ belongs to the step started from order alone, and that it is no bound for order and movers in general (corrections 2 and 10).

## 4. New modules, checks, not checked

New library modules [Lean], none of them read by a second reader:
- `RoadCrossRootMainBenchNrpGen`: the scratch theorems of audit-rep (`gen_parts`, `gen_of_inv`, `gen_of_restr`, `restr_not_inv`, `mul_news`, `add_news`, `add_no_news`, `add_own`, `spk_rep`, `many_patterns`, `types_miss`, `rep_types_zero`). Statements unchanged.
- `RoadCrossRootMainPlainLong`: `wf_long`, `kappa_form_plus'`.
- `RoadCrossRootMainBenchElfCst`: `any_ceiling`, `above_eps`.

Checks: official builds of the three, exit 0 (`scratch/build-end.log`, `scratch/build2-end.log`); kernel replay of 20 modules, exit 0: the three new ones, `PlainLal`, `PlainCla` with proofs, `CoitLal*`, `CoitCla*`, six `BenchElf*` (`scratch/kernel.log`, `kernel-new.log`); axioms of all declarations of these modules together: propext, Classical.choice, Quot.sound
(`scratch/AxClose.lean`, `axioms.log`). No `sorry`, no `native_decide`. No existing module changed.

Not checked: the sentences from beyond-steps (`not_steps_pow`, `points_only`, `rf_core`, …), which came into both roadmap files during this reading; corrections 2 and 10 leave them as they are. the lemmas under `short_fails` (I read the theorem and its own proof); the proofs of the older theorems in the table (`limit_ultrapower_*`, `limit_compare_theta`, `limit_agree_club`, `one_measure_plus`, `agree_exact`, `disagree_below`), of which I read the statements only; the library below these modules; the hand claim on a short first level when U is normal at κ⁺ of L[U];
that each stage of the tower is defined from movers and order [hand by its author]; the historical remarks in close-a, section 6. I wrote all-lengths, so its rows have no independent reading from me.

## 5. Corrections, each old text occurs once in its file (`scratch/corr.py` counts)

1. `ROADMAP.md`
   - Old: (`gen_parts`, Lean in the second reader's scratch)
   - New: (`gen_parts`) [both Lean, `RoadCrossRootMainBenchNrpGen`, not audited]

2. `ROADMAP.md`
   - Old: (`tower_names`, `tower_all`, `tower_cmp`) [Lean, not audited, N:exponent-lift]. So this line gives known notations; no further level of this kind is started. Relations that no stage
   - New: (`tower_names`, `tower_all`, `tower_cmp`) [Lean, second reader N:close-readings; N:exponent-lift]. So this step, repeated from order alone, gives the known notations below ε₀ and nothing else; no further level of this kind is started. This is no bound for order and movers in general. The step accepts any such calculus as its start, and the interface alone bounds nothing: with constants there is a calculus with a ceiling above ρ for every infinite ρ whose points a program can list without repetition and compare (`any_ceiling`) [Lean, `RoadCrossRootMainBenchElfCst`, not audited]. Not covered: other starts, closed sets of another form. Relations that no stage

3. `ROADMAP.md`
   - Old: (`PlainMeas.two_kappas`) [Lean, plain statements read by the main thread, not audited, N:low-all, N:close-a]. Final state on one page: N:close-a, section 6.
   - New: (`PlainMeas.two_kappas`) [Lean, second reader N:close-readings; N:low-all, N:close-a]. Final state on one page: N:close-a, section 6, with two corrections in N:close-readings.

4. `ROADMAP.md`
   - Old: answered for all limits δ; proposed for closing on 24 December, after a second reading of `RoadCrossRootMainPlainLal` and `RoadCrossRootMainPlainCla`
   - New: closed as answered on 24 December, second reading N:close-readings. Answered: iterates along θ for all limits δ, if they are well-founded; two given measures at lengths from κ⁺ of L[U], κ′⁺ of L[U′] on. Not answered: shorter lengths, except in the cases named in the list

5. `ROADMAP.md`
   - Old: holds if κ′ has a normal measure on all subsets (`short_to_measure`) [Lean, not audited, N:close-a]; open for other κ < κ′,
   - New: holds for κ < κ′ if δ is a limit, δ′ ≥ κ′⁺ of L[U′], κ′ has a normal measure on all subsets and the iterate of length κ′ is well-founded (`short_to_measure`) [Lean, second reader N:close-readings; N:close-a]; open for other κ < κ′,

6. `ROADMAP.md`
   - Old: (`large_part`) [Lean, not audited]; open in general (N:close-a);
   - New: (`large_part`) [Lean, second reader N:close-readings]; open in general (N:close-a);

7. `ROADMAP.md`
   - Old: For a normal measure on all subsets of κ it is proved (`wf_measure`) [Lean].
   - New: For a normal measure on all subsets of κ it is proved (`wf_measure`) [Lean], and for V normal on κ at a limit δ ≥ κ⁺ of L[V], along all well-orders (`wf_long`) [Lean, `RoadCrossRootMainPlainLong`, not audited].

8. `ROADMAP-DETAILS.md`
   - Old: whose own additions are Lean in scratch only;
   - New: whose own additions are in `RoadCrossRootMainBenchNrpGen`, not audited;

9. `ROADMAP-DETAILS.md`
   - Old: S is closed if it is empty or contains 0, is closed for `mrp`,
   - New: a finite S is closed if it is empty or contains 0, is closed for `mrp`,

10. `ROADMAP-DETAILS.md`
   - Old: So the line gives no more than a known notation. **Which relations
   - New: So the step, repeated from order alone, gives no more than a known notation [Lean, second reader: `lanes/main/agents-2026-12-23/close-readings/NOTE.md`; `lanes/main/agents-2026-12-23/exponent-lift/NOTE.md`]. This says nothing about other starts, and `Cal` does not ask that a calculus is defined from order or movers: if a program can list the ordinals below ρ without repetition and compare them, there is a `Cal (ω + ρ + ω)` in which all points below ω + ρ are constants (`any_ceiling`; with ρ = ε₀ the step goes on above ε₀, `above_eps`) [Lean, `RoadCrossRootMainBenchElfCst`, not audited]. Its names are those of the given list, so nothing is gained by it; it shows only that the bound ε₀ comes from the start, not from the interface. **Which relations

11. `ROADMAP-DETAILS.md`
   - Old: That each stage is defined from movers and order is [hand] [Lean, not audited; `lanes/main/agents-2026-12-23/exponent-lift/NOTE.md`].
   - New: That each stage is defined from movers and order is [hand; `lanes/main/agents-2026-12-23/exponent-lift/NOTE.md`].

12. `ROADMAP-DETAILS.md`
   - Old: [Lean, plain statements in `RoadCrossRootMainPlainLal`, read by the main thread, not audited; `lanes/main/agents-2026-12-23/low-all/NOTE.md`]
   - New: [Lean, plain statements in `RoadCrossRootMainPlainLal`, second reader: `lanes/main/agents-2026-12-23/close-readings/NOTE.md`; `lanes/main/agents-2026-12-23/low-all/NOTE.md`]

13. `ROADMAP-DETAILS.md`
   - Old: [Lean, not audited; `lanes/main/agents-2026-12-23/close-a/NOTE.md`, with a table of all of part (a)]
   - New: [Lean, second reader: `lanes/main/agents-2026-12-23/close-readings/NOTE.md`; `lanes/main/agents-2026-12-23/close-a/NOTE.md`, with a table of all of part (a)]

14. `lanes/main/agents-2026-12-23/close-a/NOTE.md`
   - Old: or lengths ≥ κ⁺ of L[V] (part of `two_kappas`). Otherwise a hypothesis | `limit_iterates_wf`, `two_kappas`
   - New: or V normal at a limit δ ≥ κ⁺ of L[V]. Otherwise a hypothesis | `limit_iterates_wf`, `wf_long`

15. `lanes/main/agents-2026-12-23/close-a/NOTE.md`
   - Old: agrees with V iff κ⁺ of L[V'] is at most d; below it there is disagreement
   - New: agrees with V iff κ⁺ of L[V'] is at most d; for each e < κ⁺ of L[V] some small level longer than e disagrees with V (it is not stated that its length is below κ⁺ of L[V])
