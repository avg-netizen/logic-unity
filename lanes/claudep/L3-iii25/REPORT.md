# L3-iii25 report (2026-12-13)

Repository `projects/inverse/logic-lineages`, branch
`work/unity-transfers-20261212`. Nothing committed, nothing deleted.

## Outcome

The premise is removed from every remaining theorem, and the module builds.
**Only one of the seven new statements meets the lane's axiom rule.** The
other six inherit `native_decide` axioms from the closed finite Dec 6
certificates they apply. The same holds for `q10_counterexample_of_source`
in the already-committed `DJSupplier.lean`, which the Dec 12 note lists
without saying so.

## 1. Premise-free restatements

**Search (Grep, `DJFreenessSupplier` over `lean/Proofs/`).** Outside the
definition, the proof and the seven dependants already restated in
`DJSupplier.lean`, the premise is carried by eight theorems, all in the three
known Dec 6 files. No module under `Dec7`–`Dec11` mentions it.

New file: `lean/Proofs/Dec12/DJSupplierDec6.lean`, namespace `Proofs.Dec6`.
Each proof is the old theorem applied to `dj_freeness_supplier`.
`SourceUnbounded` (`hu`) stays a hypothesis in all seven.

| Old theorem | New theorem | Axioms beyond the standard three |
| --- | --- | --- |
| `not_klStep_of_DJ` | `not_klStep_of_source` | `q10_occ_exact`, `q10_period_exact` |
| `not_klCell_of_DJ` | `not_klCell_of_source` | same two |
| `not_bottomQuarter_of_DJ` | `not_bottomQuarter_of_source` | same two |
| `bad_footprint_actual_of_DJ` | `bad_footprint_actual_of_source` | **none** |
| `q10_counterexample_of_DJ_one_cell` | `q10_counterexample_of_source_one_cell` | `q10_occ_exact` |
| `q10_counterexample_beyond_checked` | `q10_counterexample_beyond_checked_of_source` | `kl12`–`kl17`, `cert064`, `cert256`, `q10_occ_exact`, `q10_period_exact` |
| `q10_counterexample_with_stable_period` | `q10_counterexample_with_stable_period_of_source` | same ten |

The eighth, `q10_counterexample_of_DJ`, was already restated as
`Proofs.Dec6.q10_counterexample_of_source` in `DJSupplier.lean`; I did not
repeat it.

Exact statements:

```lean
theorem not_klStep_of_source (hu : SourceUnbounded) : ¬KLStep
theorem not_klCell_of_source (hu : SourceUnbounded) : ¬KLCell
theorem not_bottomQuarter_of_source (hu : SourceUnbounded) : ¬BottomQuarterKL

theorem bad_footprint_actual_of_source {m q x c D : ℕ} (hu : SourceUnbounded)
    (qe : q%2=0) (qm : q+2≤m) (xp : 0<x) (xm : x<2^m)
    (cp : 0<c) (cm : c≤2^m) (Dp : 0<D) (Dq : D<2^q)
    (bad : 2*2^q<value (4*2^q) (2*2^q-D) (PositiveResidue (2^q) (x+1)))
    (base : value (2^m) x c=2^m-D) :
    ∃ n≥m,value (2*2^n) x c=2^n-D ∧ 2^n<value (2*2^n) (2^n-D) (x+1)

theorem q10_counterexample_of_source_one_cell (hu : SourceUnbounded) :
    ∃ n≥12,value (2*2^n) 1042 7=2^n-257 ∧ 2^n<value (2*2^n) (2^n-257) 1043

theorem q10_counterexample_beyond_checked_of_source (hu : SourceUnbounded) :
    ∃ n≥18,value (2*2^n) 1042 7=2^n-257 ∧ 2^n<value (2*2^n) (2^n-257) 1043

theorem q10_counterexample_with_stable_period_of_source (hu : SourceUnbounded) :
    ∃ n≥18,value (2*2^n) 1042 7=2^n-257 ∧ 2^n<value (2*2^n) (2^n-257) 1043 ∧
      FirstHit (2^n) 1042 16 ∧ FirstHit (2*2^n) 1042 16
```

**Build.** `cd lean && lake build Proofs.Dec12.DJSupplierDec6` — "Build
completed successfully (1210 jobs)", run twice (the second after a
docstring-only edit). No `sorry`. `#print axioms` is in the file for all
seven; the table above is its output.

**What the extra axioms are (reading of the Dec 6 sources).** Each is a
`native_decide` on a closed finite fact, not on a universal claim:
`q10_occ_exact` and `q10_period_exact` read three cells of the width-4096
table (`GuardedQuarterTopTrap.lean:65-70`); `kl12`–`kl17` are
`certifyAmbient n = true` (`GuardedQuarterFiniteAmbient.lean:109-129`).
`cert064` and `cert256` I did not open. They predate this work; removing the
supplier premise neither adds nor removes them. Under RULES ("`#print axioms`
shows only `propext`, `Classical.choice`, `Quot.sound`") these six do not
count as Lean-checked statements in the lane's sense. The file's docstring
says this.

**Same defect in the committed file.** `q10_counterexample_of_DJ` depends on
`q10_occ_exact` and `q10_period_exact` (printed in this build's log,
`GuardedQuarterTopTrap.lean:241`). `q10_counterexample_of_source` in
`DJSupplier.lean` is that theorem applied to the supplier, so it inherits
both. This is an inference from the printed axioms of its one dependency;
`DJSupplier.lean` prints axioms for only three III25 theorems, not this one.
The last row of the table in `III25-DJ-SUPPLIER.md` lists it with no axiom
caveat. I did not edit the note or `DJSupplier.lean`.

**Mostly superseded already (reading, not built here).** `Proofs.Dec7.S.Trap`
proves the same conclusions from `SourceUnbounded` with no freeness step:
`Proofs.Dec7.S.bad_footprint_actual_of_source` has the identical statement to
the new Dec 6 one, and `Proofs.Dec8.III25Trace.not_klStep` /
`not_bottomQuarterKL` (`Dec8/III25KernelTrap.lean`, described there as a
"kernel-only replacement") state `¬KLStep` and `¬BottomQuarterKL` from
`SourceUnbounded` alone. I did not build those modules, so their axiom sets
are unverified by me. If they are clean, they are the versions to cite, and
the new Dec 6 restatements add only the two `n≥18` statements.

## 2. Text for `lean/README.md`

**Finding: `lean/README.md` does not register or list proof modules at all.**
It is a per-problem index of *target declarations* in `OriginalProblems/`
(four tier tables with columns ID / Coverage / Lean declarations / Question
and scope). The only reference to proofs is the opening paragraph's link to
the 30 November checkpoint. No `Proofs.Dec5`–`Dec11` module appears in it.
The build needs no registration either: `lakefile.toml` declares
`[[lean_lib]] name = "Proofs"`, which picks up every module under `Proofs/`,
and there is no root `Proofs.lean` aggregate.

So there is no existing format to match. Adding the text below starts a new
kind of section in that file; the alternative consistent with the file as it
stands is to add nothing and leave these modules indexed by the dated notes.
That is the parent's call. If a section is wanted, append this after the
Tier IV table:

```markdown
## Proof modules of 12 December

These modules prove statements about the targets above. They are author-side
Lean results and have not had independent review. None of them settles the
target it concerns. Build each named module from this directory with
`lake build <module>`; each ends with `#print axioms` for its main results.
Details and provenance are in the
[12 December notes](../notes/original-problems-2026-12-12/HANDOFF.md).

| Problem | Module | What it proves | What it leaves open |
| --- | --- | --- | --- |
| III-25 | [`Proofs.Dec12.DJSupplier`](Proofs/Dec12/DJSupplier.lean) | The Dougherty–Jech freeness supplier `Proofs.III25.DJFreenessSupplier`, as the theorem `dj_freeness_supplier`. Seven earlier results are restated without that premise. Late dyadic plateaus, unbounded dyadic slack and termination of every ratio threshold search are now unconditional. | `SourceUnbounded` is not proved and stays a hypothesis where it was one. The non-dyadic recurrence `iii25` is untouched. |
| III-25 | [`Proofs/Dec12/Seed/`](Proofs/Dec12/Seed) (19 modules) | The dyadic seed construction behind `dj_freeness_supplier`, copied from logic-unity commit `37eb2281587e` with only import lines renamed. Namespaces stay `LogicUnity.CrossRepo.Seed…`. | — |
| III-25 | [`Proofs.Dec12.DJSupplierDec6`](Proofs/Dec12/DJSupplierDec6.lean) | The seven remaining 6 December results that carried the supplier premise, restated with `SourceUnbounded` alone. | Only `bad_footprint_actual_of_source` uses the three standard axioms. The other six inherit `native_decide` axioms from the finite 6 December certificates. |
| IV-6 | [`Proofs.Dec12.IV6Closure`](Proofs/Dec12/IV6Closure.lean) | Every finite IV-6 level is closed at positive limits (`iv6_level_limit_closed`), so the hypothesis `hClosed` of `Proofs.N61.IV6LimitClosure` is a theorem. Four results that carried it are restated without it. | `presents (· ≤ 1) true R` stays a hypothesis. The least member is not identified with a named ordinal. |
| IV-6 | [`Proofs/Dec12/IV6/`](Proofs/Dec12/IV6) (3 modules) | The simultaneous exact-cap placement behind `iv6_level_limit_closed`, ported from logic-unity commit `bb27316502b6`. | — |
| IV-6 | [`Proofs.Dec12.IV6Core`](Proofs/Dec12/IV6Core.lean) | The signed order-one core is the initial segment below the least member of the IV-6 intersection (`one_row_core`), and `iv6 a` holds exactly when `a` is the least global row-one source of the canonical one-row presentation (`iv6_iff_least_unbounded`). | `epsilonIntersectionMin` is not identified with a named ordinal. |
| IV-6 | [`Proofs/Dec12/IV6Core/`](Proofs/Dec12/IV6Core) (7 modules) | The proofs behind `Proofs.Dec12.IV6Core`, ported from logic-unity commit `5ed3adab2496`, on top of the three modules of `Proofs/Dec12/IV6/`. | — |
| II-6 | [`Proofs.Dec12.II6Segment`](Proofs/Dec12/II6Segment.lean) | Every signed additive core of order at least two contains the whole initial segment below entry ω of the IV-6 intersection (`ii6_signed_core_below_intersection_omega`), and the order-two core type lies strictly above that entry (`ii6_intersection_omega_lt_coreType`). | Whether entry ω itself belongs to the core, and the value of the core type. |
| II-6 | [`Proofs/Dec12/II6/`](Proofs/Dec12/II6) (4 modules) | The finite-level extension test behind `first_source_iff_finite_levels`, ported from logic-unity commit `5ed3adab2496`. | — |
```

Sources for that text, all by reading: the module docstrings of
`DJSupplier.lean`, `IV6Closure.lean`, `IV6Core.lean`, `II6Segment.lean`; the
"Unity commit" line in each ported file (Grep); a directory listing for the
module counts (19, 3, 7, 4). Two things the parent should confirm before
pasting: (a) I did not build `IV6Closure`, `IV6Core` or `II6Segment`, so the
table makes no axiom claim for them and the lead-in says only that each ends
with `#print axioms`, which I read in the three top files; (b) the link to
`notes/original-problems-2026-12-12/HANDOFF.md` — the file exists, I did not
read it.

## 3. Are the two notes now stronger than written?

No. (Reading of the two notes, plus the Grep in section 1.) Neither note
contains a statement conditional on the freeness supplier, so proving it
strengthens nothing in them. Every conditional sentence in both is
conditional on `SourceUnbounded`, which the supplier does not prove — the
supplier is itself an implication whose hypothesis is that statement. In
`III25-Q10-EXACT-FOOTPRINT.md` the sentences are "Assuming `SourceUnbounded`,
for **each** of the ten profiles there are actual q=10 violations at
arbitrarily large ambient widths." and "This is conditional on
`SourceUnbounded`, not an unconditional refutation of the guard or a solution
of the original first-row recurrence."; both stand exactly as written. In
`III25-GUARD-SCALES.md` they are "The implication from a projected seed to
failures at arbitrarily large ambient widths still uses the separate
`SourceUnbounded` hypothesis." and "the lift to actual failures at unbounded
scales still assumes source first-row unboundedness."; both also stand. The
reason is structural: since 7 December the route from `SourceUnbounded` to
actual failures has gone through `Proofs.Dec7.S.tracking_impossible`, which
bounds a row's period by column plus depth and never invokes freeness, and no
module under `Dec8` or `Dec10` takes `DJFreenessSupplier` as a hypothesis.
There is no new form to give for any sentence.

## What failed

- Six of seven restatements carry `native_decide` axioms (section 1). Not
  fixable inside this brief: the axioms live in Dec 6 files I may not edit.
- One compound shell command for listing files was refused by the allow-list;
  I used the file tools instead. No effect on results.

## Files written

- `lean/Proofs/Dec12/DJSupplierDec6.lean` (new, untracked)
- this report

## Single next step

Decide whether the Dec 6 `native_decide` restatements should be cited at all:
build `Proofs.Dec8.III25KernelTrap` and read its `#print axioms`; if
`not_klStep` and `not_bottomQuarterKL` are on the three standard axioms, cite
those for the `KL` refutations, and add an axiom caveat to the
`q10_counterexample_of_source` row of `III25-DJ-SUPPLIER.md`.
