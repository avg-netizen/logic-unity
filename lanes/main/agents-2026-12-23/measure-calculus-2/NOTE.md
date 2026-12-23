# Stage 3: patterns with moving maps, and the calculus with addition

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-measure-calculus-2`. Continues `../measure-calculus/NOTE.md`. No existing module and not ROADMAP.md was changed.

# Part 1. Patterns with moving maps

**Status.** Least copies fail already for one mover, along every infinite well-order. In their place there is a finite list of minimal copies; along ω a primitive recursive program computes it. Which patterns occur along ω and along each ω^r is decided by primitive recursive tests, and each power of ω carries patterns that the one before does not.

Modules, prefix `RoadCrossRootMainMeasMov`: `Ord`, `Deg`, `Nat`, `Prog`; namespace `LogicUnity.CrossRepo.MainMeasMov`. Official build passed, 3671 jobs (`scratch/build-summary.log`). Audit `scratch/AxMov.lean`: 136 declarations, at most `propext`, `Classical.choice`, `Quot.sound`.

## 1.1 Wrong, weak or missing, first

- **No least copy with one mover.** Nine seeds, 0 ↦ 3, 3 ↦ 5, 4 ↦ 7, 5 ↦ 8. Along every ordinal α ≥ ω there are copies, and no copy is pointwise below all others (`one_mover`). Along a finite order there is no copy (`omega_le`).
- **The finite list is Dickson's lemma and says nothing about movers.** `minimal_finite` holds for any set of m-tuples from a well-order. What is special to movers is the bound along ω (`cut_copy`).
- **The bound is not shown to be sharp**, and the program searches a box with 2^(m·m) tuples. It is a proof of computability, not a usable program: for m = 4 it did not finish in 100 seconds.
- **Ordinals that are not powers of ω:** there is no test for a given α between two powers. Each pattern has a least ordinal (`threshold`), but no program for it is given. It need not be next to a power: for `double` it is ω·2.
- **Minimal copies along ordinals above ω** are finitely many, but no bound or program is given.
- All this concerns increasing maps of index orders only. The measure enters only through `moves_iff`, so no theorem has a large cardinal hypothesis.

## 1.2 Reduction to the indices [Lean, `Ord`]

`moves_iff`: a copy of a pattern of points with movers is a copy of its seeds with the movers between the seeds, provided each mover keeps constants and distances. `Ext G ρ` says that the seeds stand at the indices ρ and each partial map G a is part of an increasing map of the index order into itself. `Along α G`: this is possible along α.

| Theorem | Statement |
|---|---|
| `extend_iff`, `ext_iff` | finitely many pairs of ordinals below α belong to one increasing map α → α iff no pair goes down, no distance shrinks, and no end piece α − x shrinks |
| `along_mono` | a pattern that occurs along α occurs along every β ≥ α |
| `along_pow` | a pattern of at most r + 1 seeds that keeps the order and moves no seed down occurs along ω^r |
| `threshold` | so it has a least ordinal, at most ω^r, and occurs exactly from there on |
| `tower_iff` | r + 2 seeds with r movers that occur along α iff α > ω^r; so ω^r and ω^(r+1) carry different patterns (`powers_differ`) |
| `double_iff` | five seeds, one mover: occurs along α iff α ≥ ω·2 |
| `minimal_finite` | along every well-order: finitely many minimal copies, one below each copy |

## 1.3 Which patterns occur along ω^r [Lean, `Deg`]

`pow_iff`: a pattern occurs along ω^r iff it keeps the order, moves no seed down, and the gaps between neighbouring seeds can be given numbers below r with the following property, for each mover with i ↦ j, i' ↦ j', i < i', i < j. Either some gap between j and i' has a larger number than all gaps between i and j; or some gap before j', and after both j and i', has a number at least that of every gap between i and i'. The number of a gap is the exponent of its leading power of ω. The theorem holds for r = 0 too.

`omega_iff`: for r = 1 this says that no mover fixes a seed and moves an earlier one.

## 1.4 Along ω [Lean, `Nat`, `Prog`]

| Theorem | Statement |
|---|---|
| `nat_occurs_iff` | which patterns occur; the indices 2^i − 1 always give a copy if there is one |
| `cut_copy` | below every copy lies a copy with the i-th seed below 2^i: cut the gap after seed i at 2^i |
| `minimal_bound` | so every minimal copy has its i-th seed below 2^i, for any number of movers |
| `occurs_iff_copy`, `occurs_primrec` | the test for occurrence along ω is right and primitive recursive |
| `occursPow_iff`, `occursPow_primrec` | the same for ω^r, with r as input |
| `minCopies_iff`, `minCopies_primrec` | the list of all minimal copies along ω is right and primitive recursive in the pattern |

What is used for the list: the bound of `cut_copy` and a finite search. Dickson's lemma is used only for `minimal_finite` and `minCopies_below`.
