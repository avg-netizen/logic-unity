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

# Part 2. Order and addition

**Status.** The club filter on a regular uncountable θ decides every relation with a first-order definition from < and + . The points of all iterates without parameters have finite names with a primitive recursive normal form and comparison. The guess that every such point is a sum of seeds and a constant is wrong. Recovery of the shifts now holds without labels, from four conditions.

Modules, prefix `RoadCrossRootMainMeasSum`: `Game`, `Order`, `Def`, `Fn`, `Name`, `Comp`, `Rec`, `Fin`; namespace `LogicUnity.CrossRepo.MainMeasSum`. Official build passed (`scratch/build-summary-2.log`, 3674 jobs, and for `Fin` `scratch/build-summary-3.log`). Audit `scratch/AxSum.lean`: 283 declarations, at most `propext`, `Classical.choice`, `Quot.sound`.

## 2.1 Wrong, weak or missing, first

- **"Every point is a sum of seeds and a constant" is false** (`mul_not_plain`): seed·ω is a point, the least z > 0 with seed + z = z. The right terms are seed·ω^δ and ω^δ with δ < ω^ω.
- **Order and sums do not recover the shifts**, not even if 1 and every seed are fixed (`raise_map`). My plan was to recover them from sums and the maps x ↦ x·ω^(ω^j); this is false too: seed ↦ seed·ω keeps all of these and 1 (`later_map`). The closed points are needed in addition.
- **The recovery theorem uses infinitely many maps, one for each j.** Finitely many do not suffice, even with the order kept and all seeds fixed (`finite_not_enough`, module `Fin`): send ω^k to ω^(k+1) in the exponents for all k from the given bound on.
- **No quantifier elimination.** The class of relations is defined by types of a finite game. That it contains all relations definable from < and + follows from its closure properties [Lean]; that it contains no others is standard and not checked [hand].
- **Parameters.** The club filter also decides the relations with parameters below θ (the sections in `sumDecided`), but the names cover only points without parameters.
- **Not repeated here:** the theorems on patterns of points of `../measure-calculus/NOTE.md` (occurrence, least copy, agreement between ω and longer orders).
- **No large cardinal is used.** Every theorem holds for each regular uncountable θ, for example ω₁. The club filter is a measure only for this class of relations. Nothing is said about multiplication of two variables or about membership.

## 2.2 The class of relations [Lean, `Game`, `Order`]

`tp κ k t` is the type of a tuple t of ordinals below κ for k moves: for k = 0 the order and the sums within t, for k + 1 the set of the types for k moves of the tuples (t, y), y < κ. For each k and length there are finitely many types (`T_finite`). `sumRel θ n` is the set of n-ary relations on θ that respect the types for some k. It contains < and the graph of + (`add_mem`) and is closed under Boolean operations, change of variables and quantifiers.

| Theorem | Statement |
|---|---|
| `prod` | the type of x·q + b follows from the type of b below x and the type of q |
| `small` | for a limit of exponents, the types at zero are reached from some exponent on |
| `generic` | for almost all x the type of (s, x) depends on the type of s only; "almost all" is a tail of the fixed points of x ↦ ω^x |
| `sumDecided` | **the club filter decides the class, and the class is closed under "for almost all x"** |
| `plus`, `plus_choice`, instance `WellFoundedLT` | the structure with a measure, definable choice, well-ordered iterates |

So the full theory of (θ, <, +) was not needed.

## 2.3 Constants and points [Lean, `Def`, `Fn`, `Name`]

| Theorem | Statement |
|---|---|
| `isolated_lt`, `const_iff` | the constants of the structure are exactly the ordinals below ω^(ω^ω) |
| `mul_fn` | x ↦ x·c is a function of the structure for each c < ω^(ω^ω) |
| `block` | almost everywhere a function of the structure has the form f(s, x) = x·c + g(s), with c < ω^(ω^ω) and g a function of the structure |
| `all_named` | **every point of every iterate has a name**: a finite list of terms seed·ω^δ and ω^δ, δ < ω^ω, that stands for their sum |

A term is a name of the calculus for the order (`MainMeasCalc.Nm`), read as an exponent, because seed·ω^δ = ω^(seed + δ).

## 2.4 Normal form and comparison [Lean, `Comp`]

`nrm` puts each term in normal form and drops a term before a larger one. `cmp` compares the normal forms from the left.

| Theorem | Statement |
|---|---|
| `pt_eq_iff` | two names have the same point iff they have the same normal form |
| `nrm_iff` | a name is normal iff its terms are normal and do not increase |
| `cmp_iff` | **the comparison is right in every iterate**, for every θ and every linear order of the indices |
| `nrm_primrec`, `cmp_primrec` | both are primitive recursive if the order of the indices is |

`scratch/SanitySum.lean` evaluates both on eight small names, with the expected results.

## 2.5 Shifts and recovery [Lean, `Rec`]

`ext_name`: a shift renames the seeds in the names. `Closed p`: for all j and all q < p, q·ω^(ω^j) < p. `closed_iff`: these points are 0, 1 and the seeds. So the set of seeds is described inside the iterate, by infinitely many formulas.

`recover_plus`: a map g between iterates is a shift of the seeds **iff** it keeps (a) sums, (b) all maps x ↦ x·ω^(ω^j), (c) the point 1, (d) closed points. That g keeps the order is a consequence. Of these, (b), (c) and (d) cannot be left out, even for maps that keep the order:

| Left out | Map that keeps the rest and is not a shift |
|---|---|
| (b) | `raise_map`: δ ↦ ω·δ in the exponents; all seeds stay fixed |
| (c) | `bottom_map`: 1 goes to a new first seed |
| (d) | `later_map`: seed ↦ seed·ω |

Whether (a) can be left out for maps that keep the order was not examined.

## 2.6 Kernel check

`leanchecker` through `tools/bigrun.sh`: `MovOrd` and `MovDeg` exit 0, peak 3803 MB (`scratch/kernel.log`). The other nine modules wait for the shared lock at the time of this commit.

# For the roadmap

- Row "One measure", Has: "for order and addition on θ: the club filter decides all relations definable from < and + (`RoadCrossRootMainMeasSum*`: `sumDecided`); finite names for all points without parameters, primitive recursive normal form and comparison (`all_named`, `cmp_iff`, `cmp_primrec`); the shifts are recovered from sums, the maps x ↦ x·ω^(ω^j), 1 and the closed points (`recover_plus`) [Lean]".
- Same row, on patterns: "some patterns with one mover have no least copy along any infinite well-order (`one_mover`); along ω the finite list of minimal copies is primitive recursive (`minCopies_iff`, `minCopies_primrec`); which patterns occur along ω^r is decided for each r (`occursPow_iff`), and differs between ω^r and ω^(r+1) (`powers_differ`) [Lean]".
- Lacks: "patterns of points for the structure with addition; the same for a structure with membership; occurrence along ordinals between powers of ω".
- In the completion test: "unique least copy" fails for one mover. A test that can be met is "a computable finite list of minimal copies".

# Next

Patterns of points in the structure with addition. A pattern is a finite set of names with order, sums and the closed points. Questions: which patterns occur in the iterate along ω, is there a least copy when no map is asked for, and do all infinite index orders carry the same patterns? The names and the comparison of part 2 are the tools; the seeds behave as in the calculus for the order, but sums tie points with several seeds together, so the reduction to one seed per point is lost.
