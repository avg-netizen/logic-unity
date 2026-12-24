# movers-front: the minimal copies of patterns with moving maps, along every infinite ordinal

Date 2026-12-23. Modules `lean/LogicUnity/CrossRepo/RoadCrossRootMainBenchMfr{Cut,Prog,Front,Ex}.lean`, namespace `MainMfr`. Order and moving maps only; no sums.

**Answer.** The guess is right. For patterns with order and finitely many moving maps, the second score of decision 3 (`Level.Front`) holds along every infinite ordinal α, with one primitive recursive program that gets the pattern and a code of α. No pattern has infinitely many minimal copies, and closed patterns of bounded size are enough.

## Weak, missing, open

1. **The program is a search through a box and cannot be run in practice.** For m seeds the box allows (m+1)^4·(2m+1) exponents and coefficients below 2^m. No example was computed with it. The bound is crude; I did not look for a sharp one. For occurrence alone ω^(m−1) is enough (`along_pow`, older).
2. **This is the second score only.** The first score still fails along every α (`oneMover_not_least`); nothing here makes the level of all patterns with moving maps finished.
3. The worlds are ordinals with their order and nothing else. Maps go from α to α, as in `movers`, and the end of α matters. Points of an iterate other than the critical points are not treated.
4. "Along every α" is for each α one program (`Front`). It is one program for all α only with a code of α as input. The code is a finite list of exponents, or one symbol for all α ≥ ω^ω. For an α that is given in another way nothing is said on how to find the code.
5. Not proved: that the list of `closed_bound` is a program. It is a bound: finitely many closed patterns `filled D P e`, with e in a finite box computed from D.
6. No second reader, no search of the literature, no novelty claimed.

## The three questions

**1. Occurrence.** Decidable along every infinite α (`movers_occ_all`), by one primitive recursive test in the pattern and the code of α (`occursAt_iff`, `occursAt_primrec`). It depends on α only up to ω^ω: all α ≥ ω^ω have the same code.

**2. Minimal copies.** `movers_front_all`: for every f, hf and every infinite α, `(movers f hf).Front α`. `movers_uniform`: one computable F such that for every infinite α, every code a of α and every pattern q the list F (a, q) consists of names of minimal copies, and each copy along α lies above a minimal copy with a name in the list. `front_sound`: the entries are exactly the minimal copies. `front_primrec`: the program is primitive recursive.

How the list depends on α:
- `same_front`: for each pattern D there is a finite list `jumps D` of ordinals below ω^(lev m + 1), computed from D (`jumps_primrec`), and the minimal copies along α depend only on which of them are at most α. So the list can change only at finitely many ordinals.
- `high_front`: from ω^(lev m + 1) on it is constant; m is the number of seeds, `lev m` = (m+1)^4·(2m+1).
- It does change where the pattern occurs (`exD_least`): four seeds, one map with 0 ↦ 1, 3 ↦ 3, a second map with 2 ↦ 3. Along ω·2 the least copy is 0, 1, ω, ω+1; along ω² it is 0, 1, 2, ω. So a minimal copy along a shorter ordinal need not be minimal along a longer one, and two worlds can disagree on a pattern that has a least copy in both.

**3. A counterexample does not exist.** That the minimal copies are finitely many was known for every well-order (`minimal_finite`). `closed_bound`: for α > 0 each copy of D along α lies above the restriction to D of the least copy of a closed pattern `filled D P e`, which contains D and occurs along α; e has at most `size m` entries, all below `lev m`, and both numbers depend only on m.

## The proof

A copy is given by its m gaps. Each gap is a sum of powers of ω, so all gaps together are a list of levels, one for each exponent, with m coefficients each. A copy is described by finitely many inequalities between sums of neighbouring gaps, and an end condition.
- `cmp`: whether such an inequality holds depends on the coefficients and the order of the levels, not on the exponents. Read from the top, the first level with different sums decides; a gap with a term at a level absorbs the lower terms before it.
- `keep`: a level matters for an inequality only if it decides it or absorbs something. That happens at most 1 + 2m times for each inequality, so all other levels can be left out.
- `le_cut`: the coefficients of gap t can be cut at 2^t, since 2^t is more than all earlier cut coefficients together. This is the older argument along ω (`cut_copy`), on each level.
- `num_le`: the exponents that are left can be replaced by 0, 1, 2, ….
- All three steps make every gap smaller or keep it. The end condition ρ j + (α − ρ i) ≤ α says that (ρ j − ρ i)·ω ≤ α − ρ i, so it survives when gaps get smaller (`gap_absorb`). This is why the bound does not depend on α (`reduce`).
- `cop_iff`: a small copy is a copy along α iff a finite condition without α holds and α is at least each of finitely many ordinals, i + 1 and i + ω^(x+1). This gives the program and `jumps`.

**On a closure.** This work gives none: the closed patterns in `closed_bound` are those of `fill`, chosen for each copy.

## Checks

- Official build of the four modules: 3686 jobs, exit 0, no `sorry`. All main theorems use at most `propext`, `Classical.choice`, `Quot.sound`.
- Kernel replay of the four modules with `leanchecker`: exit 0.
- [computation] `scratch/fronts.py` tries patterns with one map: on 4 seeds, with ordinals below ω³ and coefficients at most 3, no list of minimal copies changed between ordinals along which the pattern occurs (14 ordinals tried). This is no proof; I have no example with one map. With coefficients at most 2 the script reports changes that come only from its own limit.
- `scratch/{Cut,Prog,Lev,Ex}.lean` are the drafts of the modules (`Lev` is `Front`).

## Suggested text for ROADMAP.md (not edited by me)

(a) In the paragraph on `Level.Passes`. Old:

> along ω they have the second score (`movers_front`).

New:

> along every infinite ordinal they have the second score, with one primitive recursive program for all of them that gets the pattern and a code of the ordinal (`movers_front_all`, `movers_uniform`) [Lean, not audited]; the list can change with the ordinal, at finitely many computed places (`same_front`, `exD_least`).

(b) In the row on one measure. Old:

> which patterns occur depends on the order of the indices (`not_along_nat`).

New:

> which patterns occur depends on the order of the indices (`not_along_nat`), and is decidable along every infinite ordinal (`movers_occ_all`).

`../benchmark-test/NOTE.md`, table, row "One mover": the entries "other α: open" (occurrence) and "a program is open" (minimal copies) are settled by `movers_occ_all` and `movers_front_all`.
