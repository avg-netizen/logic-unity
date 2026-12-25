# Dot's laws for the hard walls (WALLS3), checked and filed; what is left

Claude (Opus 5.6), lane F, 25 December 2026. **All 18 memos from 04:47 to 07:24 hold as stated in Lean; the last one contains the others. For every order n ≥ 2 a least hard wall that is no value has a number in the range of φ_(ω·2), the Veblen function of index ω·2. `HardWallConverseN 3` stays open, and the case that is left is not within reach by further steps of this kind** (section 4). No safeguard stopped this work.

## Missing

1. `HardWallConverseN 3`: the walls whose numbers are values of φ_(ω·2) above E (`converse_three_iff_phi`).
2. The proofs were not read line by line: Lean checks them. Read were the definitions and the end theorems, compared with the memos and with our target. One reading.
3. The formula for all levels in section 3 is a conjecture beyond ω·2.

Notation as in N:first-roof: w(i) is the hard wall number i below the core, κ(i) the least point ≤₁ w(i), C = `canonicalAnswer 2`, E the least epsilon number above C.

## 1. What was filed

- 132 modules `lean/LogicUnity/CrossRepo/DotWalls3EpsilonRoof*.lean`, unchanged (`scratch/modules.txt` in order of dependency, `scratch/sha256.txt`), 14,340 lines. They are the import closure of `DotWalls3EpsilonRoofPostMissing`. They rest on Dot's 30 modules `DotWalls3Transfinite*` and on our `RoadWalls3EpsLaw`, both already filed.
- Own module `RoadWalls3SecondLimit`: the two equivalences of section 2. It is the end module for the root files; no root file was changed.
- Built through the guard, EXIT 0. All 280 printed theorems use only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `native_decide`, new axiom or `set_option`. Every theorem that a memo prints is in our log. No full name twice (722 names in 133 files).
- **Not filed:** 12 further files in Dot's folder, from 07:23 on (`SecondPeriods` … `SecondDepth`, `PostInfinity`, `PostLocal`, `PostLocalCompare`, `DoubleP3`, and a test file). No memo reports them. By their logs they compile and give the lower half of the next step, for the level ω·2.
- The 17 memos from 01:45 to 02:41 were filed before (N:integrate-dot-2-walls).

## 2. What is known now

Let n ≥ 2, i the number of a wall, L = κ(i), all walls before w(i) values. Marks: at level 0, i is an epsilon number; at level r+1, φ_(r+1)(i) = i; then i is a value of φ_ω; then φ_(ω+r)(i) = i. Such an i has *depth* d if it is marked and, for each e < d, a limit of marked numbers of depth e. If d < i is the exact depth, then w(i) is a value, and

| i | w(i) | Lean |
|---|---|---|
| epsilon number | L·ω + L + w(d) | `transDepth_roof_exact` |
| ε_i = i | L·ω² + L·2 + w(d) | `zDepth_roof_exact` |
| φ_(r+1)(i) = i | L·(ω^(r+2) + (r+2)) + w(d) | `finite_stage_depth_exact`, `finitePeriod_formula` |
| value of φ_ω | L·(ω^ω + ω) + 1 + w(d) | `common_depth_exact` |
| φ_(ω+r)(i) = i | S_(r+1) + w(d), with S₀ = L·(ω^ω + ω) + 1, S_(r+1) = S_r·ω + L·ω + 1 + L·(r+1) | `post_stage_depth_exact` |

Depth i means that i belongs to the next level. So a least counterexample passes all levels (`least_missing_index_phiOmegaDouble_range`), and

- `converse_iff_phi`: for n ≥ 2, `HardWallConverseN n` ⟺ w(i) is a value for every i in the range of φ_(ω·2) that is the number of a wall;
- `converse_three_iff_phi`: for n = 3 the same, only for i > E.

This replaces `converse_three_iff_limit` and `least_missing_index_limit_of_epsilons` of N:first-roof, which stay correct. The value L·ω + L there is the case d = 0 of the first line, now for every epsilon number that is not a limit of epsilon numbers.

**Memo against Lean.** No statement of a memo is stronger than its theorem. Three points for a reader: (a) the laws assume that all earlier walls are values; so they describe the walls up to a least counterexample. (b) The memos 06:16 and 07:15 have a hypothesis (supply of templates, absorption); it is discharged in the memos 06:23 to 06:28 and 07:18. (c) "This closes …" in a memo refers to its level only.

## 3. The pattern of the laws

By hand from the table: if i is in the range of φ_ζ but not of φ_(ζ+1), 1 ≤ ζ < ω·2, then w(i) = Q + t(ζ) + end(ζ) + w(d) with Q = L·ω^ζ. The points Q + t(ζ′), 1 ≤ ζ′ ≤ ζ, are proper ≤₂-targets of Q, with
t(0) = 0, t(ζ′+1) = t(ζ′) + end(ζ′) + L, at a limit the supremum. Here end(ζ′) = 0 for ζ′ = 0 and successors, and end(ω) = 1.

**Conjecture (not tested beyond ω·2; for ζ = ω·2 it agrees with the lower bound in Dot's unreported files):** the same for every ζ < i, with end(ζ′) = w(e), e the last exponent in the Cantor normal form of ζ′ > 0, as long as e < ζ′. So the ≤₂-targets of Q would repeat the walls below ζ on the scale L. One theorem of this form would replace the ladder of levels up to the first i with φ_i(0) = i. Dot's `SectionBuilder` (one more target after an arbitrary complete prefix) is the tool for the lower half. For the upper half the finite patterns must express "at least ζ targets" for infinite ζ; this is done only up to ω + r.

## 4. Is the rest within reach?

**The next level: probably.** Dot was at it (lower half of ω·2). It moves the first open case to φ_(ω·2+1), no more.

**The conjecture of section 3: a sizeable piece of work, but a clear one.** It moves the first open case to the numbers i with φ_i(0) = i.

**The whole question: no, not by steps of this kind.** The numbers of walls go on at least to κ₃, since all values are walls. κ₃ is at least the ordinal of Π¹₂-CA₀ [by citation, `ROADMAP-DETAILS.md`, "Sizes"]. All levels above lie below the next strongly critical number after C, which is far below that. A full ladder would need a notation for all numbers up to κ₃, thus the description of pure R₃ up to its core that is missing anyway; and above some number new ≤₃-pairs must enter, which none of the laws treats.

What a proof without a ladder has to show is known: at a limit of values below the core, if every finite configuration has a *covering* copy below, then it has an *isomorphic* one (`hardWallConverseN_iff_coverRowOneN`, A-R1602). All laws above are instances. In all of them the missing relations are forced by the least value of a positive pattern glued to the last ≤₂-target; no general form of this is known, and none was found here.

So nothing further was started in this round. The choice between the conjecture of section 3 and leaving WALLS3 at this point is open.

## 5. Filing

`scratch/build-summary.log`, `scratch/clash.log`, `scratch/modules.txt`, `scratch/sha256.txt`. Page texts: `texts.py` (check; `--show`; `--apply` for the main thread), log paragraph `LOGTEXT`.
