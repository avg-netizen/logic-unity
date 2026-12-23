# Comparison of tapes with one root when the root is not stable

Two new modules `RoadCrossRootBases{Unst,UnstCone}` (namespace `…Calc.Gen.Unst`); no existing module was changed. The comparison of A-R2022 is the scan `BOPath.earlier P xs ys` of two addresses `xs`, `ys` from the root `P`; an address **names** `b` if it leads to a successor tape whose predecessor has rank `b`. `Ready P`: valid, stable, ranked.

**Result.** Stability cannot be left out: a valid root with six rows and rank ω defeats the scan. For valid ranked roots the scan is right (a) if the cone has only finitely many unstable tapes, and this is decidable, and (b) for any two names whose common beginning reaches a stable tape.

## 1. Where the old proof uses stability [read in Lean]

`BOPathSuccessorComparison`, `scan_iff`. Its invariant is that the two tapes at the cursors are nested (one is a prefix of the other). Stability is used in two places:
- `move_right`: a call of the longer tape keeps the shorter one as a prefix (`stable_step_prefix`). Without stability a call by rule 5 completes rows of the common beginning. This is what fails.
- `before_nil`: a proper prefix has a smaller rank than the longer successor tape (`strict_prefix_iff_paid`).

It is not used for the existence of names (`exists_name`) or for the order of siblings. Tapes for a rank are not unique in a cone and need not be; only equal tapes have to have equal ranks.

## 2. The counterexample [Lean]

`limR` = `(0,1,2) (0,1,2,3) (0,1,2,3,4) (3,4,5) (0,2,4,5,6) (0,1,2,3,6,7)`, steps 1, 1, 2, 1, 2, 3. Row 5 is the one that is not completed.
- `limR_valid`, `limR_rank` (rank ω), `limR_unstable`. `limR_call`: call `m` is `rawT (2^(m+1))`, blocks of three rows, unstable, of rank `2^(m+2)` (`rawT_rank`).
- **`stable_needed`**, two failures at this root:
  - the address `1,0^13` names 2 and `0,0,0` names 3, and the scan does not say that the first is earlier (it says "no" in both orders, `scan_misses`);
  - `0,0,0` and `1,0^12` lead to the same tape, and the scan says that the first is earlier (`scan_false_less`).
- **`rows_not_rank`**: this cone has a tape with 14 rows and rank 8 and a tape with 15 rows and rank 7. The first is not completed, the second is.

Reason: the shorter child still has the row that is not completed, while the longer one went through rule 5, so the two cursors stand at tapes that are not nested.

**Is it the smallest?** Not proved. With at most four rows no root can fail: every one passes the test of section 3 [Lean, later: `eight_iff`, `four_fit`]. With five rows exactly eight valid tapes do not pass it; random walks (25 for each root, up to 1500 calls and 400 rows, `five.py`) met no successor tape at all, so no names to compare, and they are **undecided**. Among the 1227 six-row candidates (limit over an unstable tape) only 59 gave two names that could be evaluated; two of them show a reversed pair, `limR` and the one with 4 in place of 3 in the last row.

## 3. The cone of a valid root [Lean]

- **`stable_or_early`**: every tape of the cone is stable, or no call by rule 5 leads to it. (After one call by rule 5 everything is stable, `M_stabilizes`.)
- **`tame_iff`**: the cone has finitely many unstable tapes if and only if no unstable limit tape is reached (`Tame`). Then they are prefixes of the root (`Tame.prefix`). One unstable limit tape already gives infinitely many (`unstable_infinite`).
- So "a stable cone plus finitely many tapes at the start" holds exactly for `Tame` roots. `limR` is not one.
- **`tameB`**, `tameB_spec`: the test. Take rows away at rules 2 and 3 until the tape is stable or another rule applies; the answer is no only at a limit.

## 4. What remains true [Lean]

- **`tame_compare`**: `P` valid, ranked, `tameB P.length P = true`: the old scan is right for all names. `stable_tame`: this contains the stable roots.
- **`common_compare`**: `P` valid and ranked: the scan is right for the names `zs++xs` and `zs++ys` if `zs` leads to a stable tape. So it can fail only where the two addresses part at an unstable limit tape.

## 5. Without ranks [Lean]

- **`earlier_free`**: `P` valid and stable, no rank assumed. If the scan says yes, the walk to the first tape passes a proper prefix of the second (or the second itself before its end). If it says no, the same holds with the two exchanged, or the tapes are equal.
- That the two cases exclude each other is not shown without a rank.
- Validity alone does not suffice: `free_needs_stable`, again at `limR`.

## 6. Why the completed root does not help [Lean]

Replacing an unstable tape by its completed form changes the rank, in both directions:
- `completed_lower`: seven rows, rank 8, completed form rank 4. One more row on the same tape gives a valid tape of rank 4, so **a longer valid tape can have a smaller rank**.
- `completed_higher`: six rows, rank 1, completed form rank 2.
- [computation] `(0,1,2,3,4) (0,1,3,4,5)` (after the two base rows) has rank 4, and its completed form begins with a tape of four rows that is a limit.

A comparison for the remaining pairs would have to compare an unstable tape with a stable one that begins with another completed form. No such program is given here, and none is refuted: the pairs could be decidable in another way.

## 7. Not covered

- The eight five-row roots of section 2; whether every root that is not `Tame` defeats the scan (some have rank 0 as far as computed, and then there are no names).
- A comparison for pairs that part at an unstable limit tape.
- The list of canonical names of A-R2022 (`good`, `canon`, the isomorphism with the ordinals below the rank) for `Tame` roots; only the comparison is extended.
- Primitive recursion of `tameB`.

Files: `scratch/b1.lean` … `b4.lean`, `c1.lean`, `c2.lean`, `assemble.py`, `AxU.lean`; searches `un.py`, `ord.py` (ranks below ε₀, guessed from four calls at limits), `t4.py`, `t8.py` (wrong pairs), `five.py`, `chk.py` (five rows), `t9.py` (completed form against rank); `build-summary.log`.

**Later, 23 December:** the eight five-row roots, the canonical names, the primitive recursion of the test and a comparison for `limR` are treated in `../tame-roots/NOTE.md`. Two of the eight roots do reach successor tapes if they have a rank; the walks of `five.py` were too short to show it.

**Audit, 23 December** (`../audit-15/NOTE.md`): these two have a rank if there is a normal measure, and then five rows are least (`least_five_measure`). Not every root that is not `Tame` defeats the scan, also among those with names (`fit_not_tame`); a weaker sufficient condition is `Sound` (`sound_compare`).

Correction, 23 December, audit 16: the rules are now numbered as in the exposition, section 1 (before: 1, 2, 3 for rules 2, 5, 3).
