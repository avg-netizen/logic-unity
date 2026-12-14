# R_n extent correspondence: a forced jump at the first unit limit

**Continuation (2026-12-14, `0f581e1`):** The [proved gap reduction](I1-RN-GAP-REDUCTION.md)
discharges the separate low-realization supplier through a semantic pure-R₁
bridge, finite low chains, and initial reduct agreement. The numerical
first-target bound remains explicit. The interfaces below record the original
first milestone.

2026-12-14. Candidate A. Completed general-law task; checked in Lean.
Module: `lean/LogicUnity/CrossRepo/RnExtentContinuity.lean`.
Companions: `I1-RN-EXTENT-GAP.md`, `I1-RN-EXTENT-SUCCESSOR.md`.
Current checkpoint: A-R1006, including its distinction between the equational
top law TP-D and the order-only law TP-ord.

## Result

The exact level-one extent calibration has supremum epsilon_0 along the
expanded fundamental sequence of p_ep. An order-2 image containing a strict
row-2 edge has least extent at least epsilon_0·(omega+1), assuming the explicit
first-pair target bound. Thus retaining the level-one forest extents creates
a strict jump at the first unit.

This does not refute TP-ord. A strictly increasing calibration can jump at a
limit. Nor does it refute every notion of compatibility with E: the existing
level-one principal-sum calibration is already discontinuous at omega, where
P(omega)=omega+1. The theorem addresses the additional, specific demand that
the image of this unit have extent equal to the supremum of the unchanged
forest extents.

## 1. The level-one supremum is now proved

The general theorem `iSup_principalSum_eq_epsilon` states:

$$
\sup_n a_n=\varepsilon_0
\quad\Longrightarrow\quad
\sup_n P(a_n)=\varepsilon_0
$$

for a sequence of normal ONote notations with each represented ordinal below
epsilon_0. The proof uses two existing R1Calculator laws:

- `repr_le_principalSum`: a normal ordinal is at most its principal sum.
- `principalSum_lt_principal_bound`: the principal sum preserves every strict
  additive-principal bound, applied to omega^epsilon_0=epsilon_0.

This is a squeeze argument, not an assertion that P is a normal function.

For the concrete forest sequence, the module converts the existing snoc-based
`F` syntax to the existing cons-based R1Calculator forest syntax, retaining
ordered concatenation. `toUp_weight` proves equality of their ordinal weights.
This is a list-convention conversion within the level-one bridge.

Define

$$
F_m=\operatorname{PhiW}(2^{m+1}-1),
\qquad e_m=P(\operatorname{weight}(F_m)).
$$

`forestExtent_eq_greedy` identifies these values with the actual level-one
greedy extents above cut zero. Their minimality is the existing
`Forest.minimum_extent` / `bridge_level1` theorem. The new theorem
`iSup_forestExtent_PhiW_fund` proves

$$
\sup_m e_m=\varepsilon_0.
$$

It uses the previously checked `TowerE.iSup_PhiW_fund` for the ranks.
The module does not construct a new map intertwining literal E operations.

## 2. What a strict row-2 edge forces

Let P be a coverable finite positive diagram, with a strict row-2 edge i<j,
and let d be a designated point at or above j. Assume

`PairTargetsAbove rows (epsilon_0·(omega+1))`.

Then `RnExtentGap.pairTarget_le_leastVal` gives

$$
\varepsilon_0(\omega+1)\leq\operatorname{leastVal}_R(P,d).
$$

The new `strict_unit_extent_jump` combines this with the exact forest
supremum:

$$
\sup_m e_m=\varepsilon_0
<\operatorname{leastVal}_R(P,d).
$$

The result requires only the pair-target hypothesis and coverability. No
supplier saying that row-2-free diagrams realize low is needed for this
pair-containing case.

With the additional `LowWithoutSecond rows epsilon_0` supplier and
order-respecting row 2, `no_epsilon_extent_limit` rules out every finite
positive diagram with this least maximum, even one with no strict row-2
edge. This is the conditional extent-gap theorem applied to the concrete
forest sequence. Both semantic suppliers remain hypotheses.

## 3. Consequence for the proposed bridge

A-R1006's concrete unit image K has least top
epsilon_0·(omega+1), under its named literature inputs. The theorem proves
that this value is strictly above the supremum of the old level-one
forest extents. There is no contradiction: the order-only calibration
may jump there.

The isolated-successor law remains exact after the jump: the next free
root adds one on both sides, as in K0. What remains unbuilt is a natural
normal-form translation at limit rows, together with the comparison theorem
needed for TP-ord. Neither the successor law nor the present limit
calculation supplies Carlson's core, isominimality, WQO, or categoricity to
Candidate A.

## 4. Validation and grades

The complete module compiled with Lean 4.32.0-rc1 against the existing
package artifacts; compiler exit code 0. The five displayed axiom audits
(`iSup_principalSum_eq_epsilon`, `forestExtent_eq_greedy`,
`iSup_forestExtent_PhiW_fund`, `strict_unit_extent_jump`,
`no_epsilon_extent_limit`) reported only `propext`, `Classical.choice`,
and `Quot.sound`. The compiler reported two unused simp-argument lints;
there were no proof errors.

Grades: the ordinal and forest-supremum laws are Lean theorems without
external suppliers. The pure-R_2 application retains the first-pair bound
and, for the all-diagram variant, the low-realization supplier as explicit
hypotheses. No `sorry`, custom axiom, or `native_decide` occurs.
