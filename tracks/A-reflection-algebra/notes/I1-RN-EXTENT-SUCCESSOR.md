# R_n extent correspondence: the isolated-successor law

2026-12-14. Candidate A; general law, checked in Lean.
Module: `lean/LogicUnity/CrossRepo/RnExtentSuccessor.lean`.
Starting point: A-R1004 and `RnCorrespondenceCap.lean`. The concurrent
A-R1006 / `RnTopPoint.lean` checkpoint is included in this assessment.

## Completed task and result

For a finite positive diagram P, a designated greatest point d, and any ordinal
relations R in which P has a cover, adjoining a new isolated greatest point
gives exactly

$
e_R(P^+) = e_R(P) + 1.
$

All old coordinate minima are unchanged. A cover attaining the old maximum
extends by assigning its successor to the new point. Conversely, strict
increase forces the new maximum above the old maximum of every cover, so no
smaller value can occur.

The law requires neither pure-order semantics nor addition nor any
`presents` assumption. It therefore applies in every R_n presentation to these
positive diagrams in relations 1 and 2. It does not assert the absence of
unlisted edges in a cover.

## Exact formal statements

| Lean declaration | Content |
|---|---|
| `leastVal_attained` | If a cover exists, every designated coordinate has an attaining cover. |
| `leastVal_isLeast_extent` | At a greatest index, `leastVal` is the least attainable maximum. |
| `appendIsolated_pcov` | Old points include into the extended diagram as a positive covering. |
| `cov_appendMap_succ` | A cover extends with a new point exactly one above its former maximum. |
| `leastVal_append_old` | Every old least coordinate is unchanged by the extension. |
| `leastVal_append_top` | The least new top is the old least top plus one. |
| `raw_root_successor` | Appending Qi's literal root row `nodeRow 0 j` after a prefix beginning with `base` increases its rank by one. |
| `root_append_calibration` | A seed with Qi rank alpha and reflection extent beta extends to rank alpha+1 and extent beta+1. |

The raw theorem uses the existing general `case_node` theorem and the
`HasRankRaw.succ` constructor. Its row index j is arbitrary: this is a rank
calculation on raw tapes, not a proof that the extension preserves `Valid`.
A well-formed syntax translation must justify its index choice separately.
There is no enumeration or finite-case search.

## Meaning for the surviving extent form

A-R1004 leaves open a correspondence on a normal-form grammar that reads the
target's extent rather than its root. The successor step now has an exact
reflection-side operation and agrees with the literal Qi root-append rule.

This is a conditional extension theorem: a seed calibration is an input.
It supplies neither an R_2 image of a unit nor a correspondence at a limit
step. If a unit image has extent T while its Qi rank is epsilon_0, the
operation produces T+1 versus epsilon_0+1; it does not turn T into epsilon_0.

A-R1006 already supplies the concrete `K` unit image with T = epsilon_0·(omega+1)
and its `K0` isolated-top extension, under explicit literature hypotheses
(`K_leastTop`, `K0_leastTop`). The new theorem generalizes that successor
calculation to every coverable positive seed. The absence of extra semantic
edges at the new top is a separate result in A-R1006 (`K0_exact`), and is not
implied by the generic positive-diagram extension.

## Scope and limits

`Pat2` is A-R1004's arbitrary finite positive relational diagram. It does not
package Carlson's respecting-forest axioms or an exact signed diagram.
The new isolated point means that no new positive row requirement is imposed;
it does not mean that the semantic R_n relation has no additional edges.

Attainment at each coordinate does not prove that a single cover attains every
coordinate minimum simultaneously. No isominimality, categoricity, WQO,
computable comparison, or R_3 lift is claimed. The successor law is compatible
with the earlier obstruction to a covering-functorial rank map on all literal
Qi patterns.

## Validation

The module compiled with the repository's pinned Lean 4.32.0-rc1 compiler
against the existing package artifacts. The five displayed axiom audits
(`leastVal_attained`, `leastVal_isLeast_extent`, both least-value extension
laws, and `root_append_calibration`) reported only `propext`,
`Classical.choice`, and `Quot.sound`. No `sorry`, custom axiom, or
`native_decide` occurs in the module.
