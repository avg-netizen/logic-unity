# I-1 / R_n — Anchored minima and finite serial composition

Date: 2026-12-14. Completed task. Grade: Lean, standard axioms only.

## Theorem and scope

`RnSerialMinima.lean` extends the common-top positive-cover theorem to every
finite nonempty serial composition of nonempty common-top blocks. Each block
may impose arbitrary row-one constraints. Its proper row-two requirements
must end at that block's greatest point. Different blocks have different
row-two targets. The sum introduces no positive cross-block resemblance
requirements; the strict carrier order still places every earlier block
before every later block.

The semantic hypotheses are `presents allowed additive rows`, `allowed 1`,
`allowed 2`, and coverability of the stated finite diagram. The theorem is
valid for richer signatures and for an additive presentation as well as for
pure R2. It neither supplies coverability for an arbitrary inconsistent
input nor treats an absent positive requirement as a negative assertion.

Define `CovAbove rows P a f` as a positive cover `f` of `P` such that
`a < f i` for every coordinate. Let `minimumAbove rows P a` be the vector
of independently minimized coordinates among those covers. Then:

* Every coverable common-top block has a pointwise least cover above any
  anchor for which a cover exists.
* The same statement holds for every finite serial composition of such
  blocks, both with and without an anchor.
* These pointwise least covers are unique, and equal the corresponding
  coordinate-minimum vectors.
* For serial diagrams `P`, `Q`, greatest index `d` of `P`, and a coverable
  ordered sum, the whole vector satisfies the constructor formula

  `minimumMap (P + Q) = joinMap (minimumMap P)
      (minimumAbove Q (minimumMap P d))`.

This is a simultaneous-minimum constructor law, not merely a least-maximum
existence result. It retains all points in both blocks. The previously
proved finite free-tail theorem applies to every resulting serial diagram.

## Explicit construction

`sumPat P Q` has carrier `Fin (P.n + Q.n)`. The two carrier injections are
`Fin.castAdd Q.n` and `Fin.natAdd P.n`. A required row-one or row-two pair
belongs to one block and is exactly that block's requirement under its
injection. `joinMap` concatenates label vectors. `cov_joinMap` requires
positive covers of both blocks and strict separation of all left labels
from all right labels. Conversely, every cover of the sum restricts to
covers of both blocks and supplies that strict separation.

`Serial` is the finite inductive closure of nonempty common-top blocks
under `sumPat`. It includes arbitrarily many wrapped units
`pairWithRoots m`, with independent wrapper lengths, and permits arbitrary
row-one constraints inside each block. This is larger than one common-top
block followed by free points. It does not include new resemblance edges
between different blocks or general Candidate A limit-row placement.

## Proof idea and dependency boundary

The new step is parameter-preserving reflection. A finite signed atomic
diagram records a cover together with its anchor. Reflection fixes the
anchor as a parameter below the reflecting source, so the reflected cover
remains strictly above it. If a coordinate minimum reached beyond its own
least top, a top-minimizing cover would reflect below that coordinate,
contradicting its lower-bound property. Right convexity preserves every
required row-one edge. The relative cap then forces source-minimizing
covers to minimize each common row-two top as well.

For composition, minimize the left block first. Every cover of the whole
sum witnesses a cover of the right block above the new, smaller left top.
Minimize the right block relative to that anchor. Each constructed left
coordinate lies below the corresponding coordinate of every whole cover;
the same is then true on the right. Induction proves finite closure.

Dependencies are the preceding `RnTopTargetMinima` results and Lineages'
finite-diagram reflection semantics. No numerical first-pair assumption,
ordinal classification, generalized isominimality axiom, or independent
minimum supplier is added.

## Public interfaces

* `CovAbove`, `minimumAbove`, `minimumAbove_attained`, `minimumAbove_le`,
  `anchor_lt_minimumAbove`, `minimumAbove_strictMono`, `minimumAbove_mono`.
* `coverAbove_reflect_below`, `minimumAbove_preserves_first`,
  `minimumAbove_row_cap`, `isLeastAbove_of_secondTargetsTop`.
* `sumPat`, `joinMap`, the two block `PCov` injections, `cov_joinMap`,
  `cov_sum_left`, `cov_sum_right`, `cov_sum_separated`.
* `isLeast_sum_of_isLeastAbove`, `isLeastAbove_sum_of_isLeastAbove`,
  `isLeast_sum_commonTop`, `minimumMap_sum_commonTop`.
* `Serial`, `serial_minimumAbove_isLeast`, `serial_minimumMap_isLeast`,
  `serial_minimumMap_sum`.

## Verification

The module and `verification/i1/RnSerialMinimaAudit.lean` were freshly
rebuilt with Lean 4.32.0-rc1 using the existing dependency caches. The gate
checks 12 typed examples and 31 required public theorem interfaces, and
checks the transitive axioms of all 41 theorem declarations in the task
namespace, including generated declarations. Only `propext`,
`Classical.choice`, and `Quot.sound` occur. Both builds completed without
warnings or errors. The source scan found no `sorry`, `native_decide`, or
new axiom declaration. Frozen source hashes and exact commands are in
`lean/verification/results/rn-serial-minima-20261214.json`.

This is a focused rebuild, not a full-project rebuild. No upstream source
or dependency cache was written through an overlay symlink.

## Remaining obligations and programme implications

This advances the compositional isominimality part of components 3 and 6:
multiple proper row-two targets now have a proved general vector law.
`minimumAbove` and `minimumMap` remain noncomputable ordinal definitions.
The theorem itself is not an ordinal comparison algorithm and does not
identify any numerical block coordinate. An actual Candidate A encoder,
its rank/value comparison, full target coverage, exact signed signatures,
cross-block resemblance interactions, and a general limit-row constructor
retain their separate obligations. The original II-3/II-4/II-6/II-7
contracts are unchanged.
