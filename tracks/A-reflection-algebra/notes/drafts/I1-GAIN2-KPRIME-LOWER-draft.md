# Evaluating the K′ descendants in A-R1059

2026-12-15 · Lean proof guide for `Gain2KPrimeLower` (A-R1064).

In Lx = mark kf (copy nil P1), the unit P1 = unit nil (mark nil nil)
contributes zero to the extra head chain under evq. Its point-dependent
depth is Δ(action 0)(x) − x, strictly below kfop(x) by `depth_lt`.
Consequently the operator at x is exactly deepStem at that depth,
with base Δ, count zero and argument kfop (`op_eq`).

Set y = Ψ(kfop)(x). Both x and the depth are bounded by y, which is at
most δ(y). Monotonicity in the evaluation point and in depth bounds the
operator by the plain δ-head at y, hence by Ψ(kfop)(y) (`op_le`).

The old w = Hier (Ψ kfop) 1 0 is closed under Ψ(kfop) and ω-exponentiation.
All finite iterates from zero therefore stay below w, including after
the two root exponentials. Their supremum is at most w. Keeping the
strict step in A-R1046's proof gives w < ptOmegaValue. The evq limit law
for the positive-index children then bounds the parent as well.

This argument uses the current treatment of a copied unit. It leaves
open whether a different sub-lawful valuation can use the second level.
