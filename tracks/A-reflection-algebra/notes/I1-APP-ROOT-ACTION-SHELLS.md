# Realizing literal root rows forces local critical-point shells

Candidate A / component 12. This tests whether an order-only local
chart preserves action; it does not assert realizability.

The two base embeddings read c→a→b (g) and c→a→b→u (p). The actual
next root r sends c→b, a→u, b→v. Lean verifies two words:
* (r·g)·p sends c→a→u→v and increases the lining budget.
* (r·(g·g))·p sends c→a→b→v and preserves the first three pins,
  supplying precisely the input for the next literal root.

With m(0)=2 and m(n+1)=m(n)·2^m(n), the lined count is at least
m(n). A general strengthening of the finite LIN witness count
puts 2^m−1 distinct critical points in [a,u), as opposed to a
total count somewhere above c. The pay word sends this tail
into [u,v), so each consecutive shell contains 2^m−1 points.
In an ordinal realization, v ≥ u+(2^m−1). Already p₁ forces
θ₄ ≥ θ₃+3, even if there is arbitrarily much space before θ₃.
No uniform finite bound on the gaps works on the whole run.

This is an application-specific obstruction to promoting the
unit-gap charts into realizations. Nonuniform stretching is
not ruled out, and bare rank-ω and rank-ω² calculations are
unchanged. Next test whether the preserve/pay words reindex
actual critical supports across an inner copy gate.

AppRootAction.lean checked in Lean 4.32.0-rc1; eight printed
declarations use only standard axioms.
