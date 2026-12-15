# Every positive finite source input has a coherent action realization

Candidate A, numerical bridge. Assume an abstract embedding algebra on
ℕ and choose a generator g. For every valid tape P and every m>0,
Lean constructs the row words on one strictly increasing chart with
θ₀=κ₀, θ₁=κ₁, θᵢ=κ_(m+i−1) for i≥2. This chart carries the m-lining
and its cap is κ_(m+length(P)). No separate source-supply axiom and
no ordinary composition primitive are used.

1. A composite action a∘b is approximated through any fixed finite
   input bound by an actual word. First order the critical points by
   replacing (a,b) with (a·b,a) when needed; the action is unchanged.
   Alternating applications preserve the adjacent composite, keep the
   even critical point fixed, and strictly raise the odd critical
   points. Once the odd critical point exceeds the maximum output,
   the preceding even word agrees with the composite on the entire
   finite interval. This is the natural-number action version of
   [Dougherty–Jech Proposition 8.4](https://arxiv.org/abs/math/9209202).
2. Generate a row of any valid step by approximating that power of g
   along a finite prefix of its critical sequence. Approximating
   through crit(g) pins down the critical point of the word.
3. A tail word u_k fixes all generator-orbit indices below k and
   increments all indices at or above k. Successive tail shifts take
   the row to any strictly increasing subsequence, preserving its
   action by the actual application law. In particular all rows can
   be put on the one chart above. The base lining is the existing
   generator lining theorem.

This is a Lean check of the source supplier in the numerical bridge
direction, not a novelty claim about the classical result (compare
[Qi v5 Remark 2.26](https://arxiv.org/abs/2501.06733v5)). The use of
ℕ in forcing strict movement at every point above critical is
essential to this proof. Different m may use different charts and
words. No fixed ω-lined realization, unconditional raw rank existence,
or reverse comparison is obtained. To connect this to Laver F, verify
the canonical model and its bounded observations, and complete the
numeric successor trace. Lean 4.32.0-rc1 checked five printed
declarations, all with standard axioms only.
