# A complete semantic proof of the numeric evaluator under capped application

Candidate A, Qi v5 Theorem 2.25. The induction is on the transitive
closure of the application relation with a cardinal cap, not on raw
pattern rank. It jointly returns a numeric computation and a lining
with the computed length. That joint induction is needed for the
changing input at each actual successor seam.

* `computes_lined` uses the base row's aaab argument, deletion below a
  smaller cap with the last endpoint raised by a named mover, exact
  successor chunks, two same-cap applications for a literal limit,
  and one same-cap application for M including its completion fold.
* `computes_all_nat` uses the finite-source supplier in an embedding
  algebra on ℕ to obtain a unique computation for each valid tape and
  positive input. `eventual_eval_all_nat` then proves the repository
  fuel-bounded evaluator eventually stabilizes. No computable fuel
  bound is obtained.
* `observed_capped_wf` turns cap-uniform finite observations into
  well-foundedness of the full capped order. The first component is
  the semantic cap; at a fixed cap, the distance from the upper bound
  of the chosen table strictly decreases. The chosen stage can differ
  between caps. `computes_all_observed` packages this sufficient
  interface without assuming the order as a separate hypothesis.

Lean 4.32.0-rc1 checked five axiom prints; only `propext`,
`Classical.choice`, and `Quot.sound`.

Still open here: deriving this interface (genuine embedding-algebra
action, application-compatible reads, and one active level for all
words below each cap) from the canonical dyadic Laver model or
totality of Laver's F. The proof does not give the reverse implication
to F, raw rank existence from numeric totality, or full I-1.
