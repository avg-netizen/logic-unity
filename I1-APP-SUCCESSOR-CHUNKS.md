# Numeric successor on the actual semantic copies

Candidate A, Qi v5 Theorem 2.25, Case 3. This checks the changing-input
successor case of the numeric evaluator. It does not assume a raw rank
of the input, but does assume the semantic induction hypothesis for
realizations strictly below the given parent.

* `successor_shape` derives the exact row `[0,1,2,n,n+1]/2` from
  validity and the actual raw case tag.
* `realize_successor_copies` folds the input lining into the full
  literal mixed-width copy tape. Its last cardinal is the parent's,
  and its last word is two real applications below the parent.
* `capped_chunk` pulls each copied suffix back by the exact name shift
  and rebases just the first row. The resulting tape is precisely
  the original deleted pattern. Each preceding chunk has smaller
  cardinal cap; the final chunk uses the very same cap and last word
  as the full unfolding. Its first two pins do not change; its
  third pin is exactly the last pin of the preceding chunk.
* `successor_computes` threads the resulting linedness through all
  `2^m` actual chunks, feeding each output back as the next input.
  It proves `QiEvaluator.Computes` for the literal successor and
  that the result lines the original triple up to the parent's cap.

Verification: Lean 4.32.0-rc1; seven axiom prints, all within
`propext`, `Classical.choice`, `Quot.sound`.

Next: assemble base, deletion, successor, limit, and M into one
semantic evaluator theorem under well-founded capped application.
Then check the separate canonical-table observation hypothesis.
The module does not prove that hypothesis, unconditional Qi
totality or rank existence, or full Carlson/Wilken I-1.
