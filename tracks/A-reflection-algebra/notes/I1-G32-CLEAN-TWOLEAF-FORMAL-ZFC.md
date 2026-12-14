# G32: unconditional Clean twoLeaf certificate checked end to end

`CleanTwoLeafZFC.exists_zfc_clean_twoLeaf_cert` constructs a
well-ordered carrier, a `CleanRows.Sys`, and a certificate of the
literal `Converse.twoLeaf` tape. It has no hull, supply, large-cardinal,
or other mathematical hypothesis. Its axiom audit lists only
`propext`, `Classical.choice`, and `Quot.sound`. This closes the
remaining paper-to-Lean gap of the well-ordered construction in
[I1-G32-ZFC-CLEAN-TWOLEAF](I1-G32-ZFC-CLEAN-TWOLEAF.md).

Three independently checked steps make up the new construction:

1. **Small closure.** `ReflectionSmallHull.exists_small_hull` closes
   a small seed under countably many finitary operations with finite
   outputs, and under taking all predecessors of each held point below
   a chosen regular cut. Every stage is still smaller than the cut's
   regular cardinal: finite-list cardinality, regular sums, and
   countable union are checked in Lean. Each finite input appears
   together in one stage, not just pointwise somewhere in the union.
2. **Exact finite-diagram closure.** `exists_ternary_hull` picks a
   response to each true finite reflection demand and a finite
   counterexample to each false ternary demand. The separate positive
   sampling operation takes only the finitely many pinned parameters,
   with the unpinned entries replaced by a held default. Its code
   records the strict order and all true triples of the test. This
   avoids assuming the ambient tested points are already members of
   the hull. The two signs certify exact condensation rather than just
   preservation of true triples.
3. **Port supply.** `long_pairs_at_regular` proves that above every
   lower threshold q<b at a regular uncountable initial ordinal b,
   some a with q<a<b has T(a,b,t) for **every** top t>b in the ambient
   carrier. The same hull works for every t. Its order type is <b,
   its inverse collapse fixes all ordinals below a, and a is precisely
   the collapsed address of b. Applying this at the cofinal
   sequence of successor alephs supplies the checked isolated-top port
   extension and the two active leaves.

This proves the **Clean** result. The two padded full-base facts,
one genuine overlapping odd/suitable fact in the full virtual diagram,
and unconditional general I-1 remain open. The proof does not assume a condensation or elementary embedding axiom
for the full virtual diagram. A later endpoint,
`ReflectionCertificates.exists_countable_clean_twoLeaf_cert`, also
checks that the carrier can be made countable. It starts the existing
finite-response hull from the countable range of the chart, adds only
finite reflection responses, and inherits the well-order and all
Clean facts. The pointer and interpolation conditions of the general
hull kernel are vacuous for this step-one-only system; neither padded
base fact is added. The reusable restriction is
`ReflectionCertificates.countable_clean_stepOne`.
