# CROSS-ROOT: new arbitrary-prefix sum law, including all Clear suffixes

**Lean checked, standalone exit 0:** DotCrossRootWideSumClear.lean and DotCrossRootWideSumCompiler.lean. Active claim 2142.

- Any valid Clear body D, even one outside WideBody or Isolated, transports every non-M call exactly across any valid prefix. This includes blocked low-cut rows: the actual finite bad-pin certificate survives insertion of an arbitrary prefix, even if the copy interval crosses it. Every E iteration uses the same actual suffix outcome in both contexts, without a row-grammar hypothesis. Induction gives both a real path down to the original prefix and exact additive rank.
- SumBody = Clear ∨ WideBody. For every valid inflation of a SumBody into a valid (possibly unstable) prefix, rankedness iff the body and the selected prefix are ranked. The selected prefix is the original U for Clear D, otherwise canonical U. Exact rank = rank(selected prefix) + rank(body). Necessity and sufficiency, no stability or isolation assumption.
- sumNew reads a proper literal cut and deflates the body, recognizes SumBody by finite tests, calls the recursive translators on the selected prefix and body, then uses exact name addition. Arbitrarily nested sums and wide omega pointers can alternate under the same generic base clause parameter. nameSumWith and compareSumWith are executable and proven sound/total on the resulting recursive joint closure. Old wide-omega closure retained at the same nesting depth.

No repo changes; the full arbitrary-tape problem still needs genuinely crossing M-bearing suffixes. Actual runs and stronger prime decomposition underway. 

## Axioms
/tmp/dot-wide-sum-dec22/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSum.del_context' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-sum-dec22/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSum.iterate_any' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-sum-dec22/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSum.clear_step_any' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-sum-dec22/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSum.clear_suffix_law' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-sum-dec22/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSum.clear_context_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-sum-dec22/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSum.clear_context_reach' depends on axioms: [propext,
/tmp/dot-wide-sum-dec22/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSum.sum_rank_new' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-sum-dec22/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSum.sum_parts_new' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-sum-dec22/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSum.sum_ranked_new_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-sum-dec22/compiler/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSumCompiler.sumNew_sound' depends on axioms: [propext,
/tmp/dot-wide-sum-dec22/compiler/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSumCompiler.newSupply_sound' depends on axioms: [propext,
/tmp/dot-wide-sum-dec22/compiler/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSumCompiler.newSupply_settles' depends on axioms: [propext,
/tmp/dot-wide-sum-dec22/compiler/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSumCompiler.nameSumWith_total' depends on axioms: [propext,
/tmp/dot-wide-sum-dec22/compiler/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSumCompiler.retainWide' depends on axioms: [propext, Classical.choice, Quot.sound]
/tmp/dot-wide-sum-dec22/compiler/standalone.log:'LogicUnity.CrossRepo.DotCrossRootWideSumCompiler.compareSumWith_total' depends on axioms: [propext,
