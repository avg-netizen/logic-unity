# CROSS-ROOT — a finite higher-order rank evaluator for all M-free tapes

**Lean-checked, absolute inbox paths.** A new uniform denotational calculus, independent of literal raw recursion, now handles **every legal colored pointer word**, even arbitrary crossing references and pointers into junk, and thus every valid raw tape with M-free cone. This is a substantive advance beyond the live-target normalization; it is not limited to forests, fixed widths, isolated bodies, or one-input rank transformations.

For address depth n, define S_0 = Ordinal and S_(n+1) = S_n × (S_n → S_n). The first component stores the current projected state, and the function stores a transformer for the corresponding address cutoff. Countable sup on function types is pointwise. The operation on a new row lifts older address actions through newer slots by composition. An internal pointer to the last saved cutoff acts on (x,f) by

    (sup_m f^[2^(m+1)-1](x), t ↦ sup_m f^[2^(m+1)](t)).

A root adds 1 at tier zero; a junk marker is identity. When a new row is read, save its action as the new function component. There is just a finite traversal of the input. There is no raw expansion in this evaluator. The mathematical countable sup is semantic, not numerical evaluation by a machine.

Proof chain:
- `DotCrossRootJunkState`: good transformers preserve typed replay-test relations; `goodF_loop`, `goodF_advance` and `push_up`.
- `DotCrossRootJunkStateInsert`: logical relation between a state and one with arbitrary inserted address slots; `irel_advance`, `irel_push`, `irel_drop`. The external/internal split is exact, including pointwise function sup. This is the theorem that makes shifted copies act on the same earlier context.
- `DotCrossRootJunkStateRun`: `replay` says the function saved at the cutoff evaluates the entire nonempty suffix on any good input; `run_irel` transports arbitrary shifted suffixes; `run_join` gives concatenation; `drop_internal_loop` gives pointer action on its true context.
- `DotCrossRootJunkStateEffect`: `effect_concat`, `effect_blocks`, `value_loop`, `value_limit` show that the compiled higher-order function iterates are exactly the effects of the literal dyadic expansions, while the rank expression never expands them.
- `DotCrossRootJunkStateActual`: `rank_value`, `actual_rank_iff`, `raw_exact` identify this independently defined state expression with HasRankRaw on every allowed word, and on every valid M-free raw tape via the colored-word projection. No rank-existence or general_i1 hypothesis.

This does not decide rank comparison of arbitrary state expressions or provide a name in the old Mixed/Composite/AllW catalogue. The function type depth depends on the finite tape length, and its countable sup is semantic. It *does* give a finite structural evaluation calculus for all M-free ranks, an explicit replacement for the old unanalysed E-limit rule on that domain. Next: finite recognition of the M-free cone via persistent failed-copy certificates, then effective typed syntax/comparison or a rigorous calibration bound.

All checks exit 0, standard axioms only. Exact outputs:
'LogicUnity.CrossRepo.DotCrossRootJunkState.goodF_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.goodF_advance' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.push_up' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.irel_advance' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.irel_push' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.irel_drop' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.replay' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.run_irel' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.run_join' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.drop_internal_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.effect_concat' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.effect_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.value_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.value_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.rank_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.actual_rank_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootJunkState.raw_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
