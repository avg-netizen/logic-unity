# CROSS-ROOT: complete effective normal-term interval below ε_ε₀
**Lean checked:** absolute inbox path, -j2, exit 0; DotCrossRootGapTermAll.lean (1403 lines, imports the checked DotCrossRootGapAll). Standard axioms only. No repository edits.

## Payoff
This extends the previous strict ε_(ω^ω) normal-term interval to **every ordinal below ε_ε₀**, not just the epsilon atoms. The existing finite term grammar already has exact arithmetic and comparison; the previous blocker was printing and reading real accepted walk names for terms containing the larger epsilon atoms. This is now a two-way executable representation, with raw tape translation on a new syntactic assembly class.

1. term_existsG, all_low: exact semantic range of normal Tm is [0,ε_ε₀). pTape_blockG, pTape_placeG: a computed literal block of rank ω^val(t), with its initial node in place under factorRows. Uses absorbed-library spare theorem, not existence search.
2. termNameG_sound, name_every_term: an actual accepted walk name at rank val(t) for every Nf term, eventually with all adequate budgets. sampleTerm_run kernel-executes the nontrivial term ω^(ε_(ω^ω+1)+1): root zero, 23 calls/cuts.
3. expoG_reads, pTape_exG: the inverse reads the literal block structurally, including both ordinary and absorbed epsilon-index cuts. In the absorbed cut the leading ω weight is subtracted in the exponent before recovering the Cantor index. Correctness is on every successful result; it halts on every compiled normal block. Old cut parser is retained as a bounded fallback; no syntax-tree enumeration.
4. readOrdinalG_sound, readOrdinalG_settles: **every accepted walk name whose rank is below ε_ε₀** is decoded to its exact canonical normal term, not just names printed by the new compiler. It reads actual digit blocks, uses canonical initial-node uniqueness and the complete block library. roundtrip checks exact syntax recovery for normal term → accepted name → canonical term. Full sample roundtrip returns some true in the interpreter (kernel proof for the general theorem; the heavy full roundtrip computation is not claimed kernel-executed). readNameG_settles gives the leading exponent of a named power as well.
5. AssemblyG: syntactic raw class with normal-term blocks, arbitrary described low epsilon blocks, literal products, powers, self-copies, successor and absorbed instructions. blockG_sound, blockG_settles give an exact translation from tape alone. nameJG_total closes this class alongside all SymBase and the thirteen older clauses under isolated sums, ω-pointers and unary calls (same rank-below-H promise). This is not just a translator on canonical cone tapes. The explicit redundant product ω·ω^val(sampleTerm) has its rank unchanged, but its initial block provably cannot be in place under factorRows (redundant_not_initial). The new translation directly reads it and returns an accepted root-zero walk of 21 steps in the interpreter.
6. omegaPowerG, epsilonG, indexG give effective arithmetic on **any** accepted input name in their domains. Sound, with totality: ω^x for x<ε_ε₀; ε_x for x<ε₀; inverse epsilon index on ε_x with x<ε₀. These do not scan for alternative raw tapes.

## Integration
Namespace DotCrossRootGapTermAssembly, clauseG and nameJG may be used as adapters for the joint recursion; blockG is the new table-only clause. Our lane deliberately does not solve the separate 19:55 general-closing/inscribed-step/ω^f small exponent tasks. No claim about remaining prime-limit tapes beyond these recognizers, rank≥H, E/I closures, or full general I-1. The old primitive recursive order of C is not claimed to have a full computable explicit ordinal arithmetic now; the new result is the precise initial interval.

## Verification
Required absolute-path Lean command exit 0. 21 printed axiom lists, all standard. No sorry/native_decide. Kernel sampleTerm_run; interpreter diagnostics for roundtrip and redundant product are separately identified. Actual output:
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootGapTermAll.lean:36:8: warning: Variable name `e` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootGapTermAll.lean:36:10: warning: Variable name `r` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootGapTermAll.lean:37:10: warning: Variable name `r` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootGapTermAll.lean:311:49: warning: Variable name `hg` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotCrossRootGapTerm.sampleTerm_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTerm.term_existsG' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTerm.pTape_blockG' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTerm.pTape_placeG' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTerm.termNameG_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTerm.name_every_term' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTermParse.noteOf_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTermParse.absorbedIndex_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTermParse.expoG_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootGapTermAll.lean:766:42: warning: Variable name `s` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotCrossRootGapTermParse.pTape_exG' depends on axioms: [propext, Classical.choice, Quot.sound]
some true
'LogicUnity.CrossRepo.DotCrossRootGapTermInverse.fromDigits_halts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTermInverse.readOrdinalG_settles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTermInverse.readNameG_settles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTermInverse.roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
some (0, 21)
'LogicUnity.CrossRepo.DotCrossRootGapTermAssembly.redundant_not_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTermAssembly.AssemblyG.ex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTermAssembly.blockG_settles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTermAssembly.nameJG_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTermArithmetic.omegaPowerG_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTermArithmetic.epsilonG_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootGapTermArithmetic.indexG_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
