# CROSS-ROOT: complete hereditary normal-form calculus below ζ₀ = φ(2,0)

**Lean-checked, target met.** The entire strict interval [0, ζ₀) has a literal-name normal form, not just ordinals below ε_ε₀ or a bounded number of epsilon-index nestings.

- `DotCrossRootZetaNames.lean`: total verified arithmetic (addition, left subtraction, epsilon, epsilon floor, ω-power) on any accepted GN address of rank < ζ₀; the ω-power computation produces a literal linked in-place block, not merely a semantic cut.
- `DotCrossRootZetaNormal.lean`: finite terms zero, pow(e,r), eps(index,r) (recursive index and remainder); normality forbids duplicate fixed-point pow representations, and requires r < head·ω. `emit` is executable on every term; `parse` is executable on every GN and returns a normal term, exact rank. For parsing, read one actual principal digit, peel one copy, and recurse on its strictly smaller exponent or epsilon index and the strictly smaller rest. The epsilon index descends because ζ₀ is the FIRST fixed point of ε, not only an epsilon number. No bound on nesting depth.
- `val_inj`: normal terms with the same value are syntactically equal, by characterization of the leading principal interval and left-cancellation.
- `parse_emit`: exact syntactic round trip on every normal term. `emit_parse`: exact rank round trip on every accepted address, without claiming literal address equality. `parse_name_eq_iff`: syntactic equality of parsed terms iff the ranks agree. `termLt_spec`: exact computable comparison.
- `full_range`: every ordinal < ζ₀ has such a normal term, using digit existence under the actual rank-ζ₀ block, conversion to a walk address and parse. Conversely all terms value below ζ₀. Thus this is a bijective notation system with comparison for the entire strict interval.

This closes the promised normal-term target. It is not yet a translator from arbitrary valid raw tapes at those ranks: input is an accepted walk address (or a term), and the general prime-transient problem remains. It is also not a proof of general I-1 or of the rank upper bound. The endpoint ζ₀ itself was supplied by the preceding iteration module; its hereditary encoding intentionally stops there.

Executable test: the parser on the ε₀ name gives eps(zero,zero). Higher nested decoding is uniformly proved, not benchmarked to practical running time. No numerical Carlson endpoint below ε₀ claimed. All operations compile, although the search with increasing fuel is not claimed efficient or primitive recursive.

## Verification
Absolute inbox file compiled with gemini-mcp lean -j2, temp overlay of previously checked dependency modules, exit 0. Standard allowed axioms only:
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootZetaNormal.lean:211:21: warning: Variable name `h` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotCrossRootZetaNormal.splitName' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaNormal.logAll_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaNormal.parse' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaNormal.val_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaNormal.emit_parse' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaNormal.parse_emit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaNormal.parse_name_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaNormal.termLt_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaNormal.full_range' depends on axioms: [propext, Classical.choice, Quot.sound]
LogicUnity.CrossRepo.DotCrossRootZetaNormal.Term.eps
  (LogicUnity.CrossRepo.DotCrossRootZetaNormal.Term.zero)
  (LogicUnity.CrossRepo.DotCrossRootZetaNormal.Term.zero)
