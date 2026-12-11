# Pinned source for original-presentation verification

`OriginalProblems/Patterns.lean` is an unchanged copy of
[`logic-lineages/lean/OriginalProblems/Patterns.lean`](https://github.com/avg-netizen/logic-lineages/blob/65230c260fca13b3fba2f86e10a072be32b71668/lean/OriginalProblems/Patterns.lean)
at commit `65230c260fca13b3fba2f86e10a072be32b71668`.
The source retains its original namespace, definitions, and theorem statements.

This verification-only library makes the original additive-presentation
definition available to the isolated gate. The main Unity package continues to
use its existing `originalProblems` package dependency. The mirror introduces
no replacement presentation and no extra axioms.

`sources.json` records the repository, revision, original path, Git blob SHA,
SHA-256, and byte count. `check_formalization.py` validates all three content
checks before building. The axiom audit also checks the transitive dependencies
of the new original-presentation theorems.
