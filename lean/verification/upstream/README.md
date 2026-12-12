# Pinned source for original-presentation verification

`OriginalProblems/Patterns.lean` is an unchanged copy of
[`logic-lineages/lean/OriginalProblems/Patterns.lean`](https://github.com/avg-netizen/logic-lineages/blob/65230c260fca13b3fba2f86e10a072be32b71668/lean/OriginalProblems/Patterns.lean)
at commit `65230c260fca13b3fba2f86e10a072be32b71668`.
The source retains its original namespace, definitions, and theorem statements.

The second unchanged mirror,
[`Proofs/N27/Presents.lean`](https://github.com/avg-netizen/logic-lineages/blob/65230c260fca13b3fba2f86e10a072be32b71668/lean/Proofs/N27/Presents.lean),
comes from the same revision. It is imported by the existing Unity
block-copy library for its canonical specialization and proves existence
and uniqueness for the unchanged prefix presentation.

These verification-only libraries make the original additive-presentation
definitions available to the isolated gate. The main Unity package continues to
use its existing `originalProblems` package dependency. The mirror introduces
no replacement presentation and no extra axioms.

`sources.json` records the repository, revision, original path, Git blob SHA,
SHA-256, and byte count. `check_formalization.py` validates all three content
checks before building. The axiom audit also checks the transitive dependencies
of the new original-presentation theorems.


## Optional extended Lineages overlay

The original Γ-gadget replay and the later cross-repository IV-6
targets use more than the two default mirrors. From Logic Unity's
root, with a local Logic Lineages Git checkout containing commit
`0b62da0e54fe139b0ad8b82d218b1584aa7837dd`:

```sh
python3 lean/verification/prepare_lineages_overlay.py --checkout /path/to/logic-lineages
(cd lean/verification && lake build +LogicUnity.CrossRepo.TripleOmegaSuccessorBoundary)
```

The script reads the revision's Git objects, independently checks all
188 manifest entries, adds only missing files, and never changes the
sibling checkout or an existing destination. Run it without
`--checkout` to verify an already prepared overlay. The extended
imports are not needed for the default verification target list.
The newer named builds do not replace the earlier full verification
receipt.

The continuation also has independently checked named targets:

```sh
(cd lean/verification && lake build +LogicUnity.CrossRepo.OriginalAllFiniteNested)
(cd lean/verification && lake build +LogicUnity.CrossRepo.IV6FiniteDiagramOutsideStrips)
```

The first checks the original signed nested family at every finite
depth. The second checks finite transport with auxiliary canonical
cuts, an arbitrary allowed old context, and additional points outside
the open cut strips. Neither is the unrestricted comparison theorem.


X0014 adds the pinned dependency closures of
`Proofs.Dec8.IV6MovedTerminalProfiles` and `Proofs.N61.OmegaScaleCore`.
The 30 additional files supply the public terminal-profile realization
used by A-R218 and the first omega-scale anchor used by A-R216.
Only the manifest changes in Git. The expanded source overlay remains
local to the verification package.

X0015 adds seven pinned files. The three Dec9 imports supply hereditary
epsilon terms and transport. The four N61 imports supply the existing
`FirstStrictPair` definition, the additive order-two reach threshold
and their dependencies. All seven come from the same revision.
