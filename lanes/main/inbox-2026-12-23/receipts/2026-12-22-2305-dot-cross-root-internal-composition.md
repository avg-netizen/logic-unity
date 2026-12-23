# CROSS-ROOT: arbitrary finite composition of actual internal-call trees
Grade: Lean-checked (six modules, all standalone absolute inbox paths). This closes a recursive constructor class, not the unrestricted CROSS-ROOT target.

* On ranked affine inflation, InternalTree is equivalent to InternalTree of both the body and the actual selected raw/canonical prefix. Reflection and erasure are independent of rankedness; reachability of the selected prefix uses rankedness. It is sufficient to consider every actual successful M call, not sample E inputs.
* For arbitrary native omega over an internal donor, its InternalTree is equivalent to the body and (when nonclear) its completed body. Uniformly all actual E children satisfy the property. For a pointer into the first affine donor row over arbitrary valid host H, the exact rank is raw h+r*omega in the Clear case and canonical h+max(c*omega,r) otherwise. Under the tree conditions rank existence is equivalent to rank existence of the named components.
* composeCert is a finite recursive certificate with a selected-prefix rule, arbitrary actual internal unary call and omega rule. Soundness, fuel monotonicity and closure under finite compositions are proved. composeSupply, nameComposeWith, compareComposeWith have soundness and termination on the resulting recursively described ComposeLevel (including the previously checked low-copy bridge rule with its completed-body certificate).
* Actual test: the older certificate fails at every fuel on an omega body; the new certificate succeeds and names the doubly nested actual omega with rank omega^2. The outer direct old rule rejects it. The second test is an arbitrary-cut actual pointer over an unstable nonbase host with exact rank omega^omega+omega. Both new direct executors returned true at fuel 16. The recursive full termination theorem is checked; we deliberately avoided repeating the expensive exhaustive full search. Numerical endpoint and first exclusion checked with R1Calculator. This does not give a total comparator for arbitrary ranked tapes, particularly those whose internal tree encounters a crossing M call.

Dependencies in order:
DotCrossRootInternalComposeTree.lean
DotCrossRootInternalComposeReach.lean
DotCrossRootInternalComposeOmega.lean
DotCrossRootInternalComposeCertificate.lean
DotCrossRootInternalComposeCompiler.lean
DotCrossRootInternalComposeRun.lean

Standalone logs (#print axioms):

### . (exit 0)
\`\`\`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootInternalComposeTree.lean:92:6: warning: Variable name `Q` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootInternalComposeTree.lean:117:6: warning: Variable name `Q` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.internalM_inflate_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.reflect_internal_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.internal_tree_inflate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.internal_tree_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`

### reach (exit 0)
\`\`\`
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.canonical_prefix_reached_internal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.prefixFor_reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.internal_tree_inflate_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`

### omega (exit 0)
\`\`\`
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.internal_tree_inflate_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.omega_internalTree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.omega_internalTree_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.pointerAt_rank_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.pointerAt_rank_reset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.pointerAt_ranked_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`

### cert (exit 0)
\`\`\`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootInternalComposeCertificate.lean:166:37: warning: Variable name `u` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/srv/vault/_Inbox/gemini/logic-unity/DotCrossRootInternalComposeCertificate.lean:166:51: warning: Variable name `v` is not explicitly referenced.

The binding can be removed (if unused) or named `_` (if used implicitly).

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.composeCert_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.composeCert_mono' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.omega_certifiable' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalCompose.sum_certifiable' depends on axioms: [propext, Quot.sound]
\`\`\`

### compiler (exit 0)
\`\`\`
'LogicUnity.CrossRepo.DotCrossRootInternalComposeCompiler.bridgeComposeAt_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeCompiler.bridgeComposeAt_halts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeCompiler.composeSupply_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeCompiler.composeSupply_settles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeCompiler.nameComposeWith_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeCompiler.compareComposeWith_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeCompiler.omegaCompose_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeCompiler.sumCompose_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`

### run (exit 0)
\`\`\`
true
true
'LogicUnity.CrossRepo.DotCrossRootInternalComposeRun.omegaSquare_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeRun.omegaSquare_interval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeRun.omegaSquare_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeRun.old_cert_fails' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeRun.internal1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeRun.P2_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeRun.P2_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeRun.old_direct_outer_reject' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeRun.Ptr_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeRun.Ptr_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeRun.ptr_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootInternalComposeRun.ptr_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`
