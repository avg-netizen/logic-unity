# CROSS-ROOT: second tranche — executable two-coordinate law and rank-only obstruction
Grade: Lean-checked, five new standalone inbox modules; previous six modules required.

* Actual literal reachability of the original host from every flat-certified shadow, every repeated close, and the genuine crossing omega. This holds independently of rank existence. Consequently close and crossing omega are ranked iff the host is ranked (under Flat). Low host follows from Low target.
* readFlat is a finite-fuel deterministic interpreter exactly on the Flat certificate. Sound, eventually returns the unique Flat count whenever that certificate exists. readFast adds a structural close macro, and the native-node shortcut, without losing completeness. It does not materialize exponentially many shadow children: a concrete n=8 repeated close reads count 765 at fuel 10 by decide.
* Native ranks are insufficient even on stable pure hosts of the same rank: H2 and H3 both have rank omega but counts 2 and 3. Applying the identical three-row close gives actual ranks omega+5 and omega+6 respectively. The theorem no_rank_only_close refutes existence of ANY ordinal function computing the new rank solely from the old native rank. This is not a refutation of a richer naming calculus, rather a proof that it must read more than scalar rank. Crossing omega over H2 has rank omega+omega. R1Calculator decides the stated ordinal endpoints and exclusions (including mstar's child sample values).
* New direct name clauses closeName and crossOmegaName read the host from the raw tape, read its Flat count, and use checked walk-name addition. Sound and eventually settling given a host name. crossSupply/nameCrossWith integrate these clauses into recursively nested inputs, with totality on CrossLevel (any original clause K satisfying its own soundness/settling conditions; this can include the earlier composition supplier). The theorem is restricted to the certified Flat closure, not general arbitrary tapes.
* Executed direct clauses at fuel 16: four names succeed, for close H2, close H3, crossingOmega H2, and mstar. The actual comparison between the two equally ranked hosts AFTER closing returns Ordering.lt; exact_cmp proves that any returned names have this comparison by the checked rank law. No giant code scan or E-child sampling.

Files in dependency order: DotCrossRootCrossingOmega{Reach,Read,Run,Compiler,Exec}.lean. Exact mstar and its generalization in earlier 2322 memo. Remaining: completion transport/generalization of Flat beyond stable copied children, now in progress.

Standalone logs:

### reach (exit 0)
\`\`\`
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.shadow_reaches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.crossingOmega_ranked_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.close_ranked_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`

### read (exit 0)
\`\`\`
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.readFlat_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.readFlat_settles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.readFast_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.readFast_settles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmega.readFast_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`

### run (exit 0)
\`\`\`
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun.no_rank_only_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun.equal_rank_distinguished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun.crossingOmegaH2_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun.fast8' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun.child8' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun.omega_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun.omega5_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun.omega6_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun.omega2_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun.finite3_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun.finite9_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun.finite45_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun.finite765_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaRun.finite765_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`

### compiler (exit 0)
\`\`\`
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.closeName_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.crossOmegaName_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.closeName_settles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.crossOmegaName_settles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler.nameCrossWith_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`

### exec (exit 0)
\`\`\`
true
true
true
true
some (Ordering.lt)
'LogicUnity.CrossRepo.DotCrossRootCrossingOmegaExec.exact_cmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
\`\`\`
