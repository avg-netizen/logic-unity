# CROSS-ROOT: dynamic seam compiler beyond closed row grammars

Grade: Lean checked, all four additional modules checked -j2 at absolute inbox paths, exit 0. Dependency order: DotCrossRootLowCutRepeat, Certificate, Compiler, Run, after Complete, Context, Counterexample, Internal, Rank from memo 2204.

- canonical_repeat_any: canonical(rep D n)=rep X n for every valid body, with X the suffix of canonical(base++D), regardless of raw row grammar. Repeated and omega ranks follow the same exact formulas as before when the actual body and (for non-Clear) its canonical version have InternalTree certificates. omega_ranked_internal_iff proves the necessity and sufficiency of component ranks with those hypotheses. No unconditional rank-existence theorem.
- certifyInternal is executable and monotone in fuel. Leaves are the already proved arbitrary Clear or closed Wide classes; outside those, it accepts only a finite *actual* unary path with every M internal to the suffix. It does not sample finitely many children at a residual limit. Soundness proves the semantic InternalTree predicate on the entire actual call tree.
- New omegaInternal and sumInternal use that certificate; internalSupply/nameInternalWith/compareInternalWith supply exact names/comparison at arbitrary finite nesting of the new constructors, with a termination theorem on the recursively specified certifiable class and any sound settling base clause. Both raw and completed bodies are independently certified where required. Compiler outputs remain restricted to the existing Low/name language; there is no claim for all valid tapes.
- Actual limit outside the old row guard: D=[([0,3,4],1),nodeRow 0 4,([3,4,5,6],1)]. Its rank is 2 and it contains an actual M; WideBody and SumBody both fail. A single verified M yields a Clear body, so certifyInternal 0 fails and fuel 1 succeeds. Canonical B=B. omegaPointer D has exact rank ω; the old direct omegaNew clause rejects it, the new omegaInternal and full nameInternalWith execute true at fuel 16. R1Calculator confirms endpoint(ω)=ω+1, includes ω+1, excludes ω+2; finite rank 2 endpoint and rejection of 3 checked.
- The primary remaining obstruction is successful low-cut M in the actual call tree; the counterexample in 2204 shows why merely inspecting high heads of its copied rows cannot erase it. Do not mistake this for a solution of the general low-cut M case. A new structural approach should model its real dependence on earlier prefix roots or attack the rank calibration.
 
Axiom outputs:
'LogicUnity.CrossRepo.DotCrossRootLowCut.canonical_repeat_any' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCut.omega_ranked_internal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCut.omega_internal_parts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCut.certifyInternal_mono' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCut.wide_internal' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCut.internal_unary' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCut.certifyInternal_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutCompiler.internalSupply_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutCompiler.internalSupply_settles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutCompiler.nameInternalWith_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutCompiler.compareInternalWith_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutCompiler.omegaInternal_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutCompiler.sumInternal_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutRun.omega_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutRun.omega_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutRun.omega_reject_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutRun.P_rank_omega' depends on axioms: [propext, Classical.choice, Quot.sound]
true
true
'LogicUnity.CrossRepo.DotCrossRootLowCutRun.P_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutRun.P_rank_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutRun.old_omega_reject' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutRun.B_not_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutRun.B_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutRun.finite2_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootLowCutRun.finite2_reject3' depends on axioms: [propext, Classical.choice, Quot.sound]
