# CROSS-ROOT: total executable omega-power below the first epsilon fixed point

Status: Lean-checked, substantial subresult of active claim 2038 (normal terms).
Deliverable: `DotCrossRootZetaNames.lean` (imports checked inbox `DotCrossRootIterEpsLibrary` and dependencies).
No repository modifications.

For GN = every executable chain-root address with a verified walk and rank < ζ₀ = φ(2,0), the module constructs total executable functions for epsilon, addition, left-ordinal subtraction, epsilon-index floor, digits, and omega-power, with exact semantic theorems. In particular `powerBlock i` actually produces a linked block with rank ω^(rank i) and its initial row in place beneath factorRows. The function is accepted by Lean's compiler: all noncomputable ordinal values occur only in erased proof/termination arguments, not runtime data. The well-founded recursion decreases the actual rank of the input name, not row length or an arbitrary syntactic bound.

Construction: extract actual leading-power digits; recover exponents by a cut oracle using smaller recursive power calls. Choose the floor epsilon (or zero); find the tower e_(n+1)=e_n+ω^e_n using addition and smaller power calls. Its supremum is the next epsilon, and it comes from an actual diagonal-run block. Subtraction gives the residual; transport its recursive block into the tower, build the exponent layer, and concatenate finitely many copies by the reachable fourth-pointer row. At a fixed-point input, emit the actual epsilon block directly. All rank and in-place laws are uniform, not one more finite rung.

The executable test evaluates (zero < ω^zero, ω^ε₀ < ε₀) to (true,false). The values below ε₀ in this test are just 0 and 1; no new numerical Carlson endpoint is asserted. A separate normalization module is underway.

## Verification
Exact absolute inbox path compiled with the requested gemini-mcp lean -j2 wrapper and the checked inbox dependencies in a temporary LEAN_PATH overlay, exit 0. Axioms:
'LogicUnity.CrossRepo.DotCrossRootZetaNames.endpointG_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaNames.digitsG_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaNames.epsBlockG' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaNames.epsG_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaNames.addG_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaNames.subG_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaNames.floorG_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaPower.eSeq_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaPower.tower_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaPower.tower_ready' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaPower.probe_enough' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaPower.logG_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaPower.summand' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaPower.assemble' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaPower.powerBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootZetaPower.omegaG_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
