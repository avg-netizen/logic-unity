# CROSS-ROOT: enlarged prime reduction and actual sum runs (completed round)

**Lean-checked, all four absolute inbox checks exit 0, only allowed axioms.** DotCrossRootWideSum{Clear,Compiler,Decomp,Run}.lean. No repo modifications.

## New prime reduction
DotCrossRootWideSumDecomp: the recursion on new parts is genuinely well-founded (lexicographic actual raw-call-tree height, literal length). The selected raw/canonical prefix is reached after an actual call, the body height is bounded by the whole contextual tape's call height (even across M), and omega parts descend through the actual first dyadic child. No unproved syntactic measure or rank-existence assumption beyond the original ranked-input promise. Arbitrary nesting of these constructors can therefore be cut apart until composite inputs or genuinely new primes.

Theorem translator_of_new_primes: any sound clause settling on the reduced NewPrime class suffices for all valid ranked tapes below H via nameSumWith. The residual theorem gives an actual remaining prime part reaching M; its possible shape is a deletion-reaching tape, closing row over the stem, or an omega pointer whose body is non-Clear and not WideBody. The latter necessarily contains a nonnative row with cutLo<3 or head=2 (the high-first-image property is automatic from the valid width equation once cutLo≥3). This sharpens the old residual, which still included isolated unstable pointers and all non-isolated bodies.

## Executed and refuted
DotCrossRootWideSumRun: two actually valid ranked inputs with explicit RecursiveInput memberships and below-height witnesses. On a non-Wide, Clear suffix over an unstable prefix, direct sumNew and full nameSum return true at fuel 16; the old sumAt rejects that same cut. On an M-bearing Wide suffix over a raw prefix whose canonical rank is strictly lower, direct sumNew also returns true at fuel 16. The latter proves a real rank discrepancy: raw-prefix addition predicts a STRICTLY larger ordinal than the actual rank, using a finite positive suffix and a verified rank-shift prefix. This is not merely a differing literal tape or unchanged rank. The finite coefficient was checked by exact Clear rank code plus R1Calculator endpoint/intervalCheck (by decide); no Carlson index is identified from this raw rank alone.

The target 2142 is met: arbitrary context sum law for the enlarged union, necessary and sufficient rank existence, effective recursive comparison, exact prime reduction, executed inputs and a counterexample to naive raw-prefix addition. The unrestricted comparator remains open on the smaller prime class above.

## Axioms
'LogicUnity.CrossRepo.DotCrossRootWideSumDecomp.canonical_prefix_paid_wide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumDecomp.tall_sum_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumDecomp.parts_induction_wide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumDecomp.NewPart.low' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumDecomp.recursive_of_primes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumDecomp.new_prime_part' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumDecomp.translator_of_new_primes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumDecomp.NewPrime.old' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumDecomp.unsafe_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumDecomp.unsafe_body' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumDecomp.residual_wide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
true
true
true
'LogicUnity.CrossRepo.DotCrossRootWideSumRun.Q_target' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumRun.Q_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumRun.finite4_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumRun.finite4_reject5' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumRun.outsideWide' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumRun.P_target' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumRun.P_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootWideSumRun.raw_prefix_addition_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
