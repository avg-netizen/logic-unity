# RANK (d) settled: the full N/C/T move law

**Lean-checked, components 4/6/8.** For every `Top` N/C/T term x, the literal move after the six rows of the large tail is a sound tail operation, with function `iter (t3 x)`. This is the exact quantified conjecture in the RANK forest-law residual. It includes every supported base, not only the epsilon seed or the previous bounded walks.

At the epsilon base, every index α < φ(ω,0) supplies a valid stable tape with every row of length at most six, at rank the first value of `iter α ε` strictly above the control height C. These first values are strictly increasing. Their supremum is the first value of `iter (φ(ω,0)) ε` above C, and that value is **at most** `narrowSup 6`. This is a lower bound, not an exact calibration, nor a claim that width six is cofinal in U.

## Proof and imports

- `DotRankNCTIterate` gives successor and limit laws for the actual ordinal-indexed iterate for any normal input. `DotRankNCTCofinal` upgrades the limit law to first values, selecting a strictly increasing chain of values from the actual approximants without assuming those approximants are sorted. It does not change the ranks at which raw children are constructed.
- `DotRankNCTSuccessor`: a last top leaf is literally the tag for the diagonal of the previous moved tail; head/shift, normality, epsilon and fixed-point conditions are explicit.
- `DotRankNCTLimit`: the relocated term has a genuine raw limit case. The checked arbitrary-context `E_enc3` identifies every actual raw child with the relocated `E3` child. Applying the ordinal first-value theorem to the term's cofinal fundamental sequence constructs the parent's literal `HasRankRaw.lim`. Validity, stability, the linked grammar and no-deletion hold for the actual source and children. There is no need to build artificial undyadic copies or show monotonicity of the given enumeration.
- `DotRankNCTSound.nct_sound`: induction on term value and transient-step count stitches the cases to the six checked transient modules in the 17:55 memo.
- `DotRankNCTSix.lower_phiOmega`: the encoding has literal row widths at most six; `top_surjective` supplies every smaller index; the original theta family supplies a cofinal sequence in φ(ω,0). Its evaluated ranks are not an experimental premise.

What remains for RANK: an upper bound for `narrowSup 6`/R, or fixed-width cofinality in U (W). Nothing in this round establishes a bound **above** the six-wide supremum or settles the full I-1 programme.

## Absolute inbox replay and axioms

All six files below passed the configured launcher with `-j2` and their absolute inbox paths. Only the three standard axioms are used; no sorry or native_decide.


```
DotRankNCTIterate.lean
'LogicUnity.CrossRepo.DotRankNCTIterate.iter_normal_any' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTIterate.iter_fixed_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTIterate.iter_succ_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTIterate.iter_lim_general' depends on axioms: [propext, Classical.choice, Quot.sound]

DotRankNCTCofinal.lean
'LogicUnity.CrossRepo.DotRankNCTCofinal.next_iter_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTCofinal.next_iter_lim_general' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTCofinal.iter_keeps_base' depends on axioms: [propext, Classical.choice, Quot.sound]

DotRankNCTSuccessor.lean
'LogicUnity.CrossRepo.DotRankNCTSuccessor.sound_iter_of_takes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTSuccessor.nct_nil_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTSuccessor.nct_succ_sound' depends on axioms: [propext, Classical.choice, Quot.sound]

DotRankNCTLimit.lean
'LogicUnity.CrossRepo.DotRankNCTLimit.case_moved_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTLimit.E_moved_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTLimit.nct_limit_takes' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTLimit.nct_limit_sound' depends on axioms: [propext, Classical.choice, Quot.sound]

DotRankNCTSound.lean
'LogicUnity.CrossRepo.DotRankNCTSound.nct_sound' depends on axioms: [propext, Classical.choice, Quot.sound]

DotRankNCTSix.lean
'LogicUnity.CrossRepo.DotRankNCTSix.thin_enc3' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTSix.nct_thin_tape' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTSix.phiOmega_le_narrow' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTSix.lower_phiOmega' depends on axioms: [propext, Classical.choice, Quot.sound]

```
