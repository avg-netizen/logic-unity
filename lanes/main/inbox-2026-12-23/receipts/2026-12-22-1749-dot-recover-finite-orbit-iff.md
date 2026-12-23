# RECOVER — full finite graph age iff finite one-point orbit age
Claim 2026-12-22-1457-dot-recover-full-observations.md (ongoing).

**Lean checked on the cloud's cached Lean 4.32.0-rc1 / Mathlib, not yet the required absolute inbox check.** Three fresh modules are staged on the authorized device; the required checker is queued after the preceding checker. The following exact abstract theorem is the major payoff:

DotRecoverFullOrbitAgeIff.orbit_age_iff: full finite, signed, unlabelled graph/order-age inclusion is equivalent to inclusion of finite ordinary forward-order profiles of SINGLE points, under stated local action hypotheses (ordinal adjoints and transport, successor preservation, fixed-or-cofinal orbit dichotomy, shared named action, lower→original finite age lifting, and elementary strictly monotone pairing).

The proof eliminates all named labels from the invariant itself. It also removes the earlier need to compare countably many paths or match an infinite one-point profile. Here is the mechanism:

1. Pass to the lower-image action on successors, where each weak edge lower_a(u)≤lower_b(v) is exactly u≤pre_a(lower_b(v)). The latter is a right-pair operation. Right pairs compose exactly; a lower map after a right pair is again a single right pair.
2. For one strict comparison, choose its left point and a cap over the whole tuple. Consider all right-pair values at these two seeds. Independently round every coordinate UP to the least representable point above it. This preserves ALL weak edges by monotonicity and closure under the right-pair operations. The chosen left point does not move (it is itself a seed), and the right point rounds upward, so the strict comparison survives. Every selected coordinate has finite syntax. No transfinite or finite iteration is needed.
3. The comparison of two right pairs on successor seeds translates, by the two adjoints and elementary successor preservation, to one ordinary comparison of original forward-code values at the unencoded points. Only finitely many such comparisons occur for a finite pattern.
4. For a moving left point the named cap is not needed: its orbit is cofinal, so one forward-code value at this point is a cap, and its code is folded into every probe. If the left point is fixed by every code, a cofinal named cap and any sufficiently low target fixed point suffice; fixed/upper comparisons and named-versus-named comparisons are universal.
5. Lift separate strict witnesses from the lower-image action to the original action, then merge via elementary pairing. Conversely forward profiles of one point are directly observed by enlarging the finite graph by its relevant images. This proves the iff.

**Not claimed:** The actual specializations of all interfaces are still being checked, or that finite one-point orbit ages agree for all unrelated movers. The actual lower→original reflection and rank arithmetic bridges require the separate pending actual check. The fixed-or-cofinal dichotomy is a hand argument from the cofinal critical sequence and all generated criticals ≥ the generator's first critical: points below it are fixed; points at/above it have cofinal composition powers. The exact one-point invariant does not include names, thresholds, inverse images, countable conjunctions or extra arbitrary points. It is much narrower and easier to attack than the original multituple problem. The earlier countable path invariant is superseded for this purpose, not invalid.

Cloud Lean receipts:
roundup.log:'LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.right_comp' depends on axioms: [propext]
roundup.log:'LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.next_right_le' depends on axioms: [propext]
roundup.log:'LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.represent_strict' depends on axioms: [propext,
roundup.log- Classical.choice,
roundup.log- Quot.sound]
roundup.log:'LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.finite_weak_strict_transfer' depends on axioms: [propext,
roundup.log- Classical.choice,
roundup.log- Quot.sound]
--
orbit.log:'LogicUnity.CrossRepo.DotRecoverFullOrbitInvariant.moving_transfer' depends on axioms: [propext,
orbit.log- Classical.choice,
orbit.log- Quot.sound]
orbit.log:'LogicUnity.CrossRepo.DotRecoverFullOrbitInvariant.fixed_match' depends on axioms: [propext,
orbit.log- Classical.choice,
orbit.log- Quot.sound]
orbit.log:'LogicUnity.CrossRepo.DotRecoverFullOrbitInvariant.orbit_weak_strict_transfer' depends on axioms: [propext,
orbit.log- Classical.choice,
orbit.log- Quot.sound]
--
orbit-age.log:'LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff.orbit_agreement_of_age' depends on axioms: [propext,
orbit-age.log- Classical.choice,
orbit-age.log- Quot.sound]
orbit-age.log:'LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff.comparison_transfer' depends on axioms: [propext,
orbit-age.log- Classical.choice,
orbit-age.log- Quot.sound]
orbit-age.log:'LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff.orbit_age_iff' depends on axioms: [propext,
orbit-age.log- Classical.choice,
orbit-age.log- Quot.sound]

## Required absolute inbox check (17:49–17:51 CST)
All three finite-orbit modules and the generic adapter passed; these are no longer cloud-only receipts. Actual specialization still pending.
2026-12-22T17:49:24-06:00
START FiniteRoundupCore
EXIT FiniteRoundupCore 0
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullFiniteRoundupCore.lean:37:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.right_iff`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullFiniteRoundupCore.lean:40:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.pre_mono`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullFiniteRoundupCore.lean:45:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.pre_comp`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullFiniteRoundupCore.lean:54:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.lower_right`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullFiniteRoundupCore.lean:58:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.right_compare`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullFiniteRoundupCore.lean:114:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.id_val`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullFiniteRoundupCore.lean:184:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.post_eq`:
  [WellFoundedLT α]
  [WellFoundedLT β]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] [WellFoundedLT β] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullFiniteRoundupCore.lean:186:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.weakProbe_eq`:
  [WellFoundedLT α]
  [WellFoundedLT β]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] [WellFoundedLT β] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullFiniteRoundupCore.lean:188:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.strictProbe_eq`:
  [WellFoundedLT α]
  [WellFoundedLT β]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] [WellFoundedLT β] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.right_comp' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.next_right_le' depends on axioms: [propext]
'LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.represent_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore.finite_weak_strict_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
2026-12-22T17:49:27-06:00
START OrbitInvariant
EXIT OrbitInvariant 0
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitInvariant.lean:20:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullOrbitInvariant.fold_weak`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitInvariant.lean:24:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullOrbitInvariant.fold_strict`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitInvariant.lean:31:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullOrbitInvariant.foldCap_eq`:
  [WellFoundedLT α]
  [WellFoundedLT β]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] [WellFoundedLT β] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotRecoverFullOrbitInvariant.moving_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrbitInvariant.fixed_match' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrbitInvariant.orbit_weak_strict_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
2026-12-22T17:49:28-06:00
START OrbitAgeIff
EXIT OrbitAgeIff 0
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitAgeIff.lean:20:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff.orbit_agreement_of_age`:
  [WellFoundedLT α]
  [WellFoundedLT β]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] [WellFoundedLT β] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitAgeIff.lean:48:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff.comparison_transfer`:
  [WellFoundedLT α]
  [WellFoundedLT β]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] [WellFoundedLT β] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitAgeIff.lean:91:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff.Pairing.weak_merge`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitAgeIff.lean:96:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff.Pairing.strict_left`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitAgeIff.lean:101:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff.Pairing.strict_right`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitAgeIff.lean:132:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff.source_weak`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitAgeIff.lean:140:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff.source_strict`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitAgeIff.lean:147:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff.strict_subset`:
  [WellFoundedLT α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
/srv/vault/_Inbox/gemini/logic-unity/DotRecoverFullOrbitAgeIff.lean:153:0: warning: automatically included section variable(s) unused in theorem `LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff.compare_of_constraints`:
  [WellFoundedLT α]
  [WellFoundedLT β]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [WellFoundedLT α] [WellFoundedLT β] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
'LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff.orbit_agreement_of_age' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff.comparison_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff.orbit_age_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrbitAdapter.core' depends on axioms: [propext, Classical.choice, Quot.sound]
