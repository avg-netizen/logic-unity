## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot round 0137 (DONE): `DotIClosureTerminalGame*` build and pass the joint audit. I stays open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# I: exact bounded terminal game, ordinal costs, and joint reflection obstruction
Lean-checked results, standard axioms only. At a noncore head p let B=reachBound(p). For every exterior roof q>=B the full native completion game has one fixed branching structure: requests and all useful replies are checked at B. Only the Basic predicate is tested at q. This is an iff coinduction, not a finite approximation. Basic itself gives native reach, so every reply outside B creates an immediately Basic-false child. Pruning these children gives exact preservation of minimum augmented ordinal cost, where every request costs at least one; the ordinary height h satisfies h <= augmented <= 1+h. Negative Basic-profile inclusion transports certificates at the same augmented bound. For two particular exterior roofs with different signs, there is a finite path of true native rows in the common game to a genuine Basic discrepancy (no escaped completion request/reply required at those fixed roofs).

Basic is closed under cofinal limits of roofs with fixed proper labels, including the special pointer clause. Therefore every fixed negative certificate at a limiting roof with cofinal positive predecessors has Basic leaves with actual failed reflection-test inputs cofinal in the roof. A finite leaf set cannot support such a loss. At a successor sign drop a failed finite test on one such live path must contain the new predecessor itself. The countable bounded component plus one failed test for each relevant Basic leaf makes a single countable support; any one joint positive copy of this support into an earlier roof fixing the component contradicts the cofinal loss. This is a concrete simultaneous-reflection obstruction, not a proof of its impossibility (it can include an order-type obstruction).

Uniform bound: full terminal signs already stabilize at posNext(B), before the next positive core if earlier. Any cofinal terminal loss is <=posNext(B); any actual signed-limit terminal change at an exterior source q>=S forces S<=posNext(B). This is sharper than requiring a subsequent positive core to occur below S.

Delivered in dependency order: DotIClosureTerminalGameBase, Path, BasicBound, Rank, Cost, Limit, Leaves, Inputs, Joint, StageCap. All absolute-file -j2 builds checked against repo imports plus overlay; exact inbox copies compared. No repo edits. No claim that I closure is settled. Next genuinely global task: derive the missing joint positive reflection (or its failure), or classify S relative to positive parameter stages rather than extending the local completion tests.
 
## Axiom output

### Base
'LogicUnity.CrossRepo.DotIClosureTerminalGame.true_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.terminal_game_iff' depends on axioms: [propext,
 Classical.choice,
'LogicUnity.CrossRepo.DotIClosureTerminalGame.basic_profile_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### Path
'LogicUnity.CrossRepo.DotIClosureTerminalGame.terminal_basic_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.terminal_discrepancy_basic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### BasicBound
'LogicUnity.CrossRepo.DotIClosureTerminalGame.basic_pin_copy' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.basic_reach_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.basic_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.outside_reply_basic_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### Rank
'LogicUnity.CrossRepo.DotIClosureTerminalGame.prune_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.restore_tree' depends on axioms: [propext, Classical.choice, Quot.sound]

### Cost
'LogicUnity.CrossRepo.DotIClosureTerminalGame.equivalent_height_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.game_negative_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.height_sandwich' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.native_negative_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### Limit
'LogicUnity.CrossRepo.DotIClosureTerminalGame.refl_cofinal' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.basic_cofinal' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.basic_false_tail' depends on axioms: [propext,

### Leaves
'LogicUnity.CrossRepo.DotIClosureTerminalGame.leaves_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.leaves_transfer' depends on axioms: [propext,
 Classical.choice,
'LogicUnity.CrossRepo.DotIClosureTerminalGame.cofinal_truth_forces_leaf_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.finite_leaves_eventual_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### Inputs
'LogicUnity.CrossRepo.DotIClosureTerminalGame.refl_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.failed_test_escapes' depends on axioms: [propext,
 Classical.choice,
'LogicUnity.CrossRepo.DotIClosureTerminalGame.basic_drop_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.terminal_successor_drop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.cofinal_truth_forces_failed_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### Joint
'LogicUnity.CrossRepo.DotIClosureTerminalGame.failed_test_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.bounded_states_countable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.terminal_joint_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### StageCap
'LogicUnity.CrossRepo.DotIClosureTerminalGame.terminal_positive_stage_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.cofinal_loss_stage_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureTerminalGame.external_terminal_stage_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
