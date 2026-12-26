# CROSS-ROOT names on the full ladder

25 December 2026, Codex. Import `LogicUnity.CrossRepo.CodexCrossRootCoverage`. All declarations below are in `LogicUnity.CrossRepo.CodexCrossRoot`. The source is under `lean/LogicUnity/CrossRepo/CodexCrossRoot*.lean`.

## Scope

**The class problems in the CROSS-ROOT roadmap row are proved. The unrestricted `RoadCrossRoot.Open.MainQuestion` remains open.** Each `Names` theorem supplies a single partial recursive program on tapes, correct for valid tapes in its class carrying a raw rank below H. No rank oracle or large-cardinal assumption is required. The proofs give no feasible running-time bound. E here denotes a CROSS-ROOT class, separate from the programme's signed closure problem.

| Declarations | Original targets |
|---|---|
| `jumpTab`, `startTab` | `RoadCrossRoot.Jump.JumpTab`, `RoadCrossRoot.Jump.StartTab` |
| `namesC`, `namesA` | `RoadCrossRoot.Open.NamesC`, `RoadCrossRoot.Open.NamesA` |
| `namesB`, `namesJ`, `namesE`, `namesG` | `RoadCrossRoot.Open.Names` on `Back.OrdB`, `Entry.OrdJ`, `OutsideFour.OrdE`, `Tail.OrdG` respectively |
| `comparesC`, `comparesA`, `comparesB`, `comparesJ`, `comparesE`, `comparesG` | `GeminiCrossRootNamesBridge.ComparesOn` on the six classes |
| `mulPow`, `nextP`, `jumpP`, `epsP` | `GeminiCrossRootNamesBridge.HasNameMulPow` and `RoadCrossRoot.NOrdE.NextP`, `JumpP`, `EpsP` |
| `succAll`, `basesBelow`, `fixedBelow`, `fixedAll` | `RoadCrossRoot.Open.SuccAll`, `BasesBelow`, `FixedBelow`, `FixedRule (fun _ => True)` |

These results leave the counterexamples to earlier specific programs using tabS and tabU intact.

## How the proofs work

* `Tall.fixed_iff` recognizes epsilon ranks from the last pointer on a family descending from the seed of C. The later rows are copies of row 4 or refer to rows ≥ 5. At a copy of row 4 one reads a self-power. A descent to a successor epsilon forces a literal two-row jump, since its approximants cannot all be epsilon numbers. `advance_below` and `advance_test` turn this into a finite certificate. The computable `lowTable` checks a proposed walk and falls back to a known atom on failure. Combining it with tabU yields `fullTable_spec` for every εₐ below H.
* Keeping row 4 copies with their feedback rows gives `framed_below`. The pair first crossing the requested εₐ witnesses a self-copy at ε_d with d ≤ a < d + ε_d. `index_reports` reads d from the last two units. Above C, `higher_ok` shows that a higher step stays put or reaches a fixed point of epsilon. The remaining steps add a block rank to the index. `graph_full` enumerates certified pairs of names for x and εₓ. It gives `epsP`, `epsilon_inverse`, `ix_program`, and `arbitrary_jump` for ε_(ix(x)+y), where ix(x) indexes the next epsilon strictly above x.
* `free_closed` forces literal closures at successor fixed points below C. `Windows.derivative_window` supplies the higher closures using a parameterized version of the coefficient and position induction in Claude's `RoadCrossRootJumpChain` and Gemini's `GeminiCrossRootEpsBlocks`. `nextZeta` computes the least fixed point of epsilon strictly above any named x. `fixedAll` gives the full fundamental sequence at every successor ζ. `core_fixed` proves each entry of C is fixed by epsilon, without identifying its index.
* `substitute_rank` and `raise_rank` work over **every** nonempty block. The first accepts an arbitrary index block and the second realizes the next ζ. `names_derivative` and `compares_derivative` cover OrdG together with a recursive class closed under these operations. `treeTest_iff` decides the subgrammar `TreeTape` of rooted trees over `Wide.LeafA`, products, powers, self-powers, jumps, substitutions and derivatives.

## Reading arbitrary coefficients

* `Weak U x` allows deletion. It records linked rows, validity, stability and the rank of `stem ++ U`. The side condition `Back.Pre U` checks just the first three. `weak_substitute` and `weak_raise` carry the index and derivative laws to this setting.
* The right factor of a product need not literally occur in the call tree. `layer_right_ranked` gets its rank from the host. For tied ranks, `flat_layer` compares the heights of the subtrees of rank-preserving calls. The special call through pointer 3 strictly decreases rank. Together with length this gives `before_induction`, a well-founded order on valid ranked tapes.
* `split_rule` removes every tape that admits a finite `SplitTape` test. These are products, powers, substitutions and a derivative followed by a product, with both operands allowed to be arbitrary qualifying weak tapes. `Words.word_rule` removes every `Words.WordTape` consisting of a nonempty prefix followed by a nested word of self-powers, products, powers, concatenations, closures and double closures. Each nonempty coefficient only has to pass Pre. The program reads its name by applying the earlier-tape subroutine. `Words.findWord_iff` proves exact recognition.
* `WeakWords.names_words` and `WeakWords.compares_words` give the original names and comparison targets unconditionally for `WeakWords.WordClass`. It starts with all blocks of OrdG, freely mixes these operations, backwards M steps and deletion steps, then adds all the joint tape constructors. `WeakWords.right_build` also works from any seed supplied with a sound staged search for weak block names. `WeakWords.of_derivative` and `WeakWords.strict_words` show strict extension of the previous class `WithDerivative`. The 11-row prime `cutPrime` has a deletion in its cone and rank ε_(ε₀).

## Exact remaining question

`WeakWords.main_iff_remaining` gives

```lean
RoadCrossRoot.Open.MainQuestion ↔
  RoadCrossRoot.Open.Names (fun P => RoadCrossRoot.Joint.Prime P ∧
    ¬ WeakWords.WordClass P ∧ ¬ SplitTape P ∧ ¬ Words.WordTape P)
```

`WeakWords.cone_stand_in` finds a tape of the same rank in a chain cone for every qualifying input of WordClass. In the other direction, `WeakWords.main_iff_stand_in` leaves exactly `RoadCrossRoot.More.Finds Bare WeakWords.WordClass`. Thus finding a valid representative of the same rank in the new class for each remaining tape would suffice.

`WeakWords.bare_iff` identifies the predicate on the right of the displayed equivalence with `Bare`. Prime excludes composite cases, proper isolated sums and isolated omega-pointer bodies. The equivalence does not need a decision algorithm for the word class. `main_iff_bare_rule` equivalently asks for a single partial recursive step on Bare. It can call a supplied naming program on any valid ranked tape earlier in the order by rank, height of the rank-preserving call tree and length. The converse uses Kleene's recursion theorem. The order is used only to prove correctness.

`Words.bare_cut` constrains the remaining **stable linked** cases. The final cut must point to a position ≥ 5 and enclose a nonempty body with no word parse. Inside that cut, either an upper row differs from the self-power stub or two high pointers have targets q and p at rows i and j with 4 < q < p ≤ i < j. The latter includes touching endpoints. These conditions are necessary and do not give a step for the remaining inputs. Unstable tapes and tapes outside the linked format are also still in scope.

## Checks

Targeted Lean runs with `-j2` and the project's compiled prerequisites. The module suffixes in dependency order are Rows, Fixed, Advance, Table, Starts, Outside, Prime, Index, LowGraph, Higher, HighCode, HighGraph, Epsilon, Digits, Successors, Free, Windows, Zeta, AllFixed, Derivative, Insertion, WeakIndex, WeakFactors, Flat, Rule, Split, Harness, SplitWitness, Unsplit, Words, WordCode, WordAct, WordRule, WordCrossing, Obstruction, Algebra, Generators, FreeNames, Includes, Boundary, Trace and Coverage. `Check.lean` and `Check.log` record 40 signatures, 146 individual axiom reports and the full audit of 1456 declarations including 1026 theorems across 42 modules. Only propext, Classical.choice and Quot.sound occur.
