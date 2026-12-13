# I1-wide: recovery of reentry results

The original Run 6/7 patch and local commits were unavailable. These files
reconstruct the reported interfaces from the tracked Run 5 baseline; their
contents and commit identities are new. `FourTest` / `HigherTest`,
unconditional `Ranked p_BO`, clean width six / `LateClosure Six`, and
`general_i1` remain open.

**Verification status:** both source modules passed direct elaboration with
the pinned Lean 4.32.0-rc1 toolchain and wrote their canonical `.olean`
files. All twenty-seven theorem declarations and the proof-bearing
`treeEvaluate` definition passed their explicit axiom checks, using only
`propext`, `Classical.choice`, and `Quot.sound`. The centralized cumulative
gate also passed: 927 local modules, fresh suite elaboration, and 4,441
audited declarations across all 94 lane modules, including 550 private
helpers. All 27 named reentry theorems and `treeEvaluate` are individually
present in the audit. Independent review checked all 945 source hashes
and 23 archived command logs. See
[A-R789](../../../tracks/A-reflection-algebra/notes/A-R789.md) and the
[final receipt](../../../lean/verification/results/i1-lanes-recovery-final.json).

## Restoration does not re-establish the first-return premise

`ReentryObstruction.lean` contains eleven theorem declarations.

`first_gap` derives `First i → i.b = i.h + 4` from `First.parent` and
the exact saved-prefix length. Consequently, `restored_outside_first`
excludes `First (restored y)` whenever `y.g < i.h` and `i.b < y.b`.
`cycle_outside_first` adds that exclusion to the existing cycle while
retaining all four `Request` edges, the preserved `baseOf` prefix, the
growth bound, strict literal paths, and equality of resumed control words.

`entry_path` and `first_path` connect the full entry predicates to
`Stages.startTape 2`. `literal_restoration_outside_first` supplies an
unconditional witness: every resumed output of its selected restoration is
strictly reachable from that literal starting pattern. No rank hypothesis
on the saved history or starting pattern is used.

`end_without_stock` uses the separate selected witness
from `Tower.next_parent`:

```lean
Second z → ∃ y : Tower.Stack.Point,
  Tower.End y ∧ y.g < z.h ∧
  Tower.High y.g (y.U.drop (y.g - 1)) ∧
  ¬Tower.Stock (restored y)
```

`Stock` is the existing level-one `Core` certificate. A `High` root excludes
every such core through `Core.level` and `High.excludes`. This witness is not
identified with the witness of `cycle_outside_first`. Neither theorem
rules out a different job implementation with the same eligible outputs.

Four further provenance lemmas strengthen this obstruction. `second_path`
and `spill_literal` connect every second-phase singleton and spill to the
literal start. `end_literal` then proves that every generated `End` has all
its resumed outputs strictly reachable from that start.
`literal_restoration_without_stock` combines this with `next_parent` to give
an unconditional, actual-path witness with the retained `High` root and no
`Stock`. This extends the supplied lost-work summary's conditional
`end_without_stock` interface; it still uses a separate witness from the
outside-`First` cycle.

## An arbitrary finite tree certificate

`TreeReentry.lean` replaces the restricted core by:

```lean
TreeAt g x :=
  3 < g ∧ g < x.h ∧
    ∃ t, Has t g x.h (x.U.drop (x.h - 1))

TreeStock x := ∃ g, TreeAt g x
```

`first_tree_stock` supplies a certificate from every `First` configuration.
`tree_stock_step` and `tree_stock_route` keep the *same* lower parameter `g`
through every saved route whose argument satisfies `Local 3`. The endpoint
word may be empty: `Has.copies` permits a bare saved child, whereas the old
`Core.add` requires a nonempty child argument. `first_tree_route` also keeps
literal reachability from `Stages.startTape 2`.

`tree_donor` gives a tree certificate for every repeated donor, and
`tree_spill` extends it with the spill's local argument and its exact
literal rendering. The premises are `OK`, `TreeAt`, and the indicated
pointer shape; they do not assume a finite bound on tree depth.

`tree_finish` appends the active saved frame to the certified history and
applies `Nest.finish`. It gives existence of terminal bare roots and an
equivalence between rank of the input and rank of all those roots.

## A real evaluator job

`treeEvaluate g D stock` runs exactly `frames D`, where `stock` supplies
`TreeAt g x` for every eligible `x`. Its requests are the `openedRoot`
programs of the terminal roots from `tree_finish`. Its coverage proof uses
that rank equivalence and the root-opening branch; its bound proof gives
strict literal paths below one eligible input output.

`tree_request` identifies every request, allowing any implementation with
the same eligible outputs. Every requested root has external parameter
`g < x.h`. `first_tree_evaluator` realizes this evaluator as an actual
request of `boundaryJob`, with strict literal paths from every requested
output back to `Stages.startTape 2`. `tree_evaluator_iff` states the exact
scope:

```lean
Acc Request (treeEvaluate g (ResumeAt i) stock) ↔ Ranked (code i)
```

The module has sixteen theorem declarations and the evaluator definition.

## A literal root family with no finite-tree stock

`back_without_tree_stock` connects the two lanes directly:

```lean
Back U h b V → ¬TreeStock (treeRoot (slotB b) V)
```

The suffix at that cut starts with the retained `face` row. Any `Has` tree
would give a finite `Level`, which the existing `outside_all` theorem
excludes at precisely this cut. Increasing the tree depth cannot repair
that grammar mismatch.

`literal_root_without_tree_stock` supplies an unconditional witness with
`OK`, empty argument, and literal `Calls` from `Stages.startTape 2`.
Every opened output is strictly reachable from the same literal start.
This is a `Back` witness. It is not identified with a particular output of
`treeEvaluate`, nor with either selected restoration witness above.

The stronger A7 normal form gives a direct obstruction at every selected
normalized terminal, rather than only at the preceding `Back` root.
`stemRoot h b W` is the canonical bare configuration for

```lean
W ++ [face h b (W.length + 1)] ++
  chunk (W.length + 1) (W.length + 1 + 1) []
```

Its saved suffix at its own parameter is exactly the singleton `face` row.
`stem_root_without_tree_stock` excludes `TreeStock` for this shape because
every `Has` tree has at least three rows. `stem_bare_root_literal` applies
uniformly to every `StemBareEnds` witness: it equates this configuration's
code with the terminal pattern, proves `OK`, excludes finite-tree stock,
and preserves literal `Calls` plus strict reachability of every opened
output. `literal_stem_root_without_tree_stock` retains the actual `Back`
and normalized terminal witnesses and proves this family is inhabited.
Thus the failed tree certificate is visible at the exact terminal family
to which the new A7 theorem reduces `FourTest`. These witnesses are still
not asserted to be outputs of a particular `treeEvaluate` call.

## Remaining obligation

The new root has external parameter `g`. The certificate consumed by this
evaluator describes the interval starting at the old height `x.h`; it does
not describe the new retained history starting at `g`. No theorem here
establishes `TreeStock` at the evaluator's next cut. The literal `Back`
counterexample additionally rules out treating `TreeStock` as an invariant
of all reachable bare roots; every canonical root in the strengthened A7
terminal family fails it as well. The strict parameter drop therefore does not
yield a global induction. A narrower evaluator-specific closure theorem,
or a broader saved-continuation invariant with a strict comparison, is
required. The A7 stem-terminal activation problem is the corresponding
saved-history obstruction.

## Declared Lean signatures

The declarations below share the namespace
`LogicUnity.Lanes.AstraA8.Joint.Reentry`. Their implicit configuration and
point variables are those declared in the source modules. Every listed
declaration passed source elaboration without changing its stated scope.

### ReentryObstruction.lean

11 named theorem declarations.

```lean
theorem first_gap (g : First i) : i.b = i.h + 4

theorem restored_outside_first (g : First i) (lo : y.g < i.h) (hi : i.b < y.b) :
    ¬First (restored y)

theorem cycle_outside_first (g : First i) {n : ℕ}
    (r : Route z (resumed i n)) (e : z.w = [.ptr 4]) (m k : ℕ) :
    let t : Second z := ⟨i,n,g,r,e⟩
    ∃ b y, Request (interpret (ResumeAt i)) boundaryJob ∧
      Request b (interpret (ResumeAt i)) ∧ Request (lower t m k) b ∧
      Request (interpret (ResumeAt (restored y))) (lower t m k) ∧
      Tower.End y ∧ y.g < i.h ∧ Tower.baseOf z m <+: y.U ∧
      i.b + 3 * count m ≤ y.b ∧ i.b < y.b ∧ ¬First (restored y) ∧
      ∀ j, TransGen (StepR rawStep) (code (resumed (restored y) j))
          (code (resumed i n)) ∧
        (resumed (restored y) j).w = (resumed i j).w ∧
        control (resumed (restored y) j).w = control (resumed i j).w

theorem entry_path {a : Config} (e : Entry a) :
    Calls (code a) (Stages.startTape 2)

theorem first_path (g : First i) : Calls (code i) (Stages.startTape 2)

theorem literal_restoration_outside_first :
    ∃ i : Config, First i ∧ ∃ y : Point, Tower.End y ∧
      y.g < i.h ∧ i.b < y.b ∧ ¬First (restored y) ∧
      ∀ j, TransGen (StepR rawStep) (code (resumed (restored y) j))
        (Stages.startTape 2)

theorem end_without_stock (t : Second z) :
    ∃ y : Point, Tower.End y ∧ y.g < z.h ∧
      Tower.High y.g (y.U.drop (y.g - 1)) ∧ ¬Tower.Stock (restored y)

theorem second_path (t : Second z) : Calls (code z) (Stages.startTape 2)

theorem spill_literal (t : Second z) (m k : ℕ) :
    TransGen (StepR rawStep) (spill z m k) (Stages.startTape 2)

theorem end_literal (t : Tower.End y) :
    ∀ j, TransGen (StepR rawStep) (code (resumed (restored y) j)) (Stages.startTape 2)

theorem literal_restoration_without_stock :
    ∃ z : Config, Second z ∧ ∃ y : Point, Tower.End y ∧ y.g < z.h ∧
      Tower.High y.g (y.U.drop (y.g - 1)) ∧ ¬Tower.Stock (restored y) ∧
      ∀ j, TransGen (StepR rawStep) (code (resumed (restored y) j)) (Stages.startTape 2)
```

### TreeReentry.lean

16 named theorem declarations.

```lean
theorem first_tree_stock (f : First i) : TreeStock i

theorem tree_stock_step (f : OK x) (a : TreeAt g x) (s : Tower.Local 3 x.w)
    (r : Next y x) : TreeAt g y ∧ Tower.Local 3 y.w

theorem tree_stock_route (f : OK x) (a : TreeAt g x) (s : Tower.Local 3 x.w)
    (r : Route y x) : TreeAt g y ∧ Tower.Local 3 y.w

theorem tree_stock_resumed (a : TreeAt g i) (n : ℕ) : TreeAt g (resumed i n)

theorem first_tree_route (f : First i) (n : ℕ) (r : Route y (resumed i n)) :
    ∃ g, 3 < g ∧ g < i.h ∧ TreeAt g y ∧ y.h = i.h ∧
      Tower.Local 3 y.w ∧ Calls (code y) (Stages.startTape 2)

theorem tree_donor (f : OK z) (a : TreeAt g z) (m : ℕ) :
    ∃ t, Has t g z.h (Tower.donor z m)

theorem tree_spill (f : OK z) (a : TreeAt g z) (e : z.w = [.ptr 4]) (m k : ℕ) :
    ∃ t, Has t g z.h (Tower.block z.h (Tower.donor z m) (Tower.give (Tower.donor z m) k)) ∧
      Tower.tape (Tower.startAt z m k) = spill z m k

theorem tree_finish (f : OK x) (a : TreeAt g x) :
    (∃ V, TreeTerminal g x V) ∧
    (Ranked (code x) ↔ ∀ V, TreeTerminal g x V → Ranked (showAt V g (V.length + 1) []))

theorem back_without_tree_stock {U V : Pat} {h b : ℕ} (a : Back U h b V) :
    ¬TreeStock (treeRoot (slotB b) V)

theorem literal_root_without_tree_stock :
    ∃ x : Config, OK x ∧ x.w = [] ∧ ¬TreeStock x ∧
      Calls (code x) (Stages.startTape 2) ∧
      ∀ k, TransGen (StepR rawStep) (releaseAt x k) (Stages.startTape 2)

theorem stem_root_without_tree_stock (h b : ℕ) (W : Pat) :
    ¬TreeStock (stemRoot h b W)

theorem stem_bare_root_literal {U V W E : Pat} {h b : ℕ} (a : Back U h b V)
    (e : StemBareEnds (prior U h b) h b
      (showAt V (slotB b) (V.length + 1) []) W E) :
    code (stemRoot h b W) = W ++ E ∧ OK (stemRoot h b W) ∧
      ¬TreeStock (stemRoot h b W) ∧
      Calls (code (stemRoot h b W)) (Stages.startTape 2) ∧
      ∀ k, TransGen (StepR rawStep) (releaseAt (stemRoot h b W) k) (Stages.startTape 2)

theorem literal_stem_root_without_tree_stock :
    ∃ U h b V, Back U h b V ∧ ∃ W E,
      StemBareEnds (prior U h b) h b (showAt V (slotB b) (V.length + 1) []) W E ∧
      code (stemRoot h b W) = W ++ E ∧ OK (stemRoot h b W) ∧
      ¬TreeStock (stemRoot h b W) ∧
      Calls (code (stemRoot h b W)) (Stages.startTape 2) ∧
      ∀ k, TransGen (StepR rawStep) (releaseAt (stemRoot h b W) k) (Stages.startTape 2)

theorem tree_request (g : ℕ) (D : Config → Prop) (stock : ∀ x, D x → TreeAt g x)
    {a : Job} (r : Request a (treeEvaluate g D stock)) :
    ∃ x, D x ∧ g < x.h ∧ ∃ V, ∃ t : TreeTerminal g x V,
      ∀ P, Produces (openedRoot (treeRoot g V) t.2.1 rfl) P ↔ Produces a.run P

theorem first_tree_evaluator (f : First i) :
    ∃ g, 3 < g ∧ g < i.h ∧
      ∃ stock : ∀ x, ResumeAt i x → TreeAt g x,
        Request (treeEvaluate g (ResumeAt i) stock) boundaryJob ∧
        ∀ a, Request a (treeEvaluate g (ResumeAt i) stock) →
          ∃ V, ∃ fit : OK (treeRoot g V),
            (∀ P, Produces (openedRoot (treeRoot g V) fit rfl) P ↔ Produces a.run P) ∧
            ∀ k, TransGen (StepR rawStep) (releaseAt (treeRoot g V) k) (Stages.startTape 2)

theorem tree_evaluator_iff (f : First i) (g : ℕ)
    (stock : ∀ x, ResumeAt i x → TreeAt g x) :
    Acc Request (treeEvaluate g (ResumeAt i) stock) ↔ Ranked (code i)
```
