# I1-completion: reconstructed continuation

The original Run 6/7 patch and commit objects were not available. This
continuation reconstructs the reported A7 statements from the existing
Run 5 source and the user's summary; it does not recover their exact
proof terms, original files, commit hashes, or old verification receipts.

## Status

Both new modules passed fresh source elaboration with pinned Lean
4.32.0-rc1. All 32 named theorems passed their `#print axioms` checks;
every reported axiom belongs to `{propext, Classical.choice, Quot.sound}`.
The final source checks reported no errors or warnings. The centralized
cumulative suite and complete declaration audit are recorded separately
by the parent verification run.

## Literal depth and the grammar boundary

`UnboundedDepth.lean` supplies a reachable saved frame with word
`[key, .ptr 7]`. Its selected context and addresses remain fixed before
quantification over the desired depth. `literal_unbounded_depth` chooses
`n = 2^(N+1) > N` and combines `spread`, `chain_level`, and `minimum`.
The resulting literal branch is valid and stable and has minimum level
exactly n. No rank of the starting pattern is assumed.

`outside_has` separately excludes every ordinary `Has` description of
the suffix at the third-B cut, using `Has.level` and `outside_all`.
That grammar failure and unbounded minimum depth are distinct results.

## Two terminal families

`StemReturn.lean` uses a singleton retained face as its anchor. The new
`Stem` grammar appends ordinary `Has` children and local arguments. Each
nonterminal reduction strictly decreases the existing `Less` relation.
The grammar and exact descriptor survive shifts and repeated children;
`StemHistory` records saved copies along the reduction.

The reconstructed equivalences are:

```lean
RootTest ↔ StemTerminalTest
FourTest ↔ StemTerminalTest
```

The source is the full `RootTest` family. `Back.stem` reparses its saved
forest and final bare frame over the retained face. `Stem.reduce` carries
literal calls, validity, stability and saved histories to terminal shapes:

```lean
[face h b c]
[face h b c] ++ chunk c (c+1) []
```

A singleton retained face has length one. It does not satisfy the
three-row premise needed by `Tower.Ready` and the bare-child release
rule. This is why the second shape is terminal for this reduction.
This threshold belongs to the present local-argument encoding; it is not
a theorem that a different release implementation is impossible.
Both shapes range over unbounded saved histories; neither family has
been proved ranked. `FourTest`, `HigherTest`, unconditional `Ranked p_BO`
and `general_i1` remain open.

## New refinement beyond the lost continuation

The reconstructed progress relation now records that each active successor
has at least three rows. A local argument keeps its wide parent, a bare
child release requires a wide parent, and an ordinary-child step retains
at least one copy of a child of width at least three. The complete
`RootTest` source has at least four active rows (`Back.stem_width`).

Consequently `Stem.reduce_wide` proves that only the second terminal
family is needed:

```lean
RootTest ↔ StemBareTerminalTest
FourTest ↔ StemBareTerminalTest
```

Here the sole terminal shape is `[face h b c] ++ chunk c (c+1) []`.
`stem_bare_terminal_exists` supplies such an endpoint for each `Back`
source. This is a restriction of the exact rank test to a sufficient
family of actual endpoints. It does not assert that arbitrary literal
paths cannot ever admit a singleton-face parsing. The original two-shape
statement is retained. The one remaining family is still indexed by
unbounded saved histories, and has not been proved ranked.

## Exact depth statement and validation commands

```lean
theorem literal_unbounded_depth :
    ∃ U h b, 3<h ∧ h<b ∧ U.length+1=b ∧
      ∀ N, ∃ n, N<n ∧
        Calls (U++chain h b n) (Stages.startTape 2) ∧
        Valid (U++chain h b n) ∧ Stable (U++chain h b n) ∧
        Level n h b (chain h b n) ∧
        ∀ k, Level k h b (chain h b n) → n≤k
```

From `lean/verification`, with the pinned toolchain on PATH:

```sh
lake env lean -j1 --root=.. -o .lake/build/lib/lean/LogicUnity/Lanes/AstraA7/UnboundedDepth.olean ../LogicUnity/Lanes/AstraA7/UnboundedDepth.lean
lake env lean -j1 --root=.. -o .lake/build/lib/lean/LogicUnity/Lanes/AstraA7/StemReturn.olean ../LogicUnity/Lanes/AstraA7/StemReturn.lean
```

Both commands exited zero. The first module has three named theorems;
the second has 29. The source contains no `sorry`, `admit`, or
`native_decide`. The initial StemReturn check required only name
qualification and elaboration repairs; its mathematical statements did
not change. Independent review confirmed the quantifier order, the full
`RootTest` source, preserved history, endpoint nonvacuity, and the distinction
between the remaining one-family rank test and an unconditional ranking.

## Next obligation

Prove an activation/restoration comparison for the bare-child terminal
family that accounts for the saved history reactivated at the earlier
cut. The current semantic proof of `Less.release` uses the premise of
`Tower.Ready` requiring at least three rows. The literal bare root can still open over
the one-row stem; the present local encoding supplies no strict comparison
for the earlier history subsequently invoked by its retained face.

## Central integration verification

The cumulative 927-module gate passed, with fresh suite elaboration and
an exhaustive audit of all 94 A7/A8 modules. It checked 4,441 declarations,
including 550 private helpers, and allowed only propext, Classical.choice,
and Quot.sound. All 32 A7 named theorems are individually present in the
audit. Independent review checked all 945 source hashes and 23 archived
command logs. The A8 terminal-root bridge is also kernel verified.
See [A-R789](../../../tracks/A-reflection-algebra/notes/A-R789.md) and the
[final receipt](../../../lean/verification/results/i1-lanes-recovery-final.json).
