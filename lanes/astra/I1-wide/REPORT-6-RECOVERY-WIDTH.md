# I1-wide recovery: inherited interval sources

**Six named theorems passed Lean 4.32.0-rc1, with standard axioms only.**
The unpublished Run 6/7 patches were unavailable.
[InheritedPiece.lean](../../../lean/LogicUnity/Lanes/AstraA8/InheritedPiece.lean)
reconstructs the crossing-case provenance argument from the user's summary
and extends provenance through a further inner return.
It does not reconstruct the former commit tree or verification receipts.

## Crossing-case reconstruction

`Failure.inherited_sources` starts with an actual preceding `Test o V` and
`Link o V t T r`, a failure at `T ++ [r]`, and the existing `Earlier`,
`OnlyLate`, late-cut and `Flex` premises. Its extra hypothesis is
`o.K.length < p`.

The theorem retains the actual witness produced by `Failure.traced`:
the insertion, relocated test, literal source route, next link, supplier,
source address, six-entry terminal, flexible prefix, failure, and whole
`Traced` certificate. It derives the following additional facts for that
same witness, with `a = relocate (copyOp T r) p d K`:

```lean
hd q ≤ src r
K.length < cutHi q
Piece (o.H ++ V) (cutLo q - 1) (K.drop (cutLo q - 1))
TransGen (StepR rawStep) (a.H ++ B) T
```

For `E = K.drop (cutLo q - 1)` and `M = E.map (mapRow (act q))`, it then
provides an operator `b` with `¬Acc JumpRequest b` and one of two alternatives:

```lean
Trial (o.H ++ V) W M b ∧ Six (W ++ M)
```

or

```lean
∃ D, spanRows W q = E ++ D ∧
  Trial T (W ++ M) (D.map (mapRow (act q))) b ∧
  Six (W ++ M ++ D.map (mapRow (act q)))
```

The inherited interval comes from `Link.interval`, because the next lower
cut is exactly `p+d`. `exit_gap` and `Failure.clean_gap` put the upper cut
strictly beyond `K`, supplying the remaining hypotheses of `two_sources`.
The second trial is bounded by the preceding ranked prefix `T`: the copy
input is `T.take (cutHi r-1)`, a proper prefix under `cutHi r≤p≤T.length`.
The proof does not identify the two trial sources.

## Preservation and a further inner return

```lean
theorem Piece.reinsert (s : Piece U n (T.drop n)) (cut : n+1≤p)
    (bound : p≤T.length) (i : Insert p T d K) :
    Piece U (p+d-1) (K.drop (p+d-1))
```

An existing suffix certificate survives a further insertion at or beyond
its certified cut, with the same source bound `U`. The new suffix omits
the inserted rows. This can be applied repeatedly at nondecreasing cuts.
It does not prove that the `Earlier`, `OnlyLate`, or `Flex` hypotheses
needed to select another failure survive an iteration.

`Link.shifted_interval` separates the insertion address `c` from the
address `p` of the inherited suffix:

```lean
theorem Link.shifted_interval (v : Test o V) (l : Link o V t T r)
    (pos : 3≤c) (cut : c≤p) (cross : o.K.length<p) (bound : p≤T.length)
    (i : Insert c T d K) :
    Piece (o.H++V) (p+d-1) (K.drop (p+d-1))
```

The insertion itself can occur within the old context. Only the extracted
suffix must begin beyond that context. Its proof crops `Link.piece`, then
uses the insertion's exact tail identity and `Piece.shift`.

`Failure.inner_sources` applies this to the actual witness returned by
`inner`. Its premises are the existing `inner` premises together with the
preceding test/link and `o.K.length<cutHi q`. The preceding crossing result
provides that upper-cut bound. The next insertion occurs at `cutLo q`,
while the next source is `j+e`, where `cutHi q≤j`. Consequently `j` is
beyond the old context even when the insertion is inside it.

The theorem retains every field returned by `inner` and adds

```lean
Piece (o.H++B) (j+e-1) (L.drop (j+e-1))
TransGen (StepR rawStep) (a.H++D) W
```

If the resulting terminal `u` has `3≤hd u`, its copied failure again
splits into a failed trial on the preceding test input `o.H++B`, or a
failed trial on the preceding ranked prefix `W`. The actual second
successor is retained throughout. This is a further provenance step,
including a particular case of insertion within the old context.

The other named helpers are `Trial.rebase` and
`Failure.copy_source_strict`. Each source comparison is strict literal
raw reach; no numerical rank or ordinal is assigned.

## Remaining obstruction

If the extracted suffix itself begins at `p ≤ o.K.length`, it can
contain the preceding operator's own context. `Link.piece` certifies only
the appended image from a strict descendant of `o.H ++ V`; it does not
certify that context.
The `Origin` and `Traced` marks preserve source, head and stamp for input
rows, but cannot replace a `Piece` certificate for those context rows.
An additional context-provenance invariant is still needed for this case.
The new inner theorem returns `Flex (cutLo q+e) Y`, whereas the next
source is `j+e`. It does not move `Flex` to that later source, establish
`Earlier` there, or prove `3≤hd u` unconditionally. Those distinctions
prevent an unsupported iteration to a global termination theorem.

Clean width six, `LateClosure Six`, `FourTest`, unconditional `Ranked p_BO`,
and `general_i1` remain open. All failure results above are conditional;
none asserts the existence of a failed valid pattern.

## Verification

All six named theorems passed fresh source elaboration, producing the module's
`.olean`. From `lean/verification`, using the pinned Lean executable:

```sh
LEAN_NUM_THREADS=1 lake env lean -R .. \
  ../LogicUnity/Lanes/AstraA8/InheritedPiece.lean \
  -o .lake/build/lib/lean/LogicUnity/Lanes/AstraA8/InheritedPiece.olean
```

Every named theorem has a successful `#print axioms` check. `Trial.rebase`
and `Piece.reinsert` use `propext` and `Quot.sound`; the other four also use
`Classical.choice`. There are no additional axioms and no `sorry`, `admit`,
or `native_decide` in the module. Lean emitted only two style warnings about
an unnecessary `<;>` around `convert` and `omega`; there were no errors.
The canonical cumulative gate also passed: 927 local modules, fresh suite
elaboration, and 4,441 audited declarations across all 94 lane modules,
including 550 private helpers. All six width theorems are individually
present in the audit. Independent review checked all 945 source hashes and
23 archived command logs. See
[A-R789](../../../tracks/A-reflection-algebra/notes/A-R789.md) and the
[final receipt](../../../lean/verification/results/i1-lanes-recovery-final.json).

An independent static cross-review confirmed the quantifier scope, the
separation of insertion and extraction addresses, preservation of the actual
selected successors, and the stated limits on iteration.
