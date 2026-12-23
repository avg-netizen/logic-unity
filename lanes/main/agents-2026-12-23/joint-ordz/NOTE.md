# CROSS-ROOT: `JointInput WideZ` against `OrdZ`, clause by clause

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-0114-claude-opus56-joint-ordz`.
Modules `RoadCrossRootLeaf{In,Out,Cls,Join,Rest}`. **CROSS-ROOT itself stays open.**

## 1. The answer [Lean]

`JointInput WideZ` is larger than `OrdZ`, and not only at ranks without a name: `joint_not_ordZ` gives a tape of it with
`Target P x` (rank below the height) outside `OrdZ`.

| clause | against `OrdZ` | theorem |
|---|---|---|
| `mixed` | inside | `mixed_tree`, `TreeIn.ordZ` |
| `pure` | inside | `pure_clear` |
| `block`, `Clear`, `TreeIn` | inside | by definition |
| `GenIn` | inside | `GenIn.tree` (old) |
| `MixIn` | inside, same rows and description | `MRow.tree`, `MixIn.tree` |
| `path` | **outside**: `selfT 0`, 15 rows | `path_outside` |
| `GapAssembly` | **outside**: `stem ++ redundant`, 13 rows | `gap_outside` |
| limit and `Covered13` | **outside**: `epsT`, `innT`, 18 rows each | `epsT_outside`, `innT_outside` |

Of the limit clauses, `SameG`, `WordG`, `EpsG`, `InnerG`, `FixG`, `AllW`, `InnerW` are inside, and so are the other closings when their base
is recognized or a source (`RowOn.gen`, `goodBase_split`). `covered_split`: what is left is a row over a chain base `gBase s m k` (`ChainIn`), the
closing at the own position (`SelfClosing`), or a closing over the reading segment (`ReadIn`). These two theorems do not use the
rank conditions of the clauses.

Reason for the tapes outside: a positive rank in `OrdZ` has a leading exponent below `powerLimit` or of the form `D.rank + n` (`OrdZ.lead`).
The rank `zr 1` of the first self-position base is an ε-number between the seed and every other expression value (`zr_lt_move`), so it is
the rank of no description.

## 2. One class for names, comparison and decision [Lean]

`OrdK P := JointInput (fun P => TreeIn P ∨ Clear P ∨ GapT P) P`, where `GapT` is a test for the assembled terms without a budget
(`gap_in : GapAssembly P → GapT P`). It contains `OrdZ` (`OrdZ.toK`), the chain cones, and `GapAssembly`.

- **`decOrdK : Valid P → Ranked P → Decidable (OrdK P)`.**
- **`cmpK_spec (p : OrdK P) (q : OrdK Q) : ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ (cmpK P Q p q).Compares x y`**, `nameOf_spec`: no
  hypothesis on ranks, since every tape of the class has a rank below the height (`OrdK.low`).
- `decCls`: for any test `lf`, the closure of its valid tapes is decidable on valid ranked tapes.

## 3. What is left of the old class [Lean]

`wideZ_split : WideZ P → WideK P ∨ RestK P` with `RestK P := case P = .limit ∧ Covered13 P ∧ (ChainIn P ∨ SelfClosing P ∨ ReadIn P)`.
`OrdR` is the closure with `RestK` added; `joint_split : JointInput WideZ P → OrdR P`.

- The comparison extends to it: `cmpR_spec`, for two tapes of `OrdR` with `Target` ranks.
- The decision is reduced: `decOrdR : DecidablePred RestK → Valid P → Ranked P → Decidable (OrdR P)`. **`RestK` is not decided.** What stops it:
  `ClosingG`, `ExprG`, `IndexG` ask for numbers `m k t` with conditions on other tapes (`CompositeInput` of `gBase`, `gSeq`, `gTwin`, and an
  inequality of ranks), and `IndexClosing`, `ExprClosing`, `TwiceClosing`, `ReaderClosing` for a twin that is a `CompositeInput`. No bound for
  these is proved.
- `RestK` is really needed: `innT` is in `RestK` and not in `OrdK` (`innT_rest`, `innT_out`). `epsT` is in `OrdK`: a chain reaches it (`epsT_path`).

## 4. Not covered

- A decision of `RestK`, hence of `JointInput WideZ`, on ranked tapes. Whether `SelfClosing`, `ReadIn` and the inscribed steps over chain bases have
  members outside `OrdZ` or `OrdK` was not proved for each separately.
- Whether `GapT` is larger than `GapAssembly`. It is sound for ranks and names, which is what is used.
- Tapes without a rank; a computed bound for the search depth; a useful running time (`leafK` on `epsT` was not finished in 100 s when tried as
  part of one file of runs [computation]).
- [computation] The endpoint search at its sufficient budget says no for the closings over `gBase seed 0 0` with two ε-steps (20 rows), two
  inscribed steps (48 rows) and the own position (23 rows), and yes for one inscribed step (32 rows) and the reading segment (28 rows).

## 5. Checks

Lake build of `RoadCrossRootLeafRest` (all five modules): exit 0, 6271 jobs. Axiom audit of 162 theorems and definitions: 146 use only `propext`,
`Classical.choice`, `Quot.sound`, 16 use none.
