# additive-lean: plan (25 December 2026; lanes B and F)

Targets, in this order:

1. `Ordinal.type (PatMat.StdLt 2) ≤ canonicalCoreType 1 true`
2. `Ordinal.type (PatMat.StdLt 3) ≤ canonicalCoreType 2 true`
3. Both as cases of `type_std_le_core`: for n ≥ 1, `Ordinal.type (PatMat.StdLt (n+1)) ≤ canonicalCoreType n true` (hand proof for all n: lane D, `additive-general/NOTE.md`).

Hand proof: `additive-rows/NOTE.md`. Namespace `LogicUnity.CrossRepo.PatMat.Add`, modules `RoadPatMatAdd*`.

## Definitions

- `last y`: the least nonzero `s` with `d + s = y` for some `d`. It is the last term of the normal form.
- `T R k x y`, the relation of row k: `x < y` for k = 0; `x < y` and `R 1 (last x) (last x + (y - x))` for k = 1; also `last x < last y` for k = 2; also `R (k-1) (last x) (last y)` for k ≥ 3. (Lane F's form. It is the one of the note, since y = δ+s and y′ = δ+v give v = s + (y′−y); the shift lemma holds for every δ.)
- *Realization* `Rz R N a L f`: `f` is not 0 and strictly increasing on the columns below `L`, and `Anc a k i j` gives `T R k (f i) (f j)` for 1 ≤ k ≤ N.
- `val`: the least last value of a realization; 0 for the empty matrix.

## The soft spot: which relations, which core

- `presents (· ≤ n) true R` is the *elementary* definition: `R k a b` says that `a` and `b` agree on all formulas with at most k blocks, with the graph of + as an atom. Carlson's variant does not occur.
- (R1), (R2) are proved from this definition, as `copy_one` and `copy_top`, not assumed. "Closed" cannot be said without a further quantifier. Instead: the diagram contains the sums x + s = s, so the leading terms of the copied points are again strictly ordered; indecomposable points are replaced by these leading terms.
- `canonicalCoreType n true` is the order type of `sourceCore n true` of the canonical relations: the points of minimal signed realizations of finite diagrams that are closed under summands. **The definition fits.** Uniqueness of an isominimal copy is not needed: `signed_core_copy` (`LevelCore`) gives, for every finite set S, a copy inside the core that is pointwise ≤ S and keeps +, all rows ≤ n and indecomposability. So the least last value of a realization is in the core.

## Cut

| Module | Content | Lane |
|---|---|---|
| `RoadPatMatAddSum` | `last`, `T`, shift, interval | F |
| `RoadPatMatAddDiag`, `RoadPatMatAddRefl` | reflection of finite diagrams with +; `copy_one` | F |
| `RoadPatMatAddTop` | `copy_top`: copies below the last term of c, for a row k ≥ 2 | D |
| `RoadPatMatAddStep` | realizations, the step, for every row | B |
| `RoadPatMatAddCore` | existence, value, core, the two theorems | B |

## State: done (25 December 2026)

| Theorem (namespace `LogicUnity.CrossRepo.PatMat.Add`) | Module |
|---|---|
| `type_std_le_core`: for n ≥ 1, the standard matrices with n+1 rows have type ≤ `canonicalCoreType n true` | `RoadPatMatAddCore` |
| `type_two_rows`, `type_three_rows`: the cases n = 1, 2 | `RoadPatMatAddCore` |
| `add_step`, `rz_expand`: a realization passes to each expansion, below its last value | `RoadPatMatAddStep`, `RoadPatMatAddCore` |
| `core_rz`: each realization has one in the core, pointwise ≤ it | `RoadPatMatAddCore` |
| `copy_one`; `copy_top` | `RoadPatMatAddRefl` (F); `RoadPatMatAddTop` (D) |

Official build passed (`scratch/build.log`), axioms propext, Classical.choice, Quot.sound. No step of the hand proof failed. Differences from it: the shift lemma needs no condition on δ; closed sets are replaced by leading terms; the relations from r to later copies follow from the law for copies, so (F4) is not used in the step.

Not in Lean: that `canonicalCore 2 true` is the core that Carlson and Wilken mean [reading: elementary relations, graph of +, minimal realizations closed under summands], and all sizes of matrices in terms of theories.

`scratch/AddStub.lean`, `AddStep.lean`, `AddCore.lean`, `TopStub.lean` are the drafts against stubs; they are not used.
