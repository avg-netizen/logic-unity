# I1-RN-LOW-CHAINS — a verified supplier below ε₀

2026-12-14. Candidate A / Rₙ correspondence. Continues
[I1-RN-EXTENT-GAP.md](I1-RN-EXTENT-GAP.md) and the correspondence checkpoint.

**Completed result.** The semantic pure-R₁ relation has a strictly increasing
chain of every finite length below ε₀. This is now a Lean theorem, constructed
from the existing verified greedy forest realizations. No finite-pattern
realization claim or ordinal reach formula is assumed as a new supplier.

This module reduces the earlier `LowWithoutSecond rows ε₀` assumption to
one precise interface: pure-R₁ relations below ε₀ must transfer to the
ambient row 1. The subsequent completed [semantic-presentation](I1-RN-SEMANTIC-PRESENTATION.md)
and [initial-reduct](I1-RN-INITIAL-REDUCT.md) tasks discharge that interface.
The integrated [gap reduction](I1-RN-GAP-REDUCTION.md) now requires only the
first strict row-2 target bound. The transfer hypothesis remains explicit
in this reusable standalone module.

Source:
`lean/LogicUnity/CrossRepo/RnLowChains.lean`.

**Grade:** kernel-checked, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`), using the pinned
Lean 4.32.0-rc1 compiler. No `sorry` or `native_decide`.

## 1. The obligation that moved

The previous least-extent gap law separates two cases for a coverable
finite positive diagram:

- A proper row-2 edge forces its least maximum at or above the first possible
  row-2 target.
- With only diagonal row-2 constraints, a realization below ε₀ makes
  its least maximum below ε₀.

The second case formerly depended on `LowWithoutSecond rows ε₀`.
The sufficient condition `LowFirstChains rows ε₀` was already proved:
a full row-1 chain preserves every forward row-1 constraint, while
reflexivity preserves diagonal row-2 constraints.

The task here supplies those finite chains in the independently defined,
semantic relation `R1Calculator.PureR1.R1`. It also packages the transfer
to ambient rows and the resulting gap theorem, keeping the exact remaining
agreement statement visible.

## 2. Construction

Define an ordered forest `chainForest n` by

```text
chainForest 0       = nil
chainForest (n+1)   = cons (chainForest n) nil.
```

It consists of a single chain of exactly `n` vertices. The vertex count
is proved by structural induction.

The existing `Forest.label` function greedily realizes this forest above
the cut zero. Its strict increase is
`Forest.greedy_strictMono` in the upstream pure-R₁ calculator. Its
semantic realization is the established
`bridge_level1_semantic` in `TrackA/BridgeSemantic.lean`.

The new theorem `realizes_chainForest` extracts what this realization
means for a chain: whenever indices satisfy `i≤j`, their values satisfy

```text
PureR1.R1 (f i) (f j).
```

The proof splits into the first root and its descendants. A root is
row-1-related to every descendant by the definition of
`RealizesR1`; the induction hypothesis handles pairs of descendants.
The diagonal uses the independently proved reflexivity of semantic
pure R₁. No arithmetic candidate relation is substituted for the
semantic relation.

The exact `Fin n` indexing is obtained from the proved vertex count.
This gives the theorem

```text
pureR1_low_chains (n) :
  ∃ f : Fin n → Ord,
    StrictMono f ∧
    (∀ i, f i < ε₀) ∧
    (∀ i j, i ≤ j → PureR1.R1 (f i) (f j)).
```

It includes `n=0` and is proved uniformly for every natural number.
There is no enumeration or finite cutoff.

## 3. Why every label stays below ε₀

Greedy labels are finite `ONote` expressions. The new auxiliary theorem

```text
note_repr_lt_epsilon : ∀ a : ONote, a.repr < ε₀
```

holds even before requiring normal form.

Its structural proof uses closure below ε₀ under ω-exponentiation,
finite right multiplication, and addition. More explicitly, if the
exponent and tail of a notation lie below ε₀, its principal term does
too because `ω^ε₀=ε₀`. Finite right multiples are bounded by induction
on the coefficient, using additive principality of ε₀. Adding the
remaining tail again stays below ε₀.

Thus the semantic-chain construction obtains the strict ε₀ bound from
the actual finite notation labels. It does not use a paper assertion
about the core or assume that arbitrary ordinal realizations are small.

## 4. Exact transfer boundary

The weakest transfer used in the module is

```text
∀ a b, b < ε₀ → PureR1.R1 a b → rows 1 a b.
```

The smaller endpoint needs no separate bound: semantic pure R₁ already
implies `a≤b`. The backward implication is unnecessary for the
low-chain supplier.

From this hypothesis:

- `lowFirstChains_of_pureR1` supplies
  `LowFirstChains rows ε₀`.
- `lowWithoutSecond_of_pureR1` supplies
  `LowWithoutSecond rows ε₀` whenever `rows` presents a structure
  with relations 1 and 2 available. Order preservation and row-2
  reflexivity are derived from `presents`.
- `epsilon_gap_of_pureR1_transfer` specializes the least-extent gap
  with the new supplier.

A second convenience theorem, `lowFirstChains_of_agreement`, accepts
the stronger equivalence

```text
∀ a b, b < ε₀ → (rows 1 a b ↔ PureR1.R1 a b).
```

This identifies the exact interface for the concurrent initial-reduct
work. It avoids mixing two syntactic presentations of Σ₁-elementarity
merely because they are intended to describe the same relation.

## 5. Resulting calibration statement

For pure-R₂ rows, the public corollary now requires:

1. `presents (· ≤ 2) false rows`;
2. the first-pair target bound
   `PairTargetsAbove rows (ε₀·(ω+1))`;
3. the explicit pure-R₁ transfer below ε₀;
4. a coverable finite positive diagram and its greatest point.

It concludes

```text
least maximum < ε₀  or  ε₀·(ω+1) ≤ least maximum.
```

The arbitrary-diagram low-realization supplier is absent from this
corollary. Its proof has been replaced by a constructed family of
semantic chains and the general chain-to-covering theorem.

At completion of the chain task, the least-pair bound and initial-reduct
transfer were distinct obligations. The continuation now proves the latter
from the former in `RnGapReduction`; the numerical first-pair bound remains
explicit. The chain construction itself assumes neither literature claim.

The result strengthens the verification of the existing Candidate A
calibration obstruction. It does not alter A-R1006's surviving
order-only transformed calibration, nor infer a correspondence for
higher Rₙ.

## 6. Sources and verification boundary

The proof uses these existing checked interfaces:

- `R1Calculator.ForestCapacity`:
  `Forest.greedy_realizes`, `Forest.greedy_strictMono`.
- `R1Calculator.Correctness`:
  the semantic identification used by the established bridge.
- `LogicUnity.TrackA.BridgeSemantic`:
  `RealizesR1`, `bridge_level1_semantic`.
- `LogicUnity.CrossRepo.RnExtentGap`:
  `lowWithoutSecond_of_chains`, `epsilon_extent_gap`.

Only the new module and this memo are written for this task.
The nearby local `SigmaPlusDiagram`, `SigmaPlusDiagramInterp`,
`SigmaPlusDiagramLaws`, `SigmaPlusDiagramNest`, and
`SigmaPlusDiagramOverlap` files belong to existing work and were
left unchanged. No upstream pure-R₁ or logic-lineages files were edited.
