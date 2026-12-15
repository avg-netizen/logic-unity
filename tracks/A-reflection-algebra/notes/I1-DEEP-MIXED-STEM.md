# I‑1: mixed successor/limit stems in the actual DeepItems reader

Date: 2026-12-14.

Status: **completed Lean continuation of the L(1) source reader**. Six new modules compile with pinned Lean 4.32.0-rc1. The enforced acceptance gate passes. The prior published successor-stem modules are unchanged.

## Completed result

The new fragment `InM` strictly extends `InS` on a concrete outgoing call of the published witness `u₁`. Its parser retains `Base` information through any accepted nonincreasing sequence of positive successor and limit stems. Every accepted mixed forest can be read at every coded owner. Every successful normal form is a good transfinite Veblen code for the actual source value, and every accepted root has its literal Candidate A rank below `longMinimum 1`.

Two constructor families have general closure proofs: all final `markLeaf` calls over arbitrary accepted mixed prefixes, and the final bare-copy move when the captured owner has an `InV` value certificate and the inner stem stays positive. These are universal theorems, with no finite search bound.

The new concrete copy move preserves rank. Strict growth refers to the recognized source domain. The executable comparator proves equality across that move.

## Files and interfaces

| New module | Main interfaces |
|---|---|
| [DeepTermMixedStem](../../../lean/LogicUnity/CrossRepo/DeepTermMixedStem.lean) | `MInv`, `mst`, `mst_spec`, `MInv.base`, `forestPrefix`, `prefix_spec` |
| [DeepTermMixedStemRead](../../../lean/LogicUnity/CrossRepo/DeepTermMixedStemRead.lean) | `readMixed`, `readMixed_spec`, `readMixed_complete`, `mixed_value_coded` |
| [DeepTermMixedStemCompare](../../../lean/LogicUnity/CrossRepo/DeepTermMixedStemCompare.lean) | `nfM`, `InM`, `cmpM`, exact preservation, value/rank soundness, L(1) bound |
| [DeepTermMixedStemClosure](../../../lean/LogicUnity/CrossRepo/DeepTermMixedStemClosure.lean) | count change, stem lowering, all positive repetitions, `markLeaf_call_inM`, `copy_move_inM` |
| [DeepTermMixedStemWitness](../../../lean/LogicUnity/CrossRepo/DeepTermMixedStemWitness.lean) | `mixed_inM`, `mixed_not_inS`, `mixed_strict_extension`, `mixed_val_eq`, `mixed_cmp_eq` |
| [DeepTermMixedStemAudit](../../../lean/LogicUnity/CrossRepo/DeepTermMixedStemAudit.lean) | typed contracts, guarded executable tests, exhaustive transitive axiom gate |

Mathematical namespaces are `LogicUnity.CrossRepo.DeepTermMixedStem` and `LogicUnity.CrossRepo.DeepTermMixedStemCompare`. The acceptance contracts and executable samples use `LogicUnity.CrossRepo.DeepTermMixedStemAudit`.

## Retained calibrated bases

An `nfV` chain certificate `(g₀,n,v)` gives a body with literal stem

\[
\gamma=\operatorname{eval}(g_0)+n
\]

and ordinal count value `eval v`. One marker iterates that stem `ω^(eval v)` times. The executable full-stem code is `stemC g₀ n = plus g₀ (natC n)`.

For the final block, the new invariant retains

\[
\mathrm{op}=\operatorname{it}(\operatorname{lit}\gamma,\alpha,\mathrm{op}_0),
\qquad
\operatorname{Base}(AK(K_0),\mathrm{op}_0).
\]

It also records good nonzero stem and coefficient codes and `KOK (K₀ ++ [(γ,α)])`. The existing meaning of `Base Φ g` allows a calibrated operator whose base is Φ, a calibrated operator whose base derivative is Φ, or a next-range operator for Φ. This is the information needed after successor blocks.

`MInv.base` produces `Base (AK (K₀ ++ [(γ,α)])) op`. A limit stem or a limit accumulated count upgrades this to `NextRange`. The parser therefore preserves calibrated bases while building the forest, and uses a next-range statement only when its hypotheses hold.

`mst` merges equal neighboring stems by adding their counts. A strictly smaller positive stem appends a new section entry. Zero stems, increasing stems, missing chain certificates, and non-marker prefixes are rejected. `mst_mark_of_le` and `mst_mark_of_prefix` prove the corresponding positive append laws.

## Complete readout of every accepted mixed forest

The final body determines which sound readout applies.

| Final body certificate | Readout | Proof reason |
|---|---|---|
| `v ≠ zero` | `nextK` on the full state | The accumulated final count ends in `ω^(eval v)` and is a limit. |
| `v = zero` and `n = 0` | `nextK` on the full state | Positivity and the chain certificate force the final stem to be a limit. |
| `v = zero` and `n = m+1` | `nextK` on the retained prefix with entry `(stemC g₀ m, power (power x))` appended | The general successor-unit law reads the prefix's `Base` at owner `eval x`. |

In the third case, every retained prefix position is at least the original successor stem `q+1`. The new position `q` is strictly below every retained position, so appending it preserves `KOK`. This discharges the executable `below` guard for every accepted mixed forest.

The exact completeness statement is:

```lean
mst l = some (K₀, γ, α) →
  ∀ x, ∃ c, readMixed l x = some c
```

The owner code need not be good for this admission statement. With a good owner code, `readMixed_spec` additionally proves that the returned code is good and its evaluation equals `l.eval.op (eval x)`. This distinction keeps parsing completeness separate from semantic well-formedness.

## Executable comparison of original terms

`nfM` retains every `nfS` normal form exactly. In addition, it recursively admits nodes, units over accepted mixed forests, and `om` over admitted owners. The principal contracts are:

- `nfM_of_nfS`: an old returned code is the identical new returned code.
- `nfM_spec`: every successful new code is good and equals the actual `DeepItems.Term.eval.val`.
- `cmpM_spec`: comparison equals ordinal comparison of actual source values.
- `cmpM_rank`: for literal roots with `HasRankRaw` certificates, comparison equals comparison of their ranks.
- `rank_lt_L1`: every admitted literal root has rank below `longMinimum 1`.
- `mixed_unit_inM`: every accepted mixed forest is readable over every `InM` owner.

The rank bound is a consequence of the proved code semantics and the existing transfinite Veblen code bridge. It is not an assumption on the source.

## General constructor and call laws

`mst_change_count` changes the final count certificate without changing admission. `mst_lower_body` also permits lowering the final positive stem. These laws use the retained prefix and its position bounds.

`mst_repeat` proves that every positive finite repetition of the final admitted chain body is accepted, with the same final stem. The exponent is an arbitrary natural number; the proof is by induction.

From this, `markLeaf_call_inM` proves both the actual literal-pattern call and target admission for every index m:

\[
\operatorname{root}(\operatorname{unit}(i,\operatorname{mark}(l,\operatorname{node}(b,\mathrm{nil}))))
\;\longrightarrow\;
\operatorname{root}(\operatorname{unit}(i,\operatorname{rep}(\operatorname{mark}(-,b),2^{m+1},l))).
\]

The prefix l is any accepted mixed prefix compatible with the source marker. The owner i is any `InM` owner. The body b must have the stated `nfV` chain certificate.

`copy_move_inM` covers the actual bare-copy constructor change

\[
\operatorname{unit}(i,\operatorname{mark}(l,\operatorname{copy}(b,\mathrm{nil})))
\;\longrightarrow\;
\operatorname{unit}(i,\operatorname{mark}(l,\operatorname{node}(b,i))).
\]

Here the inner body has count zero, its stem remains positive, and i is in `InV`. The stronger owner condition is explicit: the owner is inserted into the body count, and that chain certificate is still produced by `nfV`. The theorem does not replace that condition by `InM`.

## Concrete newly admitted call

Let

\[
B=\operatorname{copy}(\mathrm{nil},k_1),\qquad
C_1=\operatorname{copy}(B,\mathrm{nil}).
\]

Their literal stems are ω and ω+1. The published successor-tail witness is

\[
u_1=\operatorname{unit}(\mathrm{nil},
       \operatorname{mark}(\operatorname{mark}(\mathrm{nil},C_1),C_1)).
\]

Its next copy move gives

\[
\mathrm{mixedCall}=
\operatorname{unit}(\mathrm{nil},
       \operatorname{mark}(\operatorname{mark}(\mathrm{nil},C_1),
                          \operatorname{node}(B,\mathrm{nil}))).
\]

The forest now has an ω+1 block followed by an ω block. `mixed_is_call` is proved with the actual `Term.Move.copy` constructor. `mixed_inM` follows from the universal copy closure law. `mixed_not_inS` proves failure of both the old same-stem reader and the special successor-tail fallback.

Thus `mixed_strict_extension` proves:

```lean
∃ t u : Roots,
  InS t = true ∧ TermCall t u ∧ InM u = true ∧ InS u = false
```

`mixed_val_eq` uses `Term.Move.agree` to prove equality of the two root values. `mixed_cmp_eq` then proves

```lean
cmpM (root mixedCall) (root u₁) = Ordering.eq
```

The next limit-leaf samples have smaller values than `mixedCall`. The gate checks this separately, using the sound executable comparison.

## Acceptance and axiom gate

All six new modules compile with exit code 0. The five mathematical modules have empty compiler logs. The audit module has only its four successful audit messages.

The audit normalizes every constant name with `privateToUserName` before namespace selection. It checks **all matching constants**, including private and compiler-generated constants, rather than filtering to only public names or selected theorem declarations. It rejects any new axiom declaration and rejects every transitive axiom outside:

- `propext`;
- `Classical.choice`;
- `Quot.sound`.

The completed audit reports:

| Scope | Constants |
|---|---:|
| `DeepTermMixedStem` | 95 |
| `DeepTermMixedStemCompare` | 78 |
| `DeepTermMixedStemAudit` | 8 |
| **Total** | **181** |

The total contains **113 theorem constants**, **54 private constants**, and **28 required theorem interfaces**. Seven explicitly typed contracts pin the intended generality. Eleven `#guard_msgs` groups check concrete acceptance, old-reader rejection, equal-rank comparison, strict comparison with the previous limit source, zero-stem rejection, increasing-stem rejection, the mixed forest, four positive leaf repetitions and their comparisons, an enclosing unit with the new owner, and an enclosing `om`.

[I1-DEEP-MIXED-STEM-RECEIPT.json](I1-DEEP-MIXED-STEM-RECEIPT.json) records the source hashes, compiler commands, individual successful exits, and gate output. The per-module raw logs and helper receipts are under `/tmp/logic-unity-rn-boundary-build-20261214/`.

## Remaining boundary

General `TermCall` closure of `InM` remains unproved. In particular, the present body certificates still come from `nfV`, and the positive-stem invariant excludes the case where a bare-copy move lowers the inner stem to zero. Arbitrary stem increases and arbitrary non-chain bodies need additional semantics or normalization laws. The negative executable tests deliberately preserve those restrictions.

The readout completeness theorem quantifies over forests accepted by `mst`. It does not claim that every literal term below L(1) is accepted, nor that every possible literal term has a code. The completed result is a strict executable source extension, a complete readout for its mixed forest states, and two specified general constructor/call families.

No new claim about general gain-2 N or all arbitrary interacting literal units follows from this continuation.
