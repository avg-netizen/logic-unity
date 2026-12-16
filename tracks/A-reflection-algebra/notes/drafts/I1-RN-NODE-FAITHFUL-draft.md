# I-1 component 5: a normalized node encoder that keeps the covering WQO and is rank-faithful on serial ∪ A_n ∪ shared (draft)

2026-12-15 · Claude subagent (lane: node faithfulness, part 2; continues A-R1061 and A-R1084). Uncommitted.

Part (1), the `wrap 1 pEp` test, was settled by Gemini before this lane began (A-R1084):

- wrappers do not raise `nodeValue`;
- `nodeValue pEp = B(1)`;
- `nodeCode` is not rank-faithful, because `lay (unit i l)` puts the init and the limit forest symmetrically under the unit source.

Nothing here repeats that. One result does overlap with it: `E_wrap_pEp_value` gives the value of the *normalized* encoder on `wrap m pEp`, which is ε₀·(ω+1), not `B(1)`.

## Lean

There are three new files in `lean/LogicUnity/CrossRepo/`:

| file | lines | sha256 (prefix) |
|---|---|---|
| `RnNodeFaithful.lean` | 164 | `84827efea17f` |
| `RnNodeFaithfulFragment.lean` | 328 | `94b13cf08775` |
| `RnNodeFaithfulOrder.lean` | 268 | `81d1660c9e02` |

How they were checked:

- `lake env lean` under `timeout`, then `lake build` of the three modules (3680 jobs, no warnings in these files).
- No `sorry`, no `native_decide`, no `decide`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`. `N_not_embL_functorial` needs only `propext`.

Gemini's `RnNodeEncoderFaithfulness.lean` is not imported.

## The encoder (`RnNodeFaithful.lean`)

`E x := nodeCode (N x)`. The normalization `N` is mutually recursive with `strip`, which acts on kids forests. It makes two changes to the term.

1. **ε-wrappers are stripped** (`strip`, `epsB`).
   - An ε-forest is a chain of unary roots over a unit with a nonempty limit forest.
   - A unary root `child nil c` whose kids `c` form an ε-forest is removed.
   - This is rank-preserving. PROVED: `opow_t_of_epsB` gives ω^(t c) = t c, through `J_opow_fixed` (J β a is an ε-number for β ≥ 1, by A-R1047's closed form). `opow_t_strip` is the same fact at the node level.
2. **The pair target carries the first limit leaf** (`dropFirst`).
   - A unit's limit forest is laid out without its first item when that item is a leaf.
   - The init and the rest of the limit forest stay under `s`.
   - This is the asymmetry A-R1084 asked for. A unit with one limit leaf becomes a bare pair, as in the old serial, A_n and shared codes. It is an encoding convention, not rank-preserving.

PROVED: `E_pattern` (E x is valid for x ≠ nil).

PROVED, **`E_wqo`**: every sequence `x : ℕ → U` has some m < n with all three of:
- `EmbL (N x_m) (N x_n)`;
- `CodeCovers (E x_m) (E x_n)`;
- `U.t x_m ≤ U.t x_n`.

This is the analogue of A-R1061's `nodeCode_wqo`, with the rank of the *original* terms. The proof takes a rank-monotone subsequence (ordinals are a WQO) and applies `embL_wqo` to its normal forms.

## Normal forms of the three families (`RnNodeFaithfulFragment.lean`, PROVED)

Each normal form lays out to the old original code point by point: rows 1 and 2 agree, and `value_eq_of_rel` turns that into a mutual identity covering.

| source | normal form | layout = old code | value |
|---|---|---|---|
| `source ms n` | `rep n (blocks k) nil` | `serialCode k n` | `E_source_value`: V(k,n) |
| `aSource n` (new: a root over `unit nil leaf` and n leaves) | `child nil (rep n (unit nil nil) nil)` | `anCode n` | `E_aSource_value`: A(n) |
| `rootedSource ms n`, k ≥ 2 | `rep n (child nil (blocks k)) nil` | `sharedCode k n` | `E_rooted_value`: W(k,n) |

The rank of `aSource n` is ε₀·ωⁿ (`t_aSource`).

PROVED, `N_wrap_pEp`: N (wrap m pEp) = N pEp. Wrapper invariance holds syntactically.

## Faithfulness (`RnNodeFaithfulOrder.lean`, PROVED)

`Frag` is the union of three source families:

| family | condition | rank |
|---|---|---|
| serial | ms ≠ [] | ε₀·k+n |
| `aSource` | n ≥ 1 | ε₀·ωⁿ |
| shared | \|ms\| ≥ 2 | ε₀^k+n |

**`faithful`**: for x, y ∈ Frag, U.t x < U.t y ↔ value(E x) < value(E y). The same holds with ≤ (`faithful_le`) and = (`faithful_eq`).

The proof first lifts everything to finite keys (`key_faithful`):

- **Within a family**, both orders are lexicographic in the keys:
  - serial: `keyValue_lt_iff` and `value_lt_iff`;
  - A: `val_strictMono`, and ε₀·ωⁿ is strictly monotone in n;
  - shared: `rootedKeyValue_lt_iff` and the shared `value_lt_iff`.
- **Across families**, both orders rise with the family:
  - ranks: ε₀·k+n < ε₀·ω ≤ ε₀·ω^m < ε₀² ≤ ε₀^k;
  - values: A-R1045's `serial_lt_val_one`, `val_lt_sup` and `sup_lt_shared`.

On this fragment the normalized node encoder is covering-functorial (through `E_wqo`) and order-faithful. A-R1061's `nodeCode` is neither: it sends pEp (rank ε₀) to B(1) > ε_ω. `E_wrap_pEp_value` gives value(E (wrap m pEp)) = ε₀·(ω+1) = T₁ for every m.

## Where it stops: the exact obstructions (PROVED)

**1. Finite inits** (`E_not_faithful_outside`).

- Let `initLeafUnit = unit leaf leaf`. Its rank is J 1 1 = ε₀ = rank pEp (`J_one_one`).
- But value(E initLeafUnit) > ε₀·(ω+1) = value(E pEp) (`E_initLeafUnit_gt`).
- Reason: its code is a pair whose source also reaches a later point. Every proper row-two target is at least the first target ε₀·(ω+1) (`firstTarget_le`, `firstPair_eq_of_presents`), so the last point lies strictly above it.
- The rank collapse J(1, α) = J(1, 0) for α < ε₀ hides an init below ε₀. A layout functorial for the `unit` rule (i ↪ j blockwise) keeps the init's points. So no extension of `E` that lays out inits can be rank-faithful on `NoEmptyUnit` terms with finite inits.
- A faithful encoder must also collapse inits of rank below the next ε-number. This is the init-side counterpart of A-R1084's symmetric-flattening obstruction.

**2. `diveLimit`** (`N_not_embL_functorial`).

- EmbL leaf (unit nil leaf) holds, but ¬ EmbL (N leaf) (N (unit nil leaf)).
- So `E`'s WQO is the *pullback* of `EmbL` along `N`, not `EmbL` itself. The codes in this example still cover: one point covers into anything.

Not settled (CONJECTURE): `EmbL x y → CodeCovers (E x) (E y)` on all of U. The intended map sends the first limit leaf to the pair target `t`. This needs a covering that is not kind-preserving, so A-R1061's `LCov` does not apply.

## Next blocking lemma

Extend `Frag` to include the B(j) keys (`repeated 0 j`, rank ε_j). Under `N`, `repeated 0 j` lays out as the outer wrapper (stripped), then the last pair, then its retained init.

- Is value(E(repeated 0 j)) = B(j)?
- And does faithfulness persist, with ranks ε_j against values B(j) above every W(k,n)?

This would test whether the init collapse (obstruction 1) is exactly the gap between ranks below and above the ε-steps.
