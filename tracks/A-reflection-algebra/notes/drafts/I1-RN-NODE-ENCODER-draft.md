# I-1 component 5: a node-level encoder of unit forests, coverings on all of U, and a WQO (draft)

2026-12-15 · Claude subagent (continues A-R1058, steering lane 5). Uncommitted.
Lean, three new files in `lean/LogicUnity/CrossRepo/`:

| file | lines | sha256 |
|---|---|---|
| `RnNodeEncoder.lean` | 528 | `7b1694fd…2bc` |
| `RnNodeEncoderCompare.lean` | 445 | `e400308d…e49` |
| `RnNodeEncoderWQO.lean` | 353 | `e39b239c…5d7` |

Checked with `lake env lean` (under `timeout`) and `lake build` of the three modules (3676 jobs,
success). No `sorry`, no `native_decide` (one plain `decide` on a closed 7-entry list inequality).
Axioms: `propext`, `Classical.choice`, `Quot.sound` throughout (some use fewer).

## Question

A-R1058 proved `Emb x y → CodeCovers c d` only on the serial and shared-root encoder images
(indexed by (k, n)). It named the blocking lemma: a node-level encoder under which the embedding
rules act as point maps, with the `unit` rule (B(j) retained-forest blocks) as the hard case.

**Answer (PROVED): such an encoder exists on all of `UnitForest.U`.** The unit rule is not hard
once the unit is coded as a binder *before* its init. Two findings came with it:

- A-R1058's `Emb` is **not** a WQO on U (PROVED antichain).
- With one added rule it is, and then Carlson coverings of node codes form a WQO (PROVED).

## The encoder (`RnNodeEncoder.lean`)

`lay : U → List (ℕ × K)` gives each point a row-one span and a kind (`node`, `src`, `tgt`).

- `child i c` ↦ `lay i ++ [p] ++ lay c`, and `p` reaches all of `lay c` in row one.
- `unit i l` ↦ `[s, t] ++ lay i ++ lay l`, with `s <₂ t`.
  - `s` reaches in row one `t`, the whole init `i` and the whole limit forest `l`.
  - `t` reaches nothing.

So row one is `i ≤ j ≤ i + span i`, with laminar spans. The only proper row-two edges are the pairs
`s → s+1`. Unit items are row-two pairs and children are row-one edges, as in the existing encoders.
Wrappers and leaves are kept, not normalised away.

The node map is `node_map_count` (PROVED): `|lay x| = #child nodes + 2·#units`. Each child node is one
point, and each unit is the pair (s, t).

`nodeCode x := layCode (lay x)` is the original bit-matrix code (`encodeMatrix 2`).

## Main results (all PROVED)

**Validity and coverings.**
- `nodeCode_pattern`: `x ≠ nil → pattern 2 (nodeCode x)`. The proof goes through `WF`: laminar
  spans, and each `src` is followed by a `tgt` of span 0.
- `emb_lcov`: every `Emb` derivation induces a point map `g : lay x → lay y` (`LCov`). The map is
  strictly increasing and carries row one forward. It preserves the kind of every point, and it
  sends every unit pair to a unit pair (`g(s+1) = g(s)+1`). Each rule acts as a combinator:
  - `child` is `append ∘ node`;
  - `unit` is `pair ∘ append`;
  - `dive` and `skipUnit` are shifts and inclusions;
  - `split` is `append`.
- `emb_nodeCovers`: `Emb x y → CodeCovers (nodeCode x) (nodeCode y)`, on all of U.
- `emb_nodeValue_le`: in every pure-R₂ presentation, `canonicalValue 2 (nodeCode x) ≤
  canonicalValue 2 (nodeCode y)`.

**The split restriction.** `lay_app_unit_not_append`: with a top-level unit, `lay (app x y) ≠
lay x ++ lay y`, because the unit's source precedes `x`. A-R1058's side condition on `split`
(`TopChild`) is therefore exactly the condition for the layout to concatenate. It is the code-level
form of `split_unrestricted_not_monotone`.

**Why the unit rule works.** `unit i l ↦ unit j m`, with `i ↦ j` and `l ↦ m`, sends `s ↦ s'` and
`t ↦ t'`. The init and limit blocks go blockwise into the init and limit blocks of the target, and
`s'` reaches both. The retained forest of B(j) is now a nest of pairs, each source reaching the units
it retains. Nothing has to be normalised, so no node is merged.

## The old encoders sit inside the node codes (`RnNodeEncoderCompare.lean`, PROVED)

These are the bonus comparison results.

**Coverings into the node code.**
- `serial_covers_node`: `serialCode |ms| n` covers into `nodeCode (source ms n)`, for every wrapper
  list. Each block (a, s, t) goes to (outer wrapper, unit pair).
- `shared_covers_node`: the same for `sharedCode` and `rootedSource`.
- `sibling_covers_node`: `siblingCode j` (B(j), rank ε_j) covers into `nodeCode (repeated 0 j)`.
  - Points 0, 1, 2 go to the outer wrapper and the last unit's pair (s, t).
  - The j extra source-attached leaves go to the j points right after t. Those points lie inside the
    retained init, under s.
- `key_covers_node`: so every V/W/B key code covers into the node code of its source.

**Values.**
- `key_value_le_node`: `RnSharedRootBoundary.value p ≤ canonicalValue 2 (nodeCode (source p))`
  for all keys.
- `encoder_le_node_serial`: on the serial keys the A-R1053 encoder value is at most the node-code
  value. This uses A-R1055's `encoder_extends_serial` and the concrete presentation
  `RnWilken313.presents_rows`.

So the old codes are normalised sub-patterns of the node codes: they cover in, but they are not
equal.

## WQO (`RnNodeEncoderWQO.lean`, PROVED)

**`Emb` is not a WQO.**
- `emb_V_antichain`: the limit towers `V 0 = leaf`, `V (n+1) = unit nil (V n)` are pairwise
  incomparable under A-R1058's `Emb`.
- Why: `Emb` has no rule that descends into a unit's limit forest (`emb_unit_inv`), and `nu_mono`
  blocks the other direction.

**The repaired relation.**
- `EmbL` is `Emb` plus one rule, `diveLimit` (x below the target unit's limit forest).
- `EmbL.of_emb`: `EmbL` extends `Emb`.
- `embL_t_mono`: `EmbL` is rank-monotone, because `l ≤ J l a` (`le_J_left`).
- `embL_nodeCovers`: `EmbL` induces node coverings.
- `embL_V`: in `EmbL` the towers form a chain.

**Higman's embedding.**
- `H` is Higman's homeomorphic embedding of terms over `{nil, child/2, unit/2}`.
- `H.toEmbL`: `H ⊆ EmbL`; `H.trans`: `H` is transitive.
- **`H_pwo`**: `H` is a WQO on U. The proof is the Nash-Williams minimal bad sequence, through
  Mathlib's `iff_not_exists_isMinBadSeq`.

**Consequences.**
- `embL_wqo`: `EmbL` is a WQO on U.
- **`nodeCode_wqo`**: every sequence `x : ℕ → U` has some `m < n` with
  `CodeCovers (nodeCode (x m)) (nodeCode (x n))` and `U.t (x m) ≤ U.t (x n)`.

This is the first WQO of Carlson coverings on a non-trivially indexed image in this repo. A-R993 and
A-R999 showed that coverings read on literal patterns are not WQO. Here the images of all of U are,
under the node encoder.

## What this does not give

- **Rank faithfulness is open.** `nodeCode` is functorial for `Emb`/`EmbL`, but its value is not shown
  to depend on rank alone. For example, `wrap m pEp` has rank ε₀ for every m, while its node code gains
  one row-one root per wrapper.
  - CONJECTURE: `canonicalValue 2 ∘ nodeCode` is not a function of `U.t`. If so, it is not the
    A-R1053 encoder, which is unique among order-type-continuous ones.
  - Proved: on the V/W/B keys, the node value is at least the old value.
- **No independence statement.** `H_pwo` is Higman's theorem for a finite signature, proved in Lean by
  the classical argument. Its proof-theoretic strength and maximal order type were not computed, and
  no Kruskal-strength or Friedman-style statement is claimed.
- **Coverings do not give embeddings back** (cf. A-R1058's `covers_not_emb`). The towers `V n` have
  node codes that cover in a chain, but they are an `Emb`-antichain. This was observed, not stated in
  Lean.

## Next blocking lemma

Is `canonicalValue 2 ∘ nodeCode` strictly monotone in rank on a wrapper-free (normal-form) fragment
such as A-R1047's `UnitForestNF`? If it is, then node coding plus normal form would give a
covering-functorial encoder that is also rank-faithful. The cheapest decisive test is a strict
inequality `value(nodeCode(wrap 1 pEp)) > value(nodeCode pEp)` (equal ranks). Proving or refuting it
needs a lower bound on the least cover of a row-one root over a pair.
