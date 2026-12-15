# Draft: the LowKey half is the whole same-cap block

2026-12-15 · Claude subagent (Lean), Component 4 / Candidate A, follow-up to A-R1070.
Lean: `lean/LogicUnity/CrossRepo/AppMovingLowKey.lean` and `AppMovingLowKeyResidue.lean`.
I ran `lake build` on these two modules only (3,678 and 3,679 jobs). Every printed declaration
uses only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no `decide` and no
`native_decide`. No existing file was edited.

## Outcome in one paragraph

The lane asked whether `NumLess` is well-founded on `LowKey`, the keys whose depth is odd or
twice odd (cap word critical at κ₀ or κ₁). The question cannot be settled separately from the
rest. **The LowKey half is equivalent to `SameCapBlock`, and so is its odd part alone**
(PROVED). Hence `ValBlock ⟺ SameCapBlock ⟺ LowKey half ⟺ odd half`, and the LowKey half implies
the HighKey half. This answers A-R1070's open question: `ValBlock` is **not** strictly weaker
than `SameCapBlock`. The hoped-for outcome "ValBlock ⟺ HighKey half alone" is the wrong way
round. The split in `valBlock_iff_split` does not divide the difficulty: the low half carries
all of it. The exact blocking statement is therefore `SameCapBlock` itself, in the equivalent
form "NumLess is well-founded on odd valuation keys, per rail". More generally, **no
bounded-modulus residue filter weakens `SameCapBlock`** (PROVED). A filter can only be weaker
if its modulus is unbounded along the stages (HighKey: `2^pivot`) or if it uses realization data
(RealKey).

## 1. Window lemma and the equivalences  [PROVED, `AppMovingLowKey.lean`]

* `OddKey H r x := ValKey H r x ∧ d odd`; `oddKey_lowKey : OddKey ⊆ LowKey`. This needs only
  `2 ∣ 2^(κ₁+1)`, not the value of κ₁.
* `numLess_gap`: if x <ₙ y <ₙ z (admissible), then for some e, `d_x + 1 < depthIter z e` at the
  stage and top of x. Two strict steps leave a gap of two.
* `numLess_of_le`: replacing the upper key by a key with the same stage and top and a depth at
  least as large preserves `NumLess`.
* `descent_pivot_lt`: every key of an admissible descent has pivot < top. This goes through
  `ofKey` states and `chain_outside_fixed`.
* **`odd_window`**: for an admissible descent w and each i, there is an odd valuation key u at
  the stage and top of w(i+2) with `d(w(i+2)) ≤ d_u ≤ d(w(i+2)) + 1` and `u <ₙ w i`.
* **`sameCapBlock_of_oddBlock`**: the subsequence u(0), u(2), u(4), … descends. Hence the odd
  block gives `SameCapBlock`.
* Corollaries: `sameCapBlock_of_lowBlock`, **`valBlock_iff_sameCapBlock`**,
  **`valBlock_iff_lowBlock`**, `sameCapBlock_iff_oddBlock`, `highBlock_of_lowBlock`, and
  `general_rank_of_F_and_oddBlock`: total Laver F + odd block ⇒ ∀ P, Valid P → Ranked P.

The proof uses no Laver-table arithmetic beyond strict monotonicity of transport. That is why
it is robust, and also why a LowKey-specific measure cannot exist unless it already solves
`SameCapBlock`.

## 2. Residues and windows  [PROVED, `AppMovingLowKeyResidue.lean`]

* **`depthMap_mod`**: `depthMap H n k d ≡ d (mod 2^pivot n)` for `pivot n ≤ k`, `0 < d < 2^k`.
  The translating row is divisible by `2^pivot` and projects to the top row of `A_pivot`,
  which acts as the identity (`dyadic_projection`). This is a general law, a mod-`2^pivot`
  refinement of `depthMap_fix`. Arithmetic core: `sub_mod_of_residue`.
* `lowKey_parity_step`: `depthMap ≡ d (mod 4)` once pivot ≥ 2. So the low family is
  transport-invariant. A-R1070 stated this by hand.
* `depthIter_add_le` (transport spreads gaps: D(d)+j ≤ D(d+j)) and `chain_gap`: a descent of
  j+1 admissible keys leaves j consecutive depths below the transported first key.
* **`sameCapBlock_iff_residueBlock`**: for every `M ≥ 1` and `c < M`, `SameCapBlock` ⟺ NumLess
  is well-founded on admissible keys with `d % M = c` (`ResKey`, `residue_window`).

## 3. Hand / executed observations (not in Lean)

* EXECUTED (Python, literal tables A_n, n ≤ 12, all rows a with 4 ∣ a and period 2^k, k > ν₂(a);
  scratch only): the depth map is contiguous, D(d) = D(d−1)+1, except at isolated jumps.
  Across d-blocks, low-valuation depths are not fixed (thousands of cases).
* PAPER: an exact jump law. D(d) = D(d−1)+1 ⟺ the row of `2^k − d` in `A_k` has period
  ≤ 2^pivot. Gaps (new elements of the direct limit) open exactly at big-period rows. The ⟸
  direction with `<` is the existing `observer_adjacent_of_small_period`. The converse uses
  `row_block_mul` and the valuation of `a⋆z`. It is not formalized.
* PAPER: the guess "low-valuation rows above 2^pivot have small period" is false in general.
  In A_12 there are odd x ≥ 2^4 whose row period is 128. So no contiguity law makes the low
  family rigid, consistent with §1.

## What this does not do

It does not prove `SameCapBlock` or give a descending sequence. The open statement is now
sharper: **NumLess is well-founded on odd valuation keys, per rail, at `leveled_of_F h`**. This is
equivalent to `SameCapBlock`, `ValBlock`, the low half, and (A-R1072) an ordinal depth
realization. The only formally weaker targets left in this family are:

* the HighKey half alone, a consequence of the above, whose sufficiency is open;
* `RealizedBlock`, which depends on realization data. The window argument does not reach it,
  because the odd key it builds need not be realized.
