# I1-COMPARE-COPYFOREST (draft): fixed points of the depths, copy chains of transfinite depth, multi-entry Klammersymbol states

2026-12-14 · Claude subagent (Lean), Candidate A, component 6. Follows A-R1026
(`I1-COMPARE-L1-draft.md`). New files only:
`lean/LogicUnity/CrossRepo/DeepTermCompare7{Fix,Stem,Next,,Obstacle,NextK,Blocks}.lean`
(2,691 lines). Each checked with `lake env lean` and built as a module (`lake build`, 4,082
jobs). `#print axioms` on every reported theorem gives propext, Classical.choice, Quot.sound.
No `sorry`, no `native_decide`. Kernel `decide` is used only for the concrete facts
`InU t = false` on two closed terms. No computation was run; everything below is PROVED unless
marked otherwise.

## 1. The general law: fixed points of the depths (PROVED, `DeepTermCompare7Fix.lean`)

For every calibrated base `h` (`Calibrates h g`), including `h = ω^·`:

* `D_limit_eq_sec`: at a limit depth `l`, `D l h = Sec l h 1`. `Lv_D_limit`: at a limit depth,
  `Lv (D l) h j = Sec l h j` for every `j`.
* **`Lv_D_eq_sec`**: at every depth `β` and every limit `α`,
  `Lv (D β) h α = Sec (1+β) h α`. This is the transfinite form of `VeblenLink.Lv_limit_eq_Sec`.
* **`fix_D_iff`**: at a non-limit depth `β`, `D β h z = z ↔ FixAll (1+β) h z`.
* `fix_D_limit_iff`: at a limit depth `l`, `D l h z = z ↔ Sec l h 1 z = z`.
* `D_le_sec_one_add`: `D β h x ≤ Sec (1+β) h 1 x`. This sharpens `D_le_sec` (position `β+1`) at
  every infinite depth.

**A-R1026's conjecture** `Fix(D β (ω^·)) = FixAll(β+1)` **holds exactly at finite `β`**
(`fix_D_nat`). It **fails at every infinite `β`**:

* at an infinite non-limit `β`, the first point of `FixAll β` is fixed by `D β` and is not
  closed under `Diag β` (`conj_fails_succ`);
* at a limit `β`, the first fixed point of `Sec β h 1` is fixed by `D β` and is not in
  `FixAll(β+1)` (`conj_fails_limit`).

The `+1` is the offset of Schütte's coordinates. It vanishes from `ω` on: `1+β = β`.

**New ingredient: base change, `sec_deriv`.** At a positive position, a section with a
positive coefficient over `deriv h` equals the section over `h`. `fixAll_deriv` gives the same
for `FixAll`. This is the transfinite form of `VeblenLink.Sec_deriv`. It is proved by
induction on the position, from `veblenWith_rebase` at position 0.

**Proof shape.** One induction on `β`.

* Limit `β`: the depth is the first section, by `depths_iff_fixAll`, generalized here from
  `ω^·` to every calibrated base.
* Non-limit `β`: the fixed-point law gives `deriv (D β g) = Sec (1+β) g 1`. Base change then
  shows that `Lv (D β) h b` and `Sec (1+β) h b` have the same `FixAll (1+β)` at every stage.
  At limits the two functions are equal.

## 2. The marker value, corrected (PROVED, `DeepTermCompare7Stem.lean`)

The stem of a copy chain over the empty body is `lit γ`, where `γ` is the sum of the `ω^aᵢ`.
On calibrated `(h, g)`:

* `lit_limit_val`: at a limit `γ`, `lit γ g s` is the next point of `FixAll γ h` above `s`.
  So for limit `γ`, `P(γ) = γ`, as conjectured.
* **`lit_succ_val`**: `lit (q+1) g s` is the least value of `Sec q h (ω^ω^s)` above `s`.
  This is the transfinite form of `B_next_Sec`. It is **not** a `nextFix` value. The
  `nextFix`-shaped statement holds for the calibrated next fixed point: `Hier (lit γ g) 1`
  reads `FixAll γ` at every successor `γ = 1+β`, so the position is `γ`, not `γ+1`. This
  follows at once from `fix_D_iff`, `lit_E` and `Calibrates.nextFixed`, but is not stated as
  a separate theorem.
* **`it_lit_limit`**: for `γ ≥ 1` and a limit `α`, `it (lit γ) α g` steps in the range of
  `Sec γ h α`. This covers a marker with count `v ≠ 0`, at coefficient `ω^v`.
  `it_lit_lim_all`: at a limit `γ`, the same holds for every `α ≠ 0`.

## 3. The executable reading: items (i) and (ii) of the blocking lemma (PROVED)

* (i) `mk1` and **`nextPt P c y`** (`DeepTermCompare7Next.lean`): the least value of
  `Sec P F c` above `y`, for every code `c ≠ 0` (`nextPt_spec`). This generalizes `nextFix`
  (`c = 1`). The new case is a head position above `P` with `y ≤ c`.
* (ii) **`nextK K y`** (`DeepTermCompare7NextK.lean`): the least value of a multi-entry
  Klammersymbol `V F K` above `y` (`nextK_spec`). It is built from `normA` (the atom, or else
  its largest component), `iotaK` and `cands`. The general law behind it is **`floor_sem`**:
  over any normal base `G`, if `V G K ρ ≤ V G L x < V G K (ρ+1)`, then one of these holds:
  `ρ = 0`; `ρ = x`; `ρ = V G L x`; or some coefficient of `L`, or `x`, is at least
  `V G K ρ`. The proof follows the first difference of `K` and `L`. On the smaller side it
  uses `absorb`; on the larger side, a fixed point. `floor_code` then shows that the floor
  index is `0` or the value of a subterm.

## 4. Fragments (PROVED)

**`InV ⊇ InU`** (`DeepTermCompare7.lean`; `inU_inV`, `nfV_spec`, `cmpV_spec`, **`cmpV_rank`**).

* Chain bodies are copy chains over the empty body, with nodes of any `InV` value under each
  head, and node sums on top (the count).
* Chain forests are one marker, or several markers with the same stem.
* A unit is read by `chainRead`, from `nextPt` and §2.

**`nested_inV`**: the call that left `InU` (`DeepTermCompare6.nested_is_call`,
`copy (copy nil k₁) k₁`) is in `InV`.

Closure lemmas for the calls of chain units, conditional on the kids and owner being in `InV`:

* `copyLeaf_inV` (`Lim.copyLeaf`);
* `deep_inV` (`Move.deep` / `Lim.deep`);
* `moveCopy_inV` (`Move.copy`, `copy b nil ↦ node b i`);
* `countNode_inV` (moves and limits inside a count);
* `markLeaf_inV` (`Lim.markLeaf`, when the repeated body has a limit stem or a positive count).

**`InW ⊇ InV`** (`DeepTermCompare7Blocks.lean`; `inV_inW`, `nfW_spec`, `cmpW_spec`,
**`cmpW_rank`**). Forests of limit-stem blocks `γ₁ > γ₂ > ⋯` (equal neighbours merge) carry
the state `WInv`. It steps in the range of `[(γ₁,α₁),…,(γₖ,αₖ)]`, by `blocks_two` /
`lit_over_next`, and a unit reads it with `nextK`.

`DeepTermCompare7Obstacle.lean` gives a witness:

* `t₀ ∈ InV` calls (`t₁_is_call`) the two-marker forest `t₁ ∈ InV`;
* `t₁` calls (`two_is_call`) the two-stem forest `t₂`, which is not in `InV` (`two_not_inV`);
* `two_val`: the value of `t₂` is `φ(1@ω^ω, 1@ω^2, 0)`;
* `t₂` is in `InW` (`two_inW`).

## 5. Where it stops: the exact next blocking lemma

The witness (PROVED, `DeepTermCompare7Blocks.lean`):

* `u₀ = unit nil (mark nil (node C nil))` is in `InV` (`u₀_inV`), where
  `C = copy (copy nil k₁) nil` has stem `lit (ω+1)`;
* its leaf limit `u₁ = unit nil (mark (mark nil C) C)` is called (`succ_is_call`) and is not
  in `InW` (`succ_not_inW`);
* `succ_val`: `u₁`'s value is the first value of `Sec ω (Sec (ω+1) F 1) ω`, the two-entry
  Klammersymbol `[(ω+1, 1), (ω, ω)]`.

The proof of `succ_val` already uses the missing step. The inner marker is calibrated over
`D (ω+1) F`, not over a section, and only base change identifies `deriv (D (ω+1) F)` with
`Sec (ω+1) F 1`.

**Blocking lemma.** A forest state whose blocks may have successor stems: the transfinite
`VeblenLinkBlocks.Base`/`block`/`unitB`. That is, `Base Φ g` must allow `f = Φ` or
`deriv f = Φ`. The step is: a block `it (lit γ) α` over `Base Φ` lands in `Base (Sec γ Φ α)`,
and a successor stem read at a unit gives `Sec (γ-1) Φ (ω^ω^x)`.

Its ingredients are proved: `sec_deriv`, `Lv_D_eq_sec`, `fix_D_iff`, `nextK`. Still to do:
export `deriv (Lv (D β) f (a+1)) = Sec (1+β) f (a+1)` (it is proved inside
`lvLaw_of_fixLaw`), and handle position 0 with `veblenWith_rebase`.

After that come two more pieces:

* the transfinite threshold tails: `Delta` markers after a chain forest, the analogue of
  `InF5`'s `FS.tl` / `ThresholdGeneral` over a transfinite base;
* the closure theorem itself, over the whole grammar. The items layer of `InT`/`InU` was
  never shown call-closed.

**Highest ordinal.** The call-closed computable fragment still ends at **S**. The
comparison-correct fragment now contains the nested-copy and two-stem calls. Its values are
cofinal in L(1) (via `InT ⊆ InW`), but call-closure is open. Step 3 (cofinality and transfer
through a call-closed fragment) was not attempted.

**CONJECTURE (paper only):** `u₀`-type terms occur in the call tree of the tapes with at
least 2 pairs. That would need a copy unit whose kids reach a count body with a successor
stem. Not checked.
