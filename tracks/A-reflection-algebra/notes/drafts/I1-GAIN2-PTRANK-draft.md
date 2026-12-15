# I1 gain 2: a per-point valuation, rank(T15) ≥ ptValue, and Wd < gain 2 (draft)

2026-12-14 · Claude subagent (Lean). Lane: "prove rank(T15) ≥ ptValue, hence Wd < gain 2".
Continues A-R1027 (`I1-GAIN2-HEADCOUNT-draft.md`, `Gain2HeadCount*`) and A-R1025
(`Gain2Level2Upper`). Candidate A calibration (component 8).

New files only:

* `lean/LogicUnity/CrossRepo/Gain2PtRankValue.lean` (190 lines): the valuation `evp`,
  expansiveness, lift invariance.
* `lean/LogicUnity/CrossRepo/Gain2PtRankMove.lean` (362 lines): the move law.
* `lean/LogicUnity/CrossRepo/Gain2PtRankInv.lean` (203 lines): the regularity invariant.
* `lean/LogicUnity/CrossRepo/Gain2PtRankLimit.lean` (342 lines): the limit law,
  `evp_subLawful`, `evp_le_rank`.
* `lean/LogicUnity/CrossRepo/Gain2PtRankWitness.lean` (99 lines): `T15`, `Wd < gain 2`.

`lake build LogicUnity.CrossRepo.Gain2PtRankWitness` succeeded (4,094 jobs; it covers all
five modules). No `sorry`, `admit` or `native_decide`. Every printed theorem depends only
on `propext, Classical.choice, Quot.sound` (`Move.pfx_eq` only on `propext`). No existing
file was edited.

Grades: PROVED = kernel-checked here; EXECUTED = bounded computation run; CONJECTURE = not
checked.

## Outcome

**PROVED (halting condition met): `Wd < gain 2`, with no hypotheses**
(`Gain2PtRankWitness.Wd_lt_gain_two`), where `Wd = D 1 (Λ 1) 1 = sup_n Gm n 0` is the exact
supremum of the head-chain family (A-R1025). So the head-chain family does not exhaust
gain 2.

The route is the one A-R1027 suggested, made into a general law: a new sub-lawful
valuation `evp` on **all** scoped root terms (not only on the descendants of `T15`), hence
`evp t ≤ rank t` for every scoped root term (`evp_le_rank`). Then
`ptValue ≤ evp T15 ≤ rank T15` (`T15_rank_ge`) discharges the hypothesis of A-R1027's
`wd_lt_gain_of_ptRank`.

## 1. The valuation `evp` (PROVED definitions, `Gain2PtRankValue`)

`evp` is A-R994's `ev` with one change, at copy heads. Define the *prefix* of an Items list
(`pfx`): `node i _ ↦ i`, `req _ i _ ↦ i`, `unit i nil ↦ i`, otherwise none. Then

  stem (copy b k) g s = max (deepStem (incr k s) S V g s) (ptStem (incr i) S V g s)

when `pfx k = some i` (`S`, `V` the stem and count of `b`), and `ev`'s reading otherwise.
`ptStem A S V g s = sup_n pchain A S V n g s` is A-R1027's per-point head count. All other
clauses are `ev`'s. (`copy_eval` packages the copy clause as `max (pStem …) (preStem …)`.)

Why the prefix: a head with list `node i L` or `req c i L` eventually has the list `i`
followed by more material, so it is at least the per-point chain of heads with list `i`.
The prefix is the right handle because moves never touch it and limits only lengthen it.
This differs from A-R1027's suggestion ("read as `ptStem` the heads whose list *will
become* a leaf list", which depends on frame contents and fails at virtual points, where
`ev` reads the frame as non-empty). The prefix reading needs no frame information.

## 2. Move law (PROVED, `Gain2PtRankMove`)

* `Move.pfx_eq`: every move of an Items list keeps its prefix (`node`/`req` act under it;
  `reqLeaf` gives `X form i L`; `unit0` gives `X own i i`; `om`, `unit` keep `none`).
* `Move.evp_agree`: every move preserves `evp` **exactly** at the actual frame values (same
  shape as `Move.ev_agree`, with `Cons` read by `evp`). At `om` and `kf` the new copy head
  has the empty prefix; its extra reading is `ptStem 0 Δ 0 = deepStem 1 Δ 0` (`pre_zero_le`),
  absorbed by the head's own `deepStem (ω^s)`.
* `evp_move_root`: at the roots, equality.

So the move law A-R1027 flagged as open is **not** an obstacle for this valuation. The
reason is that `evp`'s extra term depends only on the prefix, which is inert. That
dependence is point-dependent, but it does not change when the list moves.

## 3. Regularity invariant (PROVED, `Gain2PtRankInv`)

A-R1002's invariant (`PInv`/`FInv`/`BInv`: monotone, expansive, regular, monotone in the
frames) holds for `evp`. The Items invariant also carries the prefix's invariant (`PreOK`).
New general laws:

* `mx_good`, `mx_reg`, `mx_le`: the pointwise max of transformers preserves goodness,
  regularity and `TLe`;
* `pchain_reg`, `ptStem_reg`: per-point chains preserve regular operators;
* **`pchain_le`, `ptStem_le`**: `pchain`/`ptStem` are monotone in the increment, the base
  stem (`TLe`) and the count.

## 4. Limit law and the rank bound (PROVED, `Gain2PtRankLimit`)

* `Lim.pfx_grow`, `pre_le`: a limit in a list keeps or lengthens its prefix (`nodeLeaf`,
  `reqLeaf`: the prefix becomes `rep (node · k) (2^m-1) i ≥ i`), so the extra reading does
  not drop.
* `rep_copy_ge`: the children `rep (copy · k) (n+1) b` dominate `pchain (incr k) S V n`
  (each head is read at least as `ev` reads it, and the chain is monotone in its base).
* **`copyLeaf_le`**: at `copy b (node k nil)` the prefix is `k`. `ptStem (incr k)` is the
  exact supremum of the chains `pchain (2^(m+1)-1)` (A-R1027's `ptStem_copyLeaf`), which
  the children dominate. The `ev` part is handled by A-R1002's `copyLeaf_ge`.
* `lim_le`: the limit inequality in every zone, for all frames.
* **`evp_subLawful`**, **`evp_le_rank`**: `evp` is sub-lawful on all scoped root terms, so
  `(evp t []).val 0 ≤ rank t` for every scoped root term `t` with a rank.
  `Gain2PtRankWitness.evp_desc0_le`: `evp u ≤ gain 2` for every `Step0`-descendant `u` of
  `block`.

## 5. The witness (PROVED, `Gain2PtRankWitness`)

* `inner_ge`: in `T15 = wrap (copy (copy nil L1) L1)`, `L1 = req 0 k' nil` has prefix `k'`,
  and `incr k' = δ` under `evp` (`incrp_k'`, by `rfl`). So the inner head's `evp` stem
  dominates `Xω = ptStem δ Δ 0` from every threshold.
* `ptValue_le_evp`: `ptValue = deepStem (incr L1 [] 0) Xω 0 kfop 0 ≤ (evp T15 []).val 0`
  (`deepStem_le_same`, then `x ≤ ω^ω^x`).
* `T15_rank_ge`: every rank of `T15` is `≥ ptValue`.
* **`Wd_lt_gain_two`**: `Wd < gain 2`.
* `ptValue_le_gain_two`, `evp_T15_le_gain_two`: the new lower bounds.

## 6. Position

* PROVED: `Wd < ptValue ≤ evp(T15) ≤ gain 2`. Chain: `L(1) < … < Λ₁(0) < Γ(f0) ≤ …`,
  `sup_n Gm n 0 = Wd < gain 2`.
* PROVED (general law): `evp ≤ rank` on all scoped root terms. This is a strictly stronger
  lower-bound tool than `ev`. It is the first one that reads point-dependent head counts at
  inert heads.
* Hand computation, not in Lean: `incr L1 [] 0 = 3`, so `ptValue = deepStem 3 Xω 0 kfop 0`.

Against `nextType (Λ 1) 0` and `Λ 2 0` (not settled):

* PROVED (A-R1025): `Wd < nextType (Λ 1) 0 ≤ Λ 2 0`.
* Not proved: whether `ptValue` (or `sup` over descendants of `evp`) passes
  `nextType (Λ 1) 0`. No upper bound on `ptValue` is proved here.
* CONJECTURE: `ptValue < nextType (Λ 1) 0`. Reason: `Xω` lifts along every `Gm n` (by
  `lifts_diag`, since `Xω ≥ X (n+1)`). Iterating `Xω` boundedly often (`deepStem 3`)
  should give only common fixed points of the `diagonal^[k] (Λ 1)` beyond `Wd`, that is,
  values of `D 1 (Λ 1)` at small arguments. By A-R1027's remark, reaching
  `nextType (Λ 1) 0` needs a transfinite point-dependent head count. Here the head count
  is finite at each point (ω-many choices).
* Open, natural next step: read the full list per point. That is, read a head whose list
  has value `i + ω^v` as `ω^v` trailing per-point chains. Neither `evp` nor `ev` does this.
* Open (unchanged): `z = Wd`?; `gain 2` against `Λ 2 0` and against BHO, both ways.
