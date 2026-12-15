# I1 gain 2: deferred spines and the spine law (draft)

2026-12-15 · Claude subagent (Lean). Lane after A-R1034 (`I1-GAIN2-PTOMEGA-draft.md`):
"(a) decide whether a `Step0`-descendant of `block` carries a list whose nesting depth is
unfolded at the point; (b) if not, prove an invariant bounding that nesting depth; (c)
calibrate `ptOmegaValue`." Candidate A calibration (component 8).

New files only (`lean/LogicUnity/CrossRepo/`):

| file | lines | content |
|---|---|---|
| `Gain2DepthWitness.lean` | 272 | list contexts, `reduceU`, the witness `W`, `deferral`, `evq` readings |
| `Gain2DepthInv.lean` | 196 | the spine law (`Lim.rep_form`, `Move.spine`, `Lim.spine`), `exq` on the spine |

`lake build LogicUnity.CrossRepo.Gain2DepthWitness LogicUnity.CrossRepo.Gain2DepthInv`
succeeded (4,102 jobs). No `sorry`, `admit` or `native_decide`. Every printed theorem
depends only on `propext`, `Classical.choice` and `Quot.sound`. No existing file edited.

Grades: PROVED = kernel-checked here; EXECUTED = run in the scratch simulator (not part of
the repo); CONJECTURE = not checked.

## Outcome

* **(a) Structurally yes, but the existing valuation can't see it.** There is a
  `Step0`-descendant of `block` in which a copy head is still inert and holds a list
  whose point-reading spine depth has not yet been chosen. The depth is chosen when that
  head is activated, independently of every choice made before (PROVED). `evq` gives that
  head no extra reading (PROVED), so the existing laws give no bound above
  `ptOmegaValue` from it.
* **(b) PROVED: the spine law.** The nesting that `evq` reads at a head is the spine
  length `sp k ∈ ℕ` of its list. The same number applies at every point and every frame.
  Moves keep the spine, except `unit0`, which adds one layer. Limits keep it, except the
  top-leaf limit, which replicates one element `2^m` times with the same list slot. Every
  limit in every zone is one finite replication.
* **Implication (CONJECTURE, the failing point for this method).** Choosing the depth
  separately at each point (adaptivity) gains at most the pointwise supremum over finite
  depths. A `D`-index `≥ s` read at the point `s` can't come from spine depth, so the
  spine-nesting route can't reach `nextType (Λ 1) 0`.
* (c) Not attempted.

## 1. The witness (PROVED, `Gain2DepthWitness`)

Notation: `U 0 = nil`, `U (k+1) = unit (U k) nil`; `U 2` is the list of A-R1008's `c7`.
`nest m = rep (req 0 · nil) (2^m) (U 1)`, the `reqLeaf` children of
`ready = req 0 (U 1) (node nil nil)`.

* `wmove`, `wlim`, `wleaf`: a list move, a list limit, and the copy-leaf limit of a head,
  each lifted to a root `Step0` under `wrap`. `wconsume`: `wrap (copy b nil) ⇝* wrap b`
  (two steps: `Move.copy` into the empty frame list, then a marker leaf of index 0).
* `LCtx`: contexts whose hole is the active list slot. These are the head list itself,
  and the list slot of a `req 0` inside one. `peel`: `C[node x nil] ⇝ C[x]` (copy-leaf
  index 0 at the top, `reqLeaf` index 0 inside).
* **`reduceU`**: in every `LCtx`, `U k ⇝* nil` (induction on `k`).
  **`downU`**: `wrap (copy b (U (k+1))) ⇝* wrap (copy b (node (U k) nil))`.
* **`desc_tower`**: `block ⇝* wrap (copy nil (U (2^m)))` for every `m` (the `unitLeaf`
  index at `c6`).
* **`chain_down`**: a head with list `U (k+1)` becomes `2^n` heads with list `U k`.
  Every head except the outermost is inert.
* **`desc_W`**: `block ⇝* W = wrap (copy (copy nil (U 2)) (U 2))` (via `U 4 → U 3 → U 2`).
* **`deferral`**: for all `m m'`,
  `W ⇝* wrap (copy (copy nil (U 2)) (nest m)) ⇝* wrap (copy nil (nest m'))`.
  The outer head fixes depth `2^m` while the inner head still holds `U 2`. After the
  outer head is consumed, the inner head chooses `2^m'`.
* `evq` readings:
  * `exq_U`: `exq (U (k+1)) ρ = 0`. The deferred head has no extra reading.
  * `exq_ready`: `exq ready [] = pv (s ↦ ω^(s+1)) (hq (U 1) [])`, one layer of count
    `ω^(s+1)`.
  * `exq_nest_succ`: each layer of `nest m` is `pv (s ↦ ω^s)` over the rest, so `2^m`
    layers of count `ω^s`.
* **`gain_two_ge_nest`**: `⨆ m, evq (wrap (copy nil (nest m))) ≤ gain 2`. This is the
  uniform family, from the existing laws.

EXECUTED (scratch simulator of `Term.Move`/`Term.Lim` following `classify`, with the
`c0 … c13` and `T15` paths reproduced exactly): with index-0 choices, `W` returns to `c7`
in 11 steps. With marker-leaf index `≥ 1` after the outer head is consumed, `2^n` marker
bodies `copy nil (U 2)` are activated in turn, and each chooses its own spine depth. A
blind bounded BFS (width ≤ 40, depth ≤ 60, indices {0,1,2}) exceeded 11 GB of memory and
was stopped without a result. The witness was found by directed simulation.

## 2. The spine law (PROVED, `Gain2DepthInv`)

`sp (node i _) = sp (req _ i _) = sp i + 1`, otherwise `0`. `sib` is the sibling list under
the top.

* `exq_eq_zero_of_sp`: `sp k = 0 → exq k ρ = 0`. `exq_spine`: if `0 < sp k`, then
  `exq k ρ = pv c (hq (sib k) ρ)`, one per-point layer over the full reading of the
  sibling. So the layer count of `evq` at a head is `sp k`, independent of `ρ` and of the
  point.
* **`Lim.rep_form`** (every zone): `Lim t f → ∃ C g x, ∀ m, f m = C (rep g (2^m) x)`.
* **`Move.spine`** (Items): either `sp` is unchanged and, when `sp > 0`, `sib` is literally
  unchanged; or the move is `unit0` on `unit i nil`, with `sp = sp i + 1` and `sib = i`.
* **`Lim.spine`** (Items): either `sp (f m) = sp k` for all `m`; or `k` is
  `node i (node k0 nil)` / `req c i (node k0 nil)` and `f m = rep g (2^m) i` with `g` adding
  one element with list slot `k0`, so `sp (f m) = sp i + 2^m`.
  `Lim.sib_of_slot`: off the top leaf, the sibling list is unchanged.
* `pointwise_select_le`: `L (d s) s ≤ ⨆ n, L n s` for any `d : O → ℕ`.

What this says for the method. A lower bound via `evq` of one descendant sees, at each
head, a fixed finite number of point-reading layers. Each layer has a transfinite count,
read from list values: `ω^(value of the list slot)`. The depth is never transfinite. It
grows only by `+1` (`unit0`) or by finite replication of the top element. Adaptivity, as
in `W`, lets the depth be chosen per activation, which is per point. But every choice is
a natural number, and `pointwise_select_le` bounds any such selection by the pointwise
supremum `⨆ n` of the `n`-layer readings.

## 3. The two remaining positive steps (exact blocking lemmas)

1. **Limit-closed spine reading (CONJECTURE: provable with existing tools).** Take a
   valuation `evd` equal to `evq`, except that a top-leaf-ready list `req c J (node k0 nil)`
   (and `node J (node k0 nil)`) is read as the pointwise supremum `⨆ n` of the `n`-layer
   nests over `hq J`, instead of as one layer of count `ω^(v+1)`. Its limit law at an
   active head needs continuity: `hd`, `pdeep`, `pv` and the `deepStem` context must
   commute with pointwise suprema of ω-chains of extra readings.
   `Gain2PtOmegaLimit.rep_copy_stem` plus `pdeep_push` prove the analogous statement for
   copy leaves. The move law is `evq`'s, unchanged. `pointwise_select_le` shows that
   `evd` already prices every adaptive choice that `W` offers. So no valuation that
   reads "depth at the point" is needed beyond `evd`.
2. **Strictness or calibration.** No result yet compares `⨆ m` of the `nest m` values
   (or `evd`) with `ptOmegaValue`. The obstacle is the same as A-R1034's: strict
   monotonicity of `deepStem … 0` in the stem. The §5 route of the PtOmega draft
   (`Lv Dg` additivity, `lifts_limit` generalized) would settle both. Not attempted.

CONJECTURE (informal head ↔ type reading, as in A-R1034 §6): `n` layers of count `ω^s`
correspond to roughly `D n`. Then `evd` reaches roughly `D_ω` pointwise, and each level
of deferral nesting (`chain_down`: `U k` heads spawn `U (k−1)` heads) adds a finite
number of levels. Every single term and every point has a finite level, so
`nextType (Λ 1) 0`, which needs `D i` for all `i < w` at its fixed point `w`, is out of
reach of any spine-depth valuation. Reaching it needs a rule that turns a *value* (a
transfinite count) into *nesting*. By `Lim.rep_form`, none of the five leaf limits does
this: each replicates one constructor `2^m` times.

## 4. Position

* PROVED: `desc_W`, `deferral`, `desc_tower`, `chain_down`, `gain_two_ge_nest`; the spine
  law and `exq` on the spine.
* Open:
  * `evd` sub-lawfulness (continuity step);
  * `ptOmegaValue < ⨆ m evq(nest m)`;
  * calibration of `ptOmegaValue` (§5 of the PtOmega draft);
  * whether any mechanism outside spines (for example frame depth: random walks reach
    request level 11, EXECUTED) carries a point-dependent `D`-index.
