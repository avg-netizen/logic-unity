# I1 gain 2: point-dependent head counts below `block` (draft)

2026-12-14 · Claude subagent (Lean). Lane: "can Qi's own moves produce a point-dependent
head count below `block`?" Continues A-R1023 and A-R1025 (`Gain2Nested*`, `Gain2Level2Upper`).
This is Candidate A calibration (component 8).

New files only:

* `lean/LogicUnity/CrossRepo/Gain2HeadCountSpine.lean` (140 lines)
* `lean/LogicUnity/CrossRepo/Gain2HeadCountOmega.lean` (198 lines)
* `lean/LogicUnity/CrossRepo/Gain2HeadCountWitness.lean` (97 lines)
* `tracks/A-reflection-algebra/code/i1_gain2_headcount_search.py` (the grammar simulator
  and the searches)

`lake build LogicUnity.CrossRepo.Gain2HeadCountWitness` succeeded (4,089 jobs). It covers all
three modules. The files contain no `sorry`, `admit` or `native_decide`. Every printed theorem
depends only on `propext, Classical.choice, Quot.sound`. No existing file was edited.

Grades:
* PROVED means kernel-checked here.
* EXECUTED means a bounded computation that was run.
* CONJECTURE means not checked.

Notation:
* `X n` is A-R1011's chain of `n+1` copy heads over `k' = req 0 (unit nil nil) nil`.
* `y n = X n kfop 0`.
* `z = sup_n y n`.
* `Wd = sup_n Gm n 0 = D 1 (Λ 1) 1`.

## Outcome

Neither halting condition is fully met. The lane reached the following.

1. **Within a single term, the head count is syntactic (PROVED, part (b)).** Every stem in
   every term is a chain of exactly `spine b` heads. The count changes only at the copy move
   (one head fewer) and at the copy-leaf limit (child `m` has `2^m - 1` more heads), and that
   index `m` is chosen at the roots.
2. **The mechanism for a point-dependent count exists below `block` (PROVED reachability,
   part (a)).** `T15 = wrap (copy (copy nil L1) L1)` with `L1 = req 0 k' nil` is a
   `Step0`-descendant of `block`. Its inner head is inert, and its list turns into the copy
   leaf `node k' nil` only when the head is activated. The descent duplicates such pending
   heads before they are activated (EXECUTED). Each copy then receives its own limit index.
3. **What separates the two readings (PROVED).** Take any finite composition of chains that
   have fixed head counts. Its value is at most `z`. The per-point reading `Xω` (the
   supremum of the `X n` at every point) passes `z`, and so passes `Wd`, after one more
   application.
4. **Conditional (PROVED):** if `rank(T15) ≥ ptValue`, then `Wd < gain 2`. Here `ptValue` is
   `T15`'s value with the inner head read per point. That rank inequality is the **blocking
   lemma** (§4).

## 1. The head count is syntactic (PROVED, `Gain2HeadCountSpine`)

* `stem_isChain`: `(ev b ρ).stem` is `IsChain (spine b)`. That is, `spine b` heads
  `pStem A S V` stacked over `Delta`.
  * Lists enter only as the increment `A` and the count `V`.
  * Lists never add a head.
* `move_copy`, `lim_copy`: copy bodies are inert. At a copy head:
  * a move either acts in the list, or (if the list is empty) exposes the body as the
    sibling of a node or request;
  * a limit either acts in the list, or is the copy-leaf rule.
* `spine_move_body`: body moves keep the spine, except the copy move (one head fewer).
* `spine_lim_body`: body limits keep the spine, except copy-leaf (`+2^m - 1`).
* `spine_lift`, `spine_X_body`: materialized copies keep their spines.

What this implies for the lower-bound method:
* Under `ev`, every descendant is a finite stack of heads with fixed counts.
* The point dependence enters only through the depths `A(x)` and the counts `V(x)`.
* A-R1023 showed that each head whose depth is at least the point is one type-level diagonal
  (`lifts_diag`). So under `ev`, the number of diagonals a stem can supply is bounded by its
  spine.

The fact that increments and counts never add diagonals is the CONJECTURE of A-R1023 §3.
Its upper-bound form belongs to the Gain2Body lanes.

## 2. Uniform against per-point (PROVED, `Gain2HeadCountOmega`)

* `ptStem A S V g s = ⨆ n, pchain A S V n g s`: the head count read at the point.
* `ptStem_copyLeaf`: `ptStem` is the **exact** limit of the copy-leaf children. By
  contrast, `ev` reads a leaf-listed head as `deepStem (A s + 1)`, whose inner heads all
  have the constant depth `A s`. That reading is only a lower bound
  (`ev_copyLeaf_le_ptStem`).
* `ptStem_good`, `ptStem_refl`: `ptStem` is regular.
* `Xω = ptStem δ Delta 0`.
  * `Xω kfop 0 = z` (by `rfl`).
  * `Wd_le_z`.
* **`comp_le` / `comp_le_z`:** suppose every count in `l` is at most `M`. Then
  `X m₁ (X m₂ (… kfop)) ≤ X (M + |l|) kfop` at every point. At `0` this is at most `z`.
  * Proof: monotonicity in the index; `TRefl` for monotonicity in the operator; and
    `X M (X M g) ≤ X (M+1) g`, which is `twice_le`.
* **`ptStem_passes`:** `z < Xω (Xω kfop) 0`, and `z < deepStem a Xω 0 kfop 0` for every `a`.
  Both therefore exceed `Wd`.
* `headcount_dichotomy` packages the three facts above.

A head at an active position (the top of a marker body on the classify path) is applied at
a single point. At such a head the per-point reading equals the root supremum. This is why
`c12` itself gives exactly `z` and nothing more. A difference can arise only at **inert**
heads, which an outer head applies at many points.

## 3. Below `block` (PROVED path + EXECUTED search)

**PROVED (`desc_T15`).** `block` reaches `T15` in 15 `Step0` steps:
* the first ten are A-R1008's `c0 … c10`;
* the next five are reqLeaf with index 2, a reqLeaf move, copy-leaf with index 0, a reqLeaf
  move, and copy-leaf with index 1.

**PROVED (`T15_ev_inner`).** `ev` reads the inner head `copy nil L1` as a single head
`pStem (incr L1)`.

When the inner head is activated, frame 0's empty list is materialized and `L1` becomes
`node k' nil`. Its copy-leaf children are the chains `X n`.

EXECUTED (`i1_gain2_headcount_search.py`; the simulator replays `c0 … c13` exactly):

* **Breadth-first search over `Step0`-descendants.**
  * Bounds: depth ≤ 34 with indices ≤ 2 and size ≤ 60 (95,978 terms); and depth ≤ 40 with
    indices ≤ 1 and size ≤ 80 (19,201 terms).
  * No term has an inert copy head whose list is *already* a point-reading leaf list. Leaf
    lists only arise at the active position.
  * However, 15,246 and 235 terms respectively have an inert head whose list reads its point
    at least twice. Those heads become copy-leaf-ready when activated. `T15` is of this kind.
* **Probe from step 22 of the same path, `wrap (copy (copy nil L1) nil)`, all indices 1.**
  * The outer head is consumed (copy move, then a marker leaf).
  * The first copy of the inner head is activated and expanded.
  * Later, `unit0`/`unitLeaf` duplicate the forest that still holds the *unexpanded* inner
    head (three copies after 39 steps).
  * So pending copy-leaf-ready heads are copied before activation, and each copy receives
    its own limit index.

## 4. The blocking lemma (CONJECTURE)

**(H) `∀ β, HasRankRaw T15.rows β → ptValue ≤ β`**, where
`ptValue = deepStem (incr L1 [] 0) Xω 0 kfop 0`.

By `wd_lt_gain_of_ptRank`, (H) implies `Wd < gain 2`. `Wd_lt_ptValue` is PROVED.

Why `ev` cannot supply (H):
* `ev` reads each inert copy as one head, so it is below the per-point value.
* By `comp_le`, any valuation that gives each copy one fixed count stays at or below `z`
  on compositions.

Suggested route to (H):
* Define `ev⁺`: `ev`, except that a copy head whose list will become a leaf list at
  activation is read as `ptStem`. These are lists `node i nil`, and lists `req c i nil`
  whose frame `c` has an empty captured list.
* Prove `SubLawful ev⁺`.
  * Already in hand: the copy-leaf case (`ptStem_copyLeaf`, exact) and regularity
    (`ptStem_good`, `ptStem_refl`).
  * Open: the move law. `ev`'s move law is an equality only at the actual frame values
    (`Move.ev_agree`). At other points, `ev` reads `req 0 i nil` as `i + ω^s`, not as one
    leaf. So the reqLeaf move that activates `L1` has to be compared against the per-point
    reading through all contexts, using `TLe` monotonicity.

A remark, not checked: `ev`'s reading `i + ω^s` amounts to "ω^s trailing leaves". Under the
per-point reading, such a list would give a transfinite head count that depends on the
point. That is the head count A-R1025 asked for, the one needed to reach
`nextType (Λ 1) 0` (CONJECTURE).

## 5. Position

* PROVED (unchanged): `Wd ≤ gain 2`.
* PROVED (new): `Wd ≤ z`.
* PROVED (new): on every composition of fixed-count chains, the `ev`-type lower bounds stay
  at or below `z`.
* Open:
  * `gain 2 > Wd`: reduced to (H).
  * whether `z = Wd`: this is A-R1025's conjecture `y (n+1) < Wd`.
  * gain 2 against `Λ 2 0` and against BHO: open both ways.
