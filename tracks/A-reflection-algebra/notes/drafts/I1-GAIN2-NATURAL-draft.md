# I1 gain 2: a frame-reading Church semantics on the real grammar: limit laws proved, `unit0` refutes it (draft)

2026-12-14 · Claude subagent (Lean), lane "(N) → (AD) → blockRoot". Continues A-R1028
(`drafts/I1-GAIN2-BODY-draft.md`). It sits alongside Astra's `Gain2PN*` (commit `ef3267b`,
`notes/I1-GAIN2-PN-TRANSPORT.md`); the relation is given in §5. New files only:

| File | Lines | Content |
|---|---:|---|
| `lean/LogicUnity/CrossRepo/Gain2NaturalHer.lean` | 399 | hereditary order above a threshold `s`; `itT` laws; bottom reads `diag`, `nmr`, `atom` |
| `lean/LogicUnity/CrossRepo/Gain2NaturalSem.lean` | 129 | the semantics `sem` on **`DeepRequests.Term`** (all 5 zones, all 8 constructors); root value `V` |
| `lean/LogicUnity/CrossRepo/Gain2NaturalFund.lean` | 488 | fundamental lemma `good` (binary logical relation) |
| `lean/LogicUnity/CrossRepo/Gain2NaturalLim.lean` | 334 | `lim_le` (all 11 `Term.Lim` rules, all zones), `V_lim` |
| `lean/LogicUnity/CrossRepo/Gain2NaturalCounter.lean` | 177 | `unit0_raises`: an explicit scoped root move with `V t < V u` |

The command `lake build LogicUnity.CrossRepo.Gain2NaturalCounter` builds all five modules
(3071 jobs). None uses `sorry` or `native_decide`. The reported theorems (`good`,
`lim_le`, `V_lim`, `unit0_raises`) use only `propext`, `Classical.choice` and
`Quot.sound`.

Grades: PROVED = kernel-checked here; CONJECTURE = argument on paper.

## 0. Outcome against the halting condition

**No upper bound for gain 2.** The lane stops at an exact failing case in step 2.

* Step 3 (the connection to the real grammar) is avoided rather than solved: the
  semantics is defined directly on `DeepRequests.Term`. This includes `om`, `kf`, `req` in
  every zone, and the `roots`/`kids` zones.
* Three of the four `SupLawful` laws are PROVED for the root value `V`: nil, leaf, and
  limit.
* The **move law fails** at `unit0` (PROVED counterexample, §4).

The result pins down a design constraint that any semantic-atom route must satisfy (§5).

## 1. The semantics (PROVED definitions)

A-R1028's `sem` changes base at every zone change and reads frames through one fixed atom
family. An atom at an inner base cannot see the input of an outer forest. So in that
`sem` only the innermost frame can be read semantically. Outer-frame reads are forced to
be constant, and constant atoms fail by draft §4.1 (CONJECTURE there).

Here the base never changes; everything lives over `Ordinal.{0}`:

* **Environment.** `E : List (O → O)` gives each frame as a function of the bottom
  argument: a constant once frozen, `id` for the innermost frame.
* **Frame atoms.** `atom (frm E c) e G = diag(β ↦ G^(ω^(frm E c β)))`. The innermost frame
  is therefore read at the bottom of *each atom's own application*. This is A-R1028's
  "semantic atom".
* **Lists** denote a pair: an ordinal count, and the A-R1028 Church numeral (for `nil`,
  `node`, `req`).
* **Units.** A unit row is a bottom-reading numeral `nmr`. At its bottom `β` it
  1. freezes the environment;
  2. pushes `id` for its own frame;
  3. applies the forest `O → O` to the frame value `base + count(i)`.
* **Bodies** are type-2 objects.
* **`om` and `kf`.** Each denotes its move result. In `kf` the material is replaced by
  the frame read.

## 2. Fundamental lemma (PROVED, `good`)

`good` is a binary logical relation between the denotations in environments `E ≤ E'`,
over every term of every zone, at every threshold:

* **lists:** the count is monotone in the environment and in the bottom. The Church
  numeral is monotone in the environment and in the iterated map. For every hereditarily
  monotone inflationary `G` it is hereditarily monotone and inflationary.
* **forests:** monotone in the environment and the input, and `ψ v ≥ v + ω^v`.
* **bodies:** monotone in the environment, hereditarily monotone and inflationary.

This is step 1, (N) in logical-relations form, with semantic atoms included. Materials
need no separate naturality lemma: a unit is a numeral of an ordinal, so it is iteration
with its own count by construction.

## 3. Limit laws (PROVED, `lim_le`, `V_lim`)

For all 11 limit rules in every zone, every child is below its parent: the 5 congruences,
`nodeLeaf`/`reqLeaf` in 5 zones, `unitLeaf`, `markLeaf`, `copyLeaf`. This holds in every
monotone environment, for every owner form, threshold and level.

* As in A-R1028, the leaf parents are `P` applied to the child constructor.
* The one new case is `unitLeaf`. Unit counts are absolute, so the children are
  `ψ(a + ψ(a + ⋯))`. They are bounded by `sup_n ψ^n(a + w₀)` through `ψ y ≥ y + ω^y`
  (`unit_iter`).
* `V_nil`, `V_leaf` and `V_lim` give the empty, leaf and limit laws of `SupLawful`.

## 4. The failing case (PROVED, `Counter.unit0_raises`)

Let `j = req 0 nil nil`, `K = unit j nil`, and
`t = node nil (node nil (unit nil (mark nil (node nil K))))`. Then:

* `t.Ok Top 0`;
* `Term.Move [] none t u`, by `unit0` turning `K` into `node j j`;
* `V t < V u`.

Mechanism:

* The unit `K` reads its bottom once and evaluates its frame list `j` there.
* The material `node j j` is a Church numeral whose two atoms each read the bottom of
  their own application.
* The outer atom iterates bodies (type 2), so the inner copies run at ever larger points.
* Writing `g = Y bn fnil`, the proof is the chain `ψ(0) ≤ g(g 0) < g³(0) ≤ ψ'(0)`. Strict
  monotonicity of `V` in the top unit's count finishes it.

Not checked: whether this configuration occurs among the `Step0`-descendants of
`blockRoot`. `SupLawful` only needs that class.

## 5. What this shows, and the relation to `Gain2PN*`

Three requirements, each tied to a by-definition law:

* **(T1)** Forest and body exponents must be Church numerals over the forests' base, with
  per-application frame reads. Otherwise forest `nodeLeaf` fails: the parent reads the
  frame once while the children re-read it at larger inputs.
* **(T2)** `unit0` needs the unit's forest to act on the frame list's *own per-atom
  numeral*, not on a frozen ordinal. This is §4. A-R1028's base-changing `sem` meets it
  exactly (`sem_unit0_none`; Astra's `normalizes_sem`).
* **(T3)** Outer frames must be readable at deeper bases:
  * fixed atoms fail (they reduce to constant atoms, draft §4.1);
  * freezing at units breaks `unitLeaf` when the forest reads the frozen frame
    (CONJECTURE, paper argument).

What remains (CONJECTURE: a design, not built) is A-R1028's tower of bases with
*deferred* outer-frame reads. Each base above `X_(c+1)` would carry a reader for frame
`c`, whose elements read `μ` of the `X_(c+1)` bottom when fully applied. The atom family
stays fixed, so A-R1028's `lim_le` and `unit0` hold unchanged. (AD) then becomes the
naturality bound for materials whose atoms are deferred reads, across the tower.

Relation to Astra's `Gain2PN*` (read only, not edited):

* **Different semantics.** `Gain2PN*` works on A-R1028's `sem` over `Tm`, with constant
  atoms. My files define a different single-base semantics on the real `Term` grammar.
* **The raw-PN obstruction does not apply here.** It concerns `forestNil` on the raw `PN`
  carrier with the full pointwise order. My files have no `PN` carrier and use the
  hereditary threshold order.
* **Overlap.** `Gain2NaturalHer` re-proves the ordinal-base `itT` laws with a threshold
  `s`. Astra's `Gain2PNUniform` generalizes the threshold-free version to any `SupBase`.
  Neither subsumes the other. The threshold is needed for move laws: they hold only at
  points dominating the actual frame value.
* **What is new here, outside `Gain2PN*`:**
  * the limit laws on the real grammar, all zones, with `om`/`kf`;
  * the semantic-atom fundamental lemma;
  * the proved `unit0` refutation of the single-base shortcut.
* **What `Gain2PN*` covers that I do not:** constant-frame material bounds on PN towers,
  exact `unit0` normalization in `sem`, and a hereditary carrier `HPN`. Together with §5
  this gives what the deferred-read tower needs: material bounds on PN towers (Astra), and
  diagonal or deferred atoms with active forests inside material (open, Astra's item 1).

## 6. Position

* Lower side, unchanged: `Wd < gain 2`.
* Upper side: none.
* A trivial bound `gain 2 < ω₁` (ranks of countably-branching derivations) was not
  formalized. It would not use the semantics.
