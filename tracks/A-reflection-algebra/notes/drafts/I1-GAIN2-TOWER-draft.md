# I1 gain 2: tower of bases: unit0 cleared, the literal deferred reader is frame-blind, and the trivial bound (draft)

2026-12-15 · Claude subagent (Lean), lane "tower-of-bases semantics → SupLawful → gain 2 ≤ W blockRoot".
Continues A-R1036 (`drafts/I1-GAIN2-NATURAL-draft.md` §4–5), A-R1028 (`drafts/I1-GAIN2-BODY-draft.md`)
and Astra's PN transport (`notes/I1-GAIN2-PN-TRANSPORT.md`). New files only:

| File | Lines | Content |
|---|---:|---|
| `lean/LogicUnity/CrossRepo/Gain2TowerCountable.lean` | 39 | every raw rank is countable; `gain 2 < ω₁` |
| `lean/LogicUnity/CrossRepo/Gain2TowerUnit0.lean` | 46 | A-R1036's `unit0` move is exact in A-R1028's `sem`, for every atom family |
| `lean/LogicUnity/CrossRepo/Gain2TowerBlind.lean` | 145 | tower `X_r`, canonical count `μ`, diagonal frame-0 atom; the literal frame-1 reader is blind to frame 0 and not super-consistent |

`lake build LogicUnity.CrossRepo.Gain2TowerCountable LogicUnity.CrossRepo.Gain2TowerUnit0
LogicUnity.CrossRepo.Gain2TowerBlind` passes. No `sorry` and no `native_decide`. The reported
theorems use at most `propext`, `Classical.choice` and `Quot.sound`; `Gain2TowerUnit0.sem_t`
uses no axioms.

Grades: PROVED = kernel-checked here. CONJECTURE = argument on paper.

## 0. Outcome against the halting condition

* **Explicit upper bound: only the trivial one.** `gain 2 < ω₁` (PROVED, §1). This is not a
  semantic bound, and it does not use `SupLawful`. It was not in Lean before. Every semantic bound
  has to beat it to carry information.
* **No `SupLawful` valuation from a tower.** The lane stops at the failing ingredient, which is
  a design point, not a term:
  * The `unit0` counterexample does not transfer to any semantics of A-R1028's shape (PROVED, §2).
  * The tower reader as literally designed in A-R1036 §5 reads frame `c` as `μ` of the
    `X_(c+1)` bottom. That value is computed with outer frames at the canonical zero. On
    A-R1036's own frame list it gives frame 1 = `1`, while the actual value is `ω^(frame 0)`. So
    the frames are not super-consistent once frame 0 ≥ 1 (PROVED, §3).
  * Atom domination (AD) is the only remaining move law. It is stated relative to super-consistent
    frames, so it cannot be discharged for this reader. A root-level move that the literal reader
    makes increasing is CONJECTURE: the full semantics was not built.
* What remains is the **relative reader** (§4, item (iv)): frame `c` is evaluated against the
  *actual* bottoms of the outer frames that its list reads. On the same example, the relative
  count equals the actual value exactly (PROVED, `relative_count`, `counts_vs_ev`).

## 1. The trivial bound (PROVED, `Gain2TowerCountable`)

* `hasRankRaw_lt_omega_one`: `HasRankRaw p α → α < ω₁`. The proof is by induction on the rank
  derivation, using `Ordinal.iSup_lt_omega_one` at limits.
* `gain_two_lt_omega_one`: `BOCutSeries.gain 2 < ω₁`, from `Block.blockRoot_rank`.
* `le_of_supLawful_lt`: any sup-lawful `V` gives `gain 2 ≤ min (V blockRoot) ω₁`.

Consequence for the design: a semantics whose frame reads are **uncountable constants** (Ω-style
placeholders) without a collapse can only give `V blockRoot ≥ ω₁`. Such a semantics is lawful at
best and says nothing beyond §1. An informative bound needs either a collapse or the Church route.

## 2. `unit0_raises` read in A-R1028's semantics (PROVED, `Gain2TowerUnit0`)

The terms `j, K, K', b, T, t, u` of `Gain2NaturalCounter` use only constructors of A-R1028's `Tm`;
root nodes become Items nodes. In `Gain2BodyForest.sem` the following hold for **every**
`AtomFam`, base, frame depth and owner form:

* `sem_K`: `sem K = sem (node j j)`;
* `sem_t`: `sem t = sem u`;
* `val_t`: `val t = val u`.

All three are by `rfl`. A unit there hands the whole numeral family of its list to its forest,
and the empty forest is literally `node N N`.

A-R1036's failure therefore needs a unit that turns its list into an ordinal before applying the
forest. Any tower semantics in which units pass numeral families inherits `sem_unit0_none` and
clears this term. As A-R1028 showed, its limit laws hold by definition for any atom family that
is a fixed functional. The whole question moves to (AD).

## 3. The literal deferred reader is frame-blind (PROVED, `Gain2TowerBlind`)

Setting:

* The tower is Astra's `Tower O r`: `X_0 = O`, `X_(r+1) = PN X_r`.
* Each level has a canonical zero `Z r` and successor `Sc r`. The count is
  `μ 0 = id`, `μ (r+1) N = μ r (N 0 (Sc r) (Z r))`.
* `dg` makes an object read the `X_r` bottom of its own full application.
* `DAt` is the frame-0 atom at `X_1`: `G ↦ G^(ω^(μ 1 y))` at the bottom `y`. This is A-R1036's
  diagonal atom with its bottom moved from `O` to `X_1`.
* `Nj ∈ X_2` is the Church numeral family of `j = req 0 nil nil`. This is A-R1036's frame-1
  list: it reads frame 0.

Proved:

* `μ_itT`: `μ 1 (Sc 1 ^[β] y) = μ 1 y + β` for transfinite iteration at `X_1`.
* `literal_count`: `μ 2 Nj = 1`. A frame-1 reader that reads `μ` of the `X_2` bottom sees `ω^0`,
  whatever frame 0 is.
* `relative_count`: `μ 1 (Nj 0 (Sc 1) y) = μ 1 y + ω^(μ 1 y)`.
* `counts_vs_ev`: the relative increment is `(ev j [μ 1 y]).val 0`, the A-R994 value of frame 1.
  The literal count is `(ev j [0]).val 0`, the same value with frame 0 forced to `0`.
* `literal_not_scons`: for `s ≥ 1`, `¬ SCons [⟨none,nil⟩, ⟨none,j⟩] [s, μ 2 Nj]`. Here `SCons` is
  A-R1020's super-consistency. Under it, `Move.ev_le` makes every move non-increasing. Without it,
  `offpoint_needed` exhibits an increasing move.

Mechanism, and why this is the A-R1036 mechanism once more:

* An element `z ∈ X_(c+1)` can only be turned into an ordinal by applying it to arguments. A
  function `X_(c+1) → O` has no access to the outer bottoms, so it uses canonical ones.
* The material, by contrast, is read at the landing position. There the outer reads occur at the
  bottoms of the actual computation, which are large: forest 0 iterates its input.
* So the reader reads once at a canonical point, while the material re-reads at actual points.

## 4. Where the frame reads can sit (design analysis; CONJECTURE except where cited)

| Placement of frame-`c` reads | Limit laws | `unit0` | (AD) |
|---|---|---|---|
| (i) the forest's input count, frozen for the whole forest application | `markLeaf` fails (A-R1020's (L1)) | exact | — |
| (ii) A-R1036: per-atom read at the ordinal bottom; units evaluate the list at the bottom | all 11 PROVED | fails, PROVED (`unit0_raises`) | — |
| (iii) tower, per-atom read of `μ` at the `X_(c+1)` bottom | by definition (fixed atoms) | exact, PROVED (§2) | frames not super-consistent, PROVED (§3) |
| (iv) tower, per-atom read relative to the actual outer bottoms | by definition, if the atoms stay fixed functionals | exact | open |

Why (i) fails `markLeaf` (paper argument):

* Let `Φ_a` be the body at frame value `a`. Consider the parent `mark l (node b nil)` and the
  child `mark (mark l b) b`.
* The parent is `sup_n Φ_(p.1)^n (F_l) (p)`: every copy of the body reads the outer input `p`.
* In the child, the inner `mark l b` reads the input at which the outer `Φ` applies it. That
  input is larger, since forests are inflationary.
* Already `b = nil` (`Φ_a F = F^(ω^(ω^a))`) separates the two values.

What (iv) has to be:

* The reader for frame `c` at base `X_d` is deferred through **every** level `X_(c'+1)` such that
  frame `c'` is read by frame `c`'s list.
* At full application it evaluates its `X_(c+1)` bottom `z` against the actual lower bottoms
  instead of `Z`. In the example: `μ 1 (z 0 (Sc 1) y) − μ 1 y`.
* `relative_count` and `counts_vs_ev` show that this reproduces the actual (`ev`) frame value on
  A-R1036's configuration, with equality.
* Remaining for (iv):
  1. define the deferral by recursion on the frame stack. `dg` is the one-level case.
  2. Check that the atoms remain fixed functionals, which keeps A-R1028's `lim_le`.
  3. Prove (N)/(AD) as a logical relation between a list at its own base and at the landing
     base, both read relative to the same outer bottoms. Astra's `Ch_uniform` on towers is the
     nil/node/req case with constant atoms.

A remark on collapse routes (paper only):

* A collapse `ψ_c` that is monotone in its ordinal argument and strictly jumps at every
  increase cannot exist on arguments below `Ω_(c+2)` with values below `Ω_(c+1)`. At a fixed
  point, `α ↦ ψ_c(α, y)` would be strictly increasing from `Ω_(c+2)` into `Ω_(c+1)`.
* So a Buchholz-type route needs the `C(α)` bookkeeping, where `ψ` is non-decreasing and jumps
  only on visible arguments. It is not a shortcut around (AD).

## 5. Position

* Lower side, unchanged: `Wd < gain 2` (A-R1029/A-R1034).
* Upper side: `gain 2 < ω₁` (PROVED, trivial). There is no semantic bound.
* The tower route now has the following status:
  * `unit0` is cleared (PROVED).
  * Limit laws hold by definition for fixed-functional atoms (A-R1028).
  * The literal reader is ruled out as a source of super-consistent frames (PROVED).
  * The next object is the relative reader (iv). Its first test is §3's configuration, where it
    is exact.
* Not checked: whether A-R1036's configuration (a unit inside a marker body whose list
  requests frame 0) occurs among the `Step0`-descendants of `blockRoot`.
