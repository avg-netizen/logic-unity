# I1 gain 2: the off-point move inequality, and what still blocks an upper bound (draft)

2026-12-14 · Claude subagent (Lean), lane "gain 2 upper bound". Continues A-R1011 §3
(`notes/drafts/I1-GAIN2-EXACT-draft.md`). New file only:
`lean/LogicUnity/CrossRepo/Gain2UpperMove.lean` (426 lines;
`lake build LogicUnity.CrossRepo.Gain2UpperMove`, 3,366 jobs; no `sorry`, no
`native_decide`; every reported theorem uses only `propext, Classical.choice, Quot.sound`).

Grades: PROVED = kernel-checked here. CONJECTURE = paper argument, not checked.

## Outcome against the lane's targets

1. Off-point move inequality: **PROVED** for all 11 move rules in every zone.
2. A well-founded Φ and a sup-lawful W: **not reached.** §3 names the blocking lemma
   and gives a sharper reason why it is hard.
3. gain 2 ≤ W blockRoot: **not reached**, because there is no W. gain 2 still has no
   upper bound.

## 1. Target 1 (PROVED)

**Super-consistent frames.** `SCons fs ρ` says three things:

* the stack has the right length;
* owner forms point outward;
* every frame dominates the value of its own list, read against the frames outside
  it: `(ev fs[r].list (ρ.take r)).val (fbase …) ≤ look ρ r`.

A-R1002's `Cons` asks for equality here. Actual frames are super-consistent
(`Cons.scons`). Raising the innermost frame keeps super-consistency
(`SCons.raise_last`). Pushing an actual unit value keeps it too (`SCons.push`).

**`Move.ev_le`.** At super-consistent frames no move increases `ev`:

* plain lists, at the owner's base;
* forests, at the innermost frame;
* bodies, at the innermost frame, against every expansive operator.

The proof is ev_agree's induction with ≤ in place of =, with two ingredients.

* Monotone contexts: `Hier_idx_mono`, `it_strict`, `stem_mono` and `sub_mono`.
  Expansiveness and raising come from A-R1005's invariant `inv`.
* `mat_le`: the lifted material of frame c, read at its base, is ≤ `look ρ c`.

The rules `mark0`, `copy`, `reqLeaf` and `kf` replace a frame read (ω^frame) by the
material's value. That value is ≤ the frame, so these four rules can decrease the value
strictly. The rules `unit0` and `om` are exact; `om` uses `lift_snoc_val`, which needs
no consistency hypothesis. The rest are congruences.

**Corollaries.**

* `incr_move_le` and `incr_move_le_above`: a move in a copy head's list does not raise
  the increment `incr k ρ t` at any super-consistent t. In particular this holds at
  every t ≥ s₀, the actual frame value.
* `pchain_le_of_le` and `pchain_move_le`: the point-functional chains
  `pchain (incr k ρ) …` do not increase from s₀ upward. In these chains every inner
  head is read at its own point, so they are the actual copy-leaf children values.
  This is the move half of any stem built monotonically from increments at points ≥ s₀.
* `offpoint_needed`: the hypothesis cannot be dropped. Take one frame with list
  `node nil nil` (value 1), read at the frame value 0. Then `req 0 nil nil` moves from
  ω^0 = 1 to ω^1 = ω.

## 2. Where `ev` fails the sup laws

The leaf, empty and move laws hold for `ev`: exactly at the roots
(A-R1002 `ev_leaf`, `ev_move_root`), and as inequalities at super-consistent frames
(target 1 above).

For the limit law, the defect is at two rules, and both are known in Lean:

* `copyLeaf` fails (A-R1002 `ev_not_lawful`).
* `markLeaf` fails (A-R1002 `ev_not_lawful'`).

CONJECTURE: there is no other defect.

* Plain-zone and body `nodeLeaf`/`reqLeaf` and `unitLeaf` are exact pointwise.
* Congruences pass "child ≤ parent" through the same monotone contexts as `Move.ev_le`.
* Forest leaves iterate `Hier` with an index read at the frames ρ++[s] at base 0. A
  scoped forest list never names its own frame; only marker bodies admit it, and
  deeper units add deeper frames. So the index is constant in the point, and the
  nested children equal the constant-index iterates.

This needs a frame-irrelevance lemma (if t.Ok A n and two stacks agree on A, then `ev`
agrees), which is not written.

So A-R1011's two items are exactly the two body-level iterations:

* the marker count `it stem (ω^(val s))`;
* the copy increment `deepStem (incr s)`.

In both, a quantity read once at the outer point s is compared with nested copies that
read it at larger inner points.

## 3. The blocking lemma, and why it is harder than A-R1011 says

Needed is a body semantics `B b ρ : Transformer`, defined by structural recursion on
terms, that replaces `ev`'s act/stem and satisfies three laws.

* (M) Moves do not increase it at super-consistent frames. `Move.ev_le` is the
  template, and `pchain_move_le` already covers every functional that is monotone in
  the increments at points ≥ s₀.
* (L1) markLeaf: `B (node b nil)` ≥ every finite iterate of `B b` as a transformer.
* (L2) copyLeaf: `B (copy b (node k nil))` ≥ `pchain_B` (inner heads at their own
  points).

With (M), (L1) and (L2), W t = `(ev_B t []).val 0` is `SupLawful` on scoped root terms,
and `Block.le_of_supLawful` gives gain 2 ≤ W blockRoot.

**Why one level of functionalization is not enough (CONJECTURE, paper).** Make the
marker count functional: let `B (node b k) = it (B b) (ω^ω^(y_k))`, iterating the
transformer B b, which reads its own count at its own points. Then (L1) holds exactly,
since `it T ω = ⨆ it T (2^m)`. The defect moves to body `nodeLeaf`:

* node b (node k nil) gives `it (B b) (ω^ω^(y(s)+1))`;
* its children nest `it (it (B b) (ω^ω^(y(·)))) (ω^ω^(y(s)))`, with y read at larger
  inner points.

Here y is the value of a body list, and body lists may name their own frame, so y
depends on the point. The same happens for the copy increment at items-level leaves
inside k. Repeating the argument, a lawful B must functionalize every exponent level
of the list. That means a semantics in types F₀ = Op, F_(d+1) = F_d → F_d, indexed by
the nesting depth of the list. This is a dilator/ptyx-type object (cf. CHARTER Track A),
not a single functional Φ on increments O → O.

Structural recursion on `Term` defines such an object, so well-foundedness itself is not
the obstacle. Proving (L1), (L2) and the Lim congruences at every type level is.

**The exact blocking lemma:** the existence of a depth-indexed functional semantics
`B` satisfying (M), (L1) and (L2). Everything before it is in Lean:

* the move half: `Move.ev_le`, `pchain_move_le`;
* the rank-transfer half: `SupLawful` and `Block.le_of_supLawful` (A-R1002).

## 4. Position

* Lower side, unchanged: sup_k F_k(0) < gain 2 (A-R1013), and sup_k F_k(0) < BHO
  (A-R1016).
* Upper side: none. Any lawful W has W blockRoot ≥ sup_k F_k(0).
* The decisive comparison with `howardThreshold` (BHO) and with Qi's ψ(Ω_ω) stays open
  in both directions.
* CONJECTURE: the type-raising in §3 suggests nesting depth d ↔ Ω_d. That is the shape
  Qi's ψ(Ω_ω) would need, and it argues against assuming gain 2 < BHO.
