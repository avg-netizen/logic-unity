# I-1 component 5: Kruskal embedding of unit forests and Carlson coverings of their codes (draft)

2026-12-15 · Claude subagent (lane 5 of `I1-STEERING-FABLE-2026-12-15.md` §6). Uncommitted.
Lean: `lean/LogicUnity/CrossRepo/RnKruskalCover.lean` (453 lines, sha256 `e8d4f0e8…2449`).
Checked with `lake env lean` and `lake build LogicUnity.CrossRepo.RnKruskalCover` (3660 jobs).
No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound` (`emb_ofF`: `propext` only).

## Question

Take `UnitForest.U` terms x, y with x embedded in y as forests, in the rank-monotone sense of A-R993.
Does the encoded order-two code of x then cover into the code of y?

**Answer (PROVED): yes, on the serial and shared-root encoder images.** The shared-root family needs
at least two units. At one unit, the two encoders give different codes for the same term, and neither
code covers into the other (see the overlap section below). This is the first positive link between
a Candidate A relation and Carlson's coverings.

## The relation

A-R993's `Emb` lives on the unit-free forest type `F`, so it has to be extended to `U`.
`RnKruskalCover.Emb` is an ordered homeomorphic embedding. A unit item goes only to a unit item, and a
unit's limit forest is read as lying below that unit. The rules are:

- `nil`;
- `child` and `unit`: the last item goes to the last item of the same kind;
- `dive`: the whole of x goes below the last child root;
- `skipUnit`: the target's last unit item is left unused;
- `split`: an initial block goes into the earlier items, and the rest goes below the last child root.
  **That rest must have no top-level unit.**

What is proved about this relation:

- `emb_ofF` (PROVED): A-R993's `PatternCoverings.Emb x y` implies `Emb (ofF x) (ofF y)`, and
  `U.t (ofF x) = x.o`. So `Emb` extends A-R993's relation.
- `t_mono` (PROVED): `Emb x y → U.t x ≤ U.t y` on **all** of `U`. The unit case uses `J_mono` and
  `J_mono_right`.
- `split_unrestricted_not_monotone` (PROVED): the side condition on `split` is necessary.
  - Take two leaves followed by an empty unit. Its rank is `J 0 2 = 2+ω²`.
  - Unrestricted `split` would embed it below a root of rank `2+ω`.
  - The reason: a unit is a binder over everything before it (`t (unit i l) = J (t l) (t i)`), so it
    cannot be moved inside a subtree that does not contain its `init`.
- `nu_mono`, `w_mono` (PROVED): the number of unit items and the leaf count are monotone under `Emb`.

## The encoders and the main theorem

The encoders are packaged as `Enc`:

- **serial**: `source ms n ↦ serialCode |ms| n`, for every `ms ≠ []`;
- **shared-root W**: `rootedSource ms n ↦ sharedCode |ms| n`, for every `|ms| ≥ 2`.

A covering is `RnCorrespondenceCap.PCov` on `pat c = ⟨size c, rel c⟩`. It is a strictly increasing
map of points that carries rows 1 and 2 forward. This is Carlson's covering, pure case
(`Alexander313.Carlson.IsCovering`, specialised to codes).

- `emb_codeCovers` (PROVED): `Enc x c → Enc y d → Emb x y → CodeCovers c d`.
  - **Proof.** Two invariants decide the result.
    - The unit count gives k ≤ l.
    - The leaf count gives k+n ≤ l+m. Together these give 3k+n ≤ 3l+m.
    - Explicit coverings then exist:
      - `serial_covers_serial`: the identity on blocks, then the tail is shifted.
      - `serial_covers_shared`: shift by one past the root, then the tail.
      - `shared_covers_shared`: the identity on root and blocks, then the tail.
    - Shared (k ≥ 2) never embeds into serial (`not_emb_shared_serial`), by `t_mono` and the
      existing `serial_key_lt_rooted`.
  - The proof is through invariants, so it does not need the encoders to be injective.
- `value_le_of_codeCovers` and `emb_value_le` (PROVED): in any pure-R₂ presentation, `Emb x y`
  implies `canonicalValue 2 c ≤ canonicalValue 2 d`. This is the R-side analogue of
  `leastVal_mono` for original codes; the top point maps below the top point.
- `encoder_mono` (PROVED, one line): the A-R1053 encoder sends `Emb` to `≤`.
  - That encoder maps U terms to *values* (`canonicalRange n`), not to codes, and it is the order
    isomorphism on ranks. So for it, monotonicity is just `t_mono`. There is no covering content,
    because no code or point map exists to cover.
  - The serial and shared-root encoders are the ones for which "covers into" means something.
- A-R1047's normal form was not used. The invariants and `t` are enough on these images.

## The one-unit overlap

`shared_one_not_covers` (PROVED). The terms `rootedSource [0] 0` and `source [1] 0` are literally the
same term, so `Emb` holds by reflexivity. Its two encodings still differ:

- the shared-root code `sharedCode 1 0` has 4 points;
- the serial code `serialCode 1 0` has 3 points;
- the shared-root code does not cover into the serial code.

`value_one` already says the two codes have the same value. So any union encoder that is meant to be
covering-functorial must pick the serial code at k = 1. `Enc` does exactly that.

## Strictness

`covers_not_emb` (PROVED): `serialCode 1 2` covers into `serialCode 2 0`, but `source [0] 2` does
not embed into `source [0,0] 0` (leaf count 3 > 2). Codes also forget wrapper depth.

PAPER (not in Lean): on serial codes, covering holds exactly when k ≤ l and 3k+n ≤ 3l+m. This is
because proper row-two edges and row-one chains stay inside blocks, so blocks map to blocks.

## What this does and does not give for component 5

- **Gives.** On these images, a Kruskal-type relation on Candidate A sources is sent into Carlson's
  covering preorder, with rank, original value and A-R1053 value all monotone. A-R993 and A-R999 showed
  that coverings read on literal patterns cannot do this. Taken together, the covering-compatible
  relation lives on the forest/term syntax, not on rows.
- **Does not give.**
  - The images are parametrised by (k, n), so both orders there are trivially WQO. Nothing here bears
    on a Kruskal-strength independence statement.
  - Other encoders are not covered: the B(j) iteration family, the interacting chain encoder
    `RnCrossBlockSource.encode`, and A_n.
- **Next blocking lemma, if the result is to go beyond these images.** We need a node-level encoder:
  an assignment of code points to the nodes of a general U term under which `split`, `child`, `unit`
  and `dive` act as point maps.
  - No such encoder exists: the current encoders normalise away wrappers and the tree structure.
  - The `unit` rule is the hard case. The B(j) family realises `repUnit` iteration by retained-forest
    blocks whose points are not indexed by the term's nodes.
  - CONJECTURE: an encoder of that kind would make `emb_codeCovers` hold on any step-closed
    fragment whose encoder is order-type continuous.
