# I1 gain 2: frame depth feeds counts, not layers (draft)

2026-12-15 · Claude subagent (Lean). Lane after A-R1039 (`I1-GAIN2-DEPTH-draft.md`):
"decide whether frame depth can supply a point-dependent D-index. (a) If yes, build a
`Step0` descendant of `block` and prove gain 2 above `⨆ m evq(nest m)`. (b) If no, prove
an invariant in Lean bounding the D-index a frame-reading valuation of this family can
credit, and state the consequence." Candidate A calibration (component 8).

New files only (`lean/LogicUnity/CrossRepo/`):

| file | lines | content |
|---|---|---|
| `Gain2FrameCompose.lean` | 104 | `pdeep_comp`, `hd_pdeep`, `rmap_wmap`, `frozen_two` |
| `Gain2FrameLocal.lean` | 328 | locality, frozen layers, `frozen_collapse`, blind domination |

`lake build LogicUnity.CrossRepo.Gain2FrameCompose LogicUnity.CrossRepo.Gain2FrameLocal`
succeeded (4,104 jobs). `lake env lean` on both files reports no warnings or errors. No
`sorry`, `admit` or `native_decide`. Every printed theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`. No existing file was edited. No search or enumeration
was run.

Grades: PROVED = kernel-checked here; CONJECTURE = not checked.

## Outcome

**(a) No, for the `evq` family.** In this family a frame reaches a head in only two ways:
as the base `look ρ c` at which a request's list slot is read, which sets a layer's
trailing count, and through the plain increment. Neither changes how many layers are read
at the head's point. The Lean results below make this precise. I built no witness,
because frame depth has no D-index to give in this family.

**(b) PROVED: the frame law.** At a copy head with outer frames `ρ` and point `s` (the
head's own frame, index `ρ.length`):

1. **Locality** (`evq_local`, `exq_local`, mutual induction over all zones). The reading of
   a term depends only on the frame levels in its scope `A`. If two stacks of the same
   length agree on `A`, the readings are equal, through every push and every marker body.
2. **Frozen layers** (`frozen_of_scoped_node`, `frozen_of_scoped_req`, `exq_frozen`).
   Suppose a spine layer's list slot is scoped to the outer frames (`¬ A ρ.length`) and,
   for `req c`, `c < ρ.length`. Then the layer's trailing count does not depend on the
   point, and the layer is `pdeep τ (hq i ρ)` for one ordinal `τ`. The ordinal can be
   large, since it is an outer frame value pushed through the slot. It is still a
   constant.
3. **Frozen counts compose additively** (`pdeep_comp`). The result is
   `pdeep c (pdeep a B) ≤ pdeep (a+c) B`, the converse of A-R1034's `pdeep_add`, so in the
   `MLe` order the two sides are equal. A plain head beside a frozen stack is absorbed into
   its base (`hd_pdeep`). Two adjacent frozen layers in `evq`'s shape are one
   (`frozen_two`).
4. **Collapse** (`frozen_collapse`). If the top layer of a list is frozen, then
   `exq k ρ ≤ pdeep (tz k ρ) (fz k ρ)`. That is a single constant count (the sum over the
   run) over a regular map made of the run's plain heads and the first live layer below
   it. From any threshold `σ` with `τ ≤ ω^σ`, a frozen layer is at most one layer of count
   `ω^s`, the layer of A-R1034's `Ψ` (`frozen_le_live`).
5. **Outer frames never beat the point** (`exq_le_blind`, `hq_le_blind`). From any
   threshold `σ` above all outer frames, a head's extra reading and its whole head map are
   at most their **frame-blind** readings (`exb`, `hqb`). In a frame-blind reading every
   outer frame is read as the head's own point. The frame-blind reading is also
   indifferent to frame depth (`exb_relevel`): `req c` reads exactly what `req n` reads
   for every `c ≤ n`.

Together with A-R1039's spine law, the layers read at the point of a head are its live
spine layers, at most `sp k`, which is point-independent (`exq_spine`). Frames add at most
one frozen layer per run. Above the frames they add nothing that the frame-blind reading
does not already give, and in that reading the frame level is irrelevant. An outer frame's
value can make a count or increment larger, but it is a **value** sitting in a first-order
slot. It never becomes a **layer**.

On the grammar side (already PROVED in A-R1039, `Move.spine`): every frame-reading move
(`reqLeaf`, `copy`, `mark0`, `kf`, `om`) puts the frame's material into the list (count)
slot of `X form i M` and leaves the sibling list `i`, and with it the spine, unchanged.
Frame values therefore enter syntax only where `evq` reads them as counts.

## Consequence for the lower-bound method

* PROVED. No valuation of the `evq` family credits, at any head, more point-reading layers
  than its spine has. Frame depth contributes only:
  * constants: frozen layers, which collapse to one per run and lie below one `Ψ`-type
    layer from a threshold on;
  * first-order data: counts and increments, which are dominated above the frames by the
    frame-blind reading.
* CONJECTURE: informal reading as in A-R1034 §6 and A-R1039 §3. A value fed into an index
  slot gives closure under that value's own function, which is a maximum of D-indices and
  not a sum. Only map-over-map nesting (spine layers, stacked stem heads) adds D-levels,
  and that nesting is syntactic. So the D-index any term of this family can credit is a
  natural number fixed by its syntax. Per-activation choice gives at most the pointwise
  supremum (`pointwise_select_le`), about `D_ω`. `nextType (Λ 1) 0` and anything above
  `⨆ m evq(nest m)` that needs a point-dependent D-index are out of reach of
  frame-reading valuations.

## Exact blocking lemmas

1. **Whole-term blind domination (open).** Items 1–5 are head-local, and item 5 needs the
   threshold `σ ≥` every outer frame. Inside list slots read at base `0` (forest-node and
   body-node counts), inner heads run at points below the frame values. The natural
   statement is that `evq t` at frames `ρ` and point `x` is at most `evq t` with every
   frame and the point raised to `max(ρ, x)`. It would follow from frame-monotonicity
   (`PInv`/`FInv`/`BInv`, already proved) together with point-monotonicity of every
   reading, by induction over the term. It is not formalized here.
2. **Value-to-layer reading.** Passing `⨆ m evq(nest m)` with a valuation needs a rule that
   reads a list value as a number of **nested** layers. For example, read `i + ω^v` as `v`
   nested `pv` layers, rather than `ω^v` trailing chains. Its limit law at the leaf limits
   (`reqLeaf`/`nodeLeaf`, `Lim.rep_form`: children are `2^m` finite replications) needs
   the parent reading to be at most `⨆ m` of the `2^m`-nested readings. CONJECTURE: this
   fails as soon as `v` is transfinite at the point, so no sub-lawful valuation of that
   kind exists. That would make the obstruction a property of sub-lawfulness on this
   grammar, not of `evq`. The comparison "ω-nested > sup of finite nestings" needs the
   unproved D-calibration of `pdeep` (PtOmega draft §5).
3. Strictness `ptOmegaValue < ⨆ m evq(nest m)` and the calibration of either value
   against `D 1 f0` remain open (unchanged from A-R1039).

## Position

* PROVED:
  * `pdeep_comp`, `hd_pdeep`, `frozen_two`;
  * `evq_local`, `exq_local`;
  * `frozen_of_scoped_*`, `exq_frozen`, `frozen_collapse`, `frozen_le_live`;
  * `exq_le_blind`, `hq_le_blind`, `exb_relevel`.
* The lane's answer: (b). Frame depth does not supply a point-dependent D-index for the
  `evq` family. Any further lower bound has to come from a value-to-layer reading
  (blocking lemma 2) or from an argument that is not a valuation.
* Tooling note: `ulimit -v 8000000` makes Lean abort at startup ("failed to create
  thread"). Lean checks therefore ran under `timeout` only. No search was run in this
  lane.
