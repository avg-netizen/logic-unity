# F5 — G35 coherent limit splice: no-go in the checked region

**Halting condition reached: (b).** A Lean-checked no-go for coherent limit
splices throughout the classified two-scale region and slightly beyond it.
No native overlap exists there, and none can be produced there by a limit
union. Nothing is claimed above the edge.

Date 2026-12-15. Two new Lean files, no existing file edited, nothing
committed.

## Result in one paragraph

Write `edge = ω^(ω·3) + cutoff + cutoff` (`cutoff` as in
`TransfiniteWaveInduction`; the classified cut `G rho = ω^(ω·3)` lies below
it). Any elementary map between **open** canonical diagrams
`Iio e → Iio c` that fixes everything below `a` and moves `a`, with `a+1`
still in the source, sends `a` to a point `≥ edge`. The target cap `c` is
unrestricted. A coherent limit splice is such a map with first image equal
to the new source cap `e`, so it needs `edge ≤ e`. The same holds for each
closed-clip member of the family and for the closed high map itself. The
step-one cap colours `S^e_k` are empty at every cap `e ≤ ω^(ω·3)`, so the
"expanded cap type" comparison is not where the splice dies: it already
dies in the plain open language, at the first moved point.

## Exact class of families excluded

- **[Lean]** Every map `f : Iio e → Iio c` elementary in the plain
  order-and-row language between the open diagrams (rows `Fact` on all
  tuples below the cap, no mask), with `f` the identity below `a`,
  `a < f(a)`, `a+1 < e`, and `f(a) < edge`. No coherence, continuity or
  countability assumption, and no bound on `c`.
- **[Lean]** Every closed high-view map `Map Fact e c true` with the same
  pins (`a < e`, identity below `a`, `a < f(a) < edge`). This covers every
  member of a coherent family whose source cap exceeds `a`: the *seeds*
  with disjoint caps `e_i < b` do not exist below `edge` either, not only
  their limit.
- **[paper, one line]** A union that is elementary between the *expanded*
  open diagrams is in particular elementary for the plain reduct, so it is
  an `OpenMap` and is excluded. This reduct step is the only unformalised
  link, and it runs in the easy direction; the note's iff criterion
  (`I1-G35-LIMIT-SPLICE.md`) is **not** needed and was **not** formalised.

Not excluded: first image `≥ edge`; the successor-cap corner `e = a+1` of
the open statement (irrelevant at a limit cap, and
`overlap_cap_not_successor` already handles overlap there); low-mask
closed maps whose moved point is at the cap.

## Statements (all **[Lean]**)

`lean/LogicUnity/CrossRepo/G35SpliceRegion.lean`, namespace
`…DiagramRecursion.G35SpliceRegion`:

| name | statement |
|---|---|
| `moving_first_image_above` | `high = true`, `a < e`, `f : Map Fact e c high`, identity below `a`, `a < f(a)` ⟹ `edge ≤ f(a)` |
| `overlap_cap_above` | same with `f(a) = e` ⟹ `edge ≤ e` |
| `suitable_roof_above` | `Fact xs l`, last `c`, `length = 2l+1`, `2 ≤ l` ⟹ `edge < c` |
| `suitable_middle_above` | same row ⟹ `∃ e, xs[l]? = some e ∧ edge ≤ e` (the shared pin itself) |
| `cap_colors_empty` / `'` | `e ≤ G rho` (resp. `e ≤ ω^(ω+ω+ω)`), `xs.getLast? = some e` ⟹ `¬ Fact xs 1` |
| `views_agree` | `e ≤ G rho` ⟹ `view Fact e true = view Fact e false` |

`lean/LogicUnity/CrossRepo/G35SpliceOpen.lean`, namespace
`…DiagramRecursion.G35SpliceOpen`:

| name | statement |
|---|---|
| `openView`, `OpenMap` | open diagram on `Set.Iio e`; elementary embeddings between two of them |
| `realize_translate` | each closed clip `[0,t]`, either mask, is definable in the open diagram from the parameter `t` (formula induction, any linear order) |
| `restrictOpen` (+`_apply`) | `f : OpenMap R e c`, `t < e` ⟹ `Map R t (f t) high` for either `high`, same values |
| `open_balanced_clip` | **region-free**: open moving map with `a+1 < e` ⟹ `∃ b = f(a), a+1 < b ∧ Fact [a,a+1,b,b+1] 2` |
| `open_moving_first_image_above` | same hypotheses ⟹ `edge ≤ f(a)` |
| `open_splice_cap_above` | plus `f(a) = e` ⟹ `edge ≤ e` |
| `open_splice_limit_cap_above` | `IsSuccLimit e`, `a < e`, identity below `a`, `f(a) = e` ⟹ `edge ≤ e` |

## How it is proved, and how much is new

Honest sizing: the closed-clip no-go is a short composition of two existing
theorems, `CriticalClip.balanced_clip` (a moving high map carries the
four-pin row `[a,a+1,b,b+1]/2`) and
`TwoScaleExact.nonterminal_above_two_scale` (every nonterminal row has roof
beyond `edge`). The row has roof `b+1`, and `edge < b+1` gives `edge ≤ b`.

What is new work:

1. The open-diagram restriction (`realize_translate`, `restrictOpen`,
   about 150 lines, adapted from `ReflectionDiagramClipping` with an open
   ambient structure). This is what lets the no-go speak about the *union*
   of a family directly, instead of through the paper criterion.
2. `cap_colors_empty` and `views_agree`: the computation of `S^e_k` the
   brief asked for. It is uniformly empty, because `exact_two_scale` forces
   `2 ≤ l` on every row in the region.
3. `suitable_middle_above`: the shared pin of any suitable row is `≥ edge`,
   stronger than the roof bound.

## Reading of the candidate caps (**[paper]**, not Lean-checked as stated)

I read θ as the long scale `ρ² = D ρ`; the notes do not fix it in the
files I was pointed to, so treat this identification as my reading. Under
it, the transplant of the pure-order control (fix below θ, θ+t ↦ θ·2+t,
new cap θ·2 ↦ θ·3) fails for a plain-language reason: θ·2 = `G 1` is a
roof with head θ (`long_roof`), whereas θ is `D` at a limit index and is
not a roof, so the open formula `∃y z, row(y,z,x)` separates the first
moved point from its image. The Lean theorems above do not depend on this
reading: they cover every cap below `edge`, whatever θ denotes.

## Build status and integrity

- `lake build LogicUnity.CrossRepo.G35SpliceRegion` — success, 3714 jobs.
- `lake build LogicUnity.CrossRepo.G35SpliceOpen` — success, 3715 jobs.
- Run from `lean/` under `timeout 1500`. No warnings or errors from either
  new file. No `sorry`, no `native_decide`, no new axioms.
- `#print axioms` at the end of each file, 14 reports in total
  (7 + 7): every one is exactly `propext, Classical.choice, Quot.sound`.
- One failed first build of `G35SpliceOpen` (`Order.lt_add_one` is not a
  name; replaced by root `lt_add_one`). Nothing else failed.
- No `App*` module, `lanes/astra` or Astra lane file touched. No network
  use, no embedding service.

## What this does not show

- It does not decide G35. It says the splice mechanism cannot fire below
  `edge`; above it the question is open.
- `I1-FRONTIER.md` records exact classification further up (the strips
  below `C+C` and at `2C`, `3C` for `C = ω^(ω²)`). I did not read or use
  those modules, so the edge here is the two-scale one named in the brief,
  not the best available.
- The expanded-language iff of `I1-G35-LIMIT-SPLICE.md` remains
  **[paper]**.

## Single next step

Move the edge, not the mechanism: `open_balanced_clip` is region-free and
says every open splice plants the nonterminal row `[a,a+1,b,b+1]/2` at
its first image, so `b+1` is a moving roof. Combine it with the strongest
available "no nonterminal row below X" theorem from the `C = ω^(ω²)`
strips (the analogue of `nonterminal_above_two_scale` there) to push the
no-go to that X in a few lines; the first place a coherent limit splice
can even be attempted is then the first `MovingRoof`, where
`no_odd_at_first_moving_roof` already forbids the suitable row itself.
