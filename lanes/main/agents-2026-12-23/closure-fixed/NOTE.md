# closure-fixed: the closure "points fixed together with y"

24 December 2026, Claude lane (Opus 5.6). Modules `RoadCrossRootMainBenchCfx{Def,No,Both,Ceil,Min}` (namespace `MainBenchCfx`). [Lean] is checked in Lean, no second reader yet; [hand] is argued here only; [computation] is a search.

**Result.** `ClF` alone gives no calculus with the five parts: least copies fail. Both closures together give one (`mrb`), and it is again one of weak orders, now with one mark. There is a general reason: whatever a finite tuple of points shows of order and movers, by facts that the embeddings keep and reflect, a tuple below ω^ω shows too.

## 1. Weak or missing

- **For `ClF` part 2 of the test fails**, so parts 3 and 4, which speak of least copies, fail with it. Occurrence (part 1) and recovery (part 5) for `ClF` alone were not settled.
- **`mrb` is hardly more than `mrp`.** The only new information is whether steps by 1 occur. Its embeddings are fewer still: they send 0 to 0 or a limit and keep steps by 1. From ω to ω only the identity is left [hand].
- **The ceiling has a hypothesis**: the facts must be kept and reflected by the maps `EmbB`. The theorems give this for the facts listed in section 4. It is not true of every relation one can define from movers (`fst_not_inv`), and nothing is said about first-order formulas with quantifiers over all points, about infinite partial maps, or about worlds with a named mover (lane named-mover).
- `min_partsB` and `clF_min` say that a finite list exists. No program is given.
- Literature not searched. Strength bounds and use in a proof: not treated.

## 2. The closed sets of `ClF` (question 1)

`Fixed y z`: z ≤ y and each mover that fixes y fixes z; this says y = z + n (`fixed_iff`). For a finite set S the points fixed by all movers that fix S point by point are exactly these, for y in S (`determined_iff`). So `ClF` is "all points determined by the set". Finite sets have finite hulls (`clF_hull`).

A finite closed set consists of blocks λ, λ+1, …, λ+n with λ zero or a limit. The natural relations are order, `Easier` (comparison of distances) and `Fixed`; `Fixed` is needed, since 0, 1, 2 and 0, ω, ω·2 agree in `Easier` [hand].

**Least copies fail** (`clF_no_least`) [Lean]. In each α ≥ ω^3 take the 15 points

- ω·0, ω·1, ω·2, ω·3, ω·4;
- ω^2, ω^2 + ω·a, ω^2 + ω·17;
- ω^2·2 + ω·(0, 4, 8, 12, 16);
- ω^2·3, ω^2·3 + ω·b.

For (a, b) = (6, 11) and (7, 10) all facts are the same. A copy below both would need 17 ≤ 6 + 10: the middle block must be longer than 16, and its second part at most b. The theorem holds for every choice of facts between two extremes: only "which pairs go to which pairs by one mover" with `Fixed`, and all of order, `Easier` and `Fixed`. So a better choice among these relations does not help.

What is left is the second-best: **finitely many minimal copies, one list for all worlds** (`clF_min`), and they are parts of least copies of `mrb`.

Search [computation]: among random sets ω·k, facts about movers only, the only failure found has 9 points: k = 0, 3, 5, 11, 16, 24, 26, 28, 30 and 0, 4, 5, 11, 16, 23, 25, 27, 29. In the samples with 6 to 8, 10 and 12 points there was none (800 to 12,400 random sets for each size). For all comparisons of distances the samples showed no failure along ω^2 (up to 12 points); whether there is one there is open. The search is `scratch/ilp.py`, the set above `scratch/blocks.py`.

## 3. Is there more than weak orders? (question 2)

- **`ClF`: yes in form, no in substance.** The order of its own steps does not determine the facts: ω·(0, 1, 3, 6) and ω·(0, 1, 3, 7) have the same order of steps, and only in the first is the last step at most the sum of the first two (`clF_more`) [Lean]. But its patterns are parts of marked weak orders (`inv_clF` with `ceiling`): one leaves out points of a closed set and sees how many were left out only through comparisons. This is also what destroys least copies.
- **Both closures together** (`ClB`): finite hulls (`clB_hull`); a finite `Cl`-closed set is `ClF`-closed iff its first point is 0 or a limit (`clF_tuple`). The patterns are those of `mrp` with a mark that says whether steps by 1 occur. This is a level, `mrb`, with all five parts (section 5).
- **A relation beyond both**: "the first point that can stay when x goes to y". For y = x + ω^ε it is x + ω^(ε+1), so it sees that one exponent is the next one. It is not kept by the embeddings (`fst_not_inv`) [Lean]. As a closure it has infinite hulls: 0, 1 give ω, ω^2, … [hand]. A closure in the other direction (add x + ω^(ε−1), …, down to a limit exponent) should have finite hulls and give weak orders of exponents with marks for "next" [hand, not worked out].

## 4. The general reason (question 4)

`EmbB g`: g takes each step by ω^ε to a step by ω^(h ε), h increasing, and keeps and reflects "0 or a limit".

1. **`from_below`**: each finite tuple in any α is the image of a tuple below ω^ω under such a map. The reason: only finitely many exponents occur, and they can be renumbered by 0, 1, 2, ….
2. **`ceiling`**: a property R of m-tuples, in all worlds, that depends on the values only and is kept and reflected by the maps `EmbB`, (a) holds below ω^ω if it holds anywhere, (b) is given by a set of patterns of `mrb` with places: ρ has R iff ρ is such a part of a copy. `ceiling_scales`: if R is kept and reflected by all `Scales`, patterns of `mrp` are enough, without marks.
3. **`ceiling_level`**: a calculus of points along ordinals whose copies are such properties has no pattern that occurs only above ω^ω, and all points of least copies are below ω^ω.
4. **`min_partsB`**: for each such R there is one finite list for all worlds of patterns with places whose least copies give exactly the minimal tuples with R. This contains `min_parts` for diagrams of partial maps.

Which properties qualify [Lean]: order, comparison of distances, `Tight`, "this finite partial map between the points belongs to a mover" (`inv_lt`, `inv_easier`, `inv_tight`, `inv_has`: for all `Scales`); "0 or a limit", `Fixed`, "the set is `ClF`-closed" (`inv_lz`, `inv_fixed`, `inv_clF`: for `EmbB`); with them negations, conjunctions and conjunctions of any size (`Inv.not`, `Inv.and`, `Inv.all`).

**For the user:** as long as a calculus sees points only through order and through which finite partial maps extend to increasing maps, a pattern is at most a finite weak order of steps with one mark, seen through some of its points, and the notation it gives stays below ω^ω. `mrp` and `mrb` already show all of that. More needs something else in the pattern: a relation with quantifiers over the world, a named mover, or structure from the measure.

## 5. The level `mrb` (question 3)

| requirement | state |
|---|---|
| five parts of `Level.Passes` | yes, all ordinals (`mrb_passes`) [Lean] |
| `Few` | yes (`mrb_few`) [Lean] |
| `Types`, `Omit` | no: 0, 2 is no copy; 0, 1 without 0 is none [hand] |
| closure defined from movers | yes (`Cl`, `ClF`), no arithmetic in the definitions |
| finite hulls | yes (`clB_hull`) [Lean] |
| representation | yes (`mrb_rep`): the copies are exactly the finite sets closed in both ways; two of them have one pattern iff they are isomorphic for `Easier`, `Tight`, `Fixed`; every pattern occurs in each α ≥ ω^ω [Lean] |
| embeddings without patterns | yes (`embB_iff`: exactly the maps that take copies to copies); the description uses powers of ω. A version without them, as `scales_char` for `mrp`, was not written |
| what restriction to finite observations preserves | `ceiling`, `min_partsB` [Lean], existence only |
| comparison under iteration, strength bounds, use in a proof | not treated |
| closure fixed beforehand | the two closures come from audit-movers, before the calculus; taking them together was decided in this lane after `ClF` alone had failed |

I do not suggest it as a replacement for `mrp`. It answers the objection that `Cl` was one choice among several: with `ClF` added the content is the same up to one mark.

## 6. Checks

Official build: exit 0. 22 main theorems: at most propext, Classical.choice, Quot.sound (`scratch/Ax.lean`). Kernel replay of the five modules, one at a time: exit 0 (`scratch/kernel.log`). No `sorry`, no `native_decide`; one finite check (50,625 comparisons for the 15 points) uses `decide +kernel`, which adds no axiom.

## 7. Suggested text

ROADMAP.md, each old text occurs once.

1. Old: "its embeddings are few, and its closure is one of several natural ones; whether it is the right one is a matter of judgement"
   New: "its embeddings are few. Its closure is one of several natural ones: \"all points fixed with y\" alone has no least copies (`clF_no_least`), both together give the same content with one more mark (`mrb_passes`, `mrb_rep`) [Lean, not audited, N:closure-fixed]; which one is right is a matter of judgement"
2. Old: "Other calculi, among them products and sets of all patterns: Details, \"3. One measure\"."
   New: "**What order and movers alone can give:** every fact about finitely many points that the embeddings keep and reflect, such as order, comparison of distances and which finite partial maps extend to a mover, is a fact about finite weak orders of steps with one mark, and occurs below ω^ω if at all (`ceiling`) [Lean, not audited, N:closure-fixed]. Named movers and relations with quantifiers over all points are not covered.

   Other calculi, among them products and sets of all patterns: Details, \"3. One measure\"."

ROADMAP-DETAILS.md, each old text occurs once.

3. Old: "the points that are fixed with y give another one, with finite closed sets and no calculus so far (`audit-movers/scratch/Clo.lean`)."
   New: "the points that are fixed with y give another one, with finite hulls (`clF_hull`) but without least copies: in each α ≥ ω^3 there is a closed set of 15 points with two incomparable copies and none below both (`clF_no_least`). There are finitely many minimal copies, one list for all worlds (`clF_min`, existence). Both closures together give a level `mrb` with the five parts and a representation theorem (`mrb_passes`, `mrb_rep`); its patterns are those of `mrp` below with a mark for steps by 1.

   **The reason is general:** each finite tuple of points is the image of a tuple below ω^ω under an embedding (`from_below`). So a property of tuples that the embeddings keep and reflect is given by patterns of `mrb` with places and occurs below ω^ω if at all (`ceiling`), and its minimal tuples come from one finite list (`min_partsB`). Order, comparison of distances, `Fixed` and \"this finite partial map belongs to a mover\" are such properties; \"the first point that can stay when x goes to y\" is not (`fst_not_inv`) [Lean, not audited; `lanes/main/agents-2026-12-23/closure-fixed/NOTE.md`]."
