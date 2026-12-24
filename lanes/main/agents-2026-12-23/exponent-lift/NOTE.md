# exponent-lift: the general step from a calculus on the exponents to one on the points

24 December 2026, Claude lane (Opus 5.6). Modules `RoadCrossRootMainBenchElf{Base,Cal,Lift,Iter,Suc,Cmp}` (namespace `MainBenchElf`). [Lean] is checked in Lean, no second reader yet; [hand] is argued here only.

**Result.** The general step holds: a calculus on the exponents with ceiling γ gives one on the points with ceiling ω^γ. Iterated from order alone it gives ω, ω^ω, ω^(ω^ω), …, and the names of all stages are exactly the hereditary Cantor normal forms, the known notation for the ordinals below ε₀. **So this line gives no more than known notations, and I recommend closing it.**

## 0. Weak or missing

- **"The line" means this step.** Proved is what the iteration from order alone gives. Not proved: that every calculus from order and movers stays below ε₀. A closure of another kind, not of the form "a calculus on the exponents", is not covered.
- **From order alone the step does not give `mrp` itself** but `mrp` with 0 as first point and with sizes seen from 0 (`ord_emb`, `ord_sets`). The ceiling is the same. How the patterns of the two correspond was not worked out.
- That each stage is defined from movers and order is [hand] (section 1); in Lean there is only `tight_first`. From the second stage on the quantifiers run over definable sets of points: exponents, exponents of exponents.
- The interface `Cal` is made for this step. Three examples satisfy it: order, order with marks, and each lift. `mrp` with free first point was not put into it.
- For a general lift the closed sets are described (`lift_closed`) and a pattern is determined by its least copy (`determined`). A theorem "one pattern iff isomorphic for such and such relations" was not proved for the general step; for successor and limit marks it follows from `suc_same` and `enx_rep`.
- `Types` and `Omit` fail in each lift, as in `enx`: 0, ω is no copy [hand].
- The limit of all stages was not made into one level. Literature not searched; that finite sets of normal forms are coded like this is probably known.

## 1. The step by hand, before Lean (01:03 CST)

**Start.** A calculus C on ordinals: patterns with a size; copies are increasing tuples; the closed sets are the ranges of copies; finite sets have finite hulls that do not go above them; least copies; a program compares their points; ceiling γ: each copy is the image of the least one under an embedding of γ, and the points of least copies are the ordinals below γ.

**The step.** For a world α the exponents form an ordinal E = {ε : ω^ε < α}. From the order and movers one sees E inside α: the points that are `Tight` over the first point o are exactly the points ω^ε, and ε ↦ ω^ε keeps the order. So C can be read on these points: "relations from movers and order" on the exponents are relations on α whose quantifiers run over the points tight over o, and movers of E are increasing maps defined on that set. No new kind of relation is needed for one step, but the quantifiers are relative to a definable set.

A set S of points is closed for the lifted calculus C' if it is empty or
1. o is in S; 2. `Cl` (as for `mrp`); 3. sizes are seen from o (as for `enx`); 4. {ε : ω^ε ∈ S} is closed for C.

A pattern of C' is a pattern D of C and a list w of indices of points of D: the copy is 0, then steps x + ω^(e(w_s)), where e is a copy of D. By 3 each index occurs, and first after all smaller ones.

**What follows from C alone (expected):** least copies (sums and powers are monotone in the exponents), comparison (sums of powers are compared by comparing exponents), finite hulls (take the `Cl` hull, the C-hull of its exponents, add the points ω^ε; no new exponents arise), embeddings (ω^ε ↦ ω^(h ε), h an embedding for C), ceiling ω^γ.

**What needs more:**
- Occurrence along a fixed α below the ceiling needs that every ordinal below γ has a name.
- That this passes to ω^γ needs that finitely many names occur together in one least copy ("joint"), since a sum uses several exponents at once.
- Uniqueness of patterns, finitely many patterns for each size: must be carried along.

**Rows 21 and 22 of the blocked list.** A step x + ω^ε occurs only as "next point tight over x, of the size of the anchor ω^ε", as in `mrp` and `enx`. There is no term x + y for two points of the pattern, and no list of functions. So the general step stays outside both rows.

(Written before Lean. It came out as expected; "joint" is needed also for occurrence, since it says in particular that every ordinal below γ has a name.)

## 2. The general step in Lean

**The interface `Cal γ`**: patterns with a size, finitely many for each size; copies, increasing; least copies with values below γ; a program that compares their points; finite hulls, least among closed sets and nowhere above the given points; finitely many ordinals below γ lie in one least copy; embeddings = the maps that take copies to copies; each copy is the image of the least one under an embedding of γ; a pattern is determined by its least copy.

From the interface alone [Lean]:
- `Cal.passes`, `Cal.few_level`: the level of the calculus has the five parts for all α (also α = 0), and `Few`.
- `Cal.names`: the points with names are exactly the ordinals below γ. `Cal.from_below`, `Cal.ceiling`: a property of finite tuples that the embeddings keep and reflect occurs below γ if at all.

**`lift : Cal γ → Cal (ω^γ)`** [Lean]. `lift_closed`: the closed sets are those of section 1. `embL_iff`: the maps that take copies to copies are exactly those with g 0 = 0 and g (x + ω^ε) = g x + ω^(h ε), h an embedding for the first calculus.

**No sums as operations and no list of functions** were needed (rows 21 and 22).

| | follows from the same property below | needs more |
|---|---|---|
| least copies, embeddings, each copy an image of the least one | yes | |
| comparison | yes | |
| finite hulls | yes | that hulls do not go above the given points |
| all ordinals below the ceiling have names | no | finitely many names in one least copy |
| occurrence along α below the ceiling | no | names for all ordinals below the ceiling |
| finitely many patterns for each size | yes | that every index occurs in the list |
| a pattern is determined by its least copy | yes | the points ω^ε in the copy |

## 3. Check against what is known

| on the exponents | ceiling | lift | ceiling | proved |
|---|---|---|---|---|
| `ord`, order alone, all finite sets closed (`ord_closed`) | ω | `mrp` with fixed first point and sizes seen from it | ω^ω | same embeddings as `mrp` with 0 to 0 (`ord_emb`), closed sets (`ord_sets`) |
| `suc`, with δ + 1 also δ, marks for 0 or successor and limit (`suc_closed`) | ω·ω | `enx` | ω^(ω·ω) | same embeddings (`suc_emb`), same closed sets (`suc_sets`), two sets have one pattern in `enx` iff in the lift (`suc_same`) |

## 4. Iteration

`tower n`: order alone, then n steps. Ceilings `tow n` = ω, ω^ω, ω^(ω^ω), …, increasing, below ε₀ and cofinal in it (`tow_mono`, `tow_lt`, `tow_cof`).

- `tower_names`: **a point has a name in some stage iff it is below ε₀.** `tower_ceiling`: a property that the embeddings of one stage keep and reflect occurs below ε₀ if at all.
- **Are the patterns just hereditary normal forms? Yes.** `towerNote` translates each name into a normal form of mathlib (`ONote`), by recursion on the stage: the step takes the normal forms of the exponents to the normal form of the sum. `tower_all`: every normal form is a name. `tower_cmp`: the program of the calculus gives the same answers as the comparison of normal forms. `tower_pat`: a pattern is determined by the finite set of normal forms of its least copy.
- Which finite sets of normal forms are patterns: the closed ones. So a pattern adds to the notation only the bookkeeping of a closed set.
- At ε₀ the step stands still: ω^ε₀ = ε₀. Going on would need another idea, not another step.

(In Lean `towerNote` is marked noncomputable because its type mentions ordinals. The theorem about programs is `tower_cmp`. The normal forms live in the lowest universe.)

## 5. For the user

This line asked what one can say about points on a line of ordinals if one may only use their order and the ways in which points can be moved. The answer is now fairly complete for the calculi built here: one sees sizes of distances, then sizes of these sizes, and so on, and each such calculus works well: smallest examples, a program, no disagreement between worlds. But what they describe is the usual way of writing ordinals below ε₀, as sums of powers of ω with exponents written in the same way. The moving maps lead to this notation; they do not add anything to it. So these levels are good tests of the method, and they show that passing the test of completion is not by itself a sign of content. They cannot show that moving maps are useless in general: maps with names, maps that belong to a universe or a measure, and relations of other kinds are not covered. A level with content would need a relation between points that does not break up into sizes of steps, so that its smallest examples lie where no notation from below reaches, for instance "whatever shows up between here and that later point has a copy already below here", or maps that come from an elementary embedding. And it would have to be judged by what is proved with it: a bound from both sides, or a use in a proof, not by the five parts alone. (The last two sentences are my judgement, not a theorem.)

## 6. Checks

Official build: exit 0. 41 theorems and definitions: at most propext, Classical.choice, Quot.sound (`scratch/Ax.lean`). Kernel replay of the six modules, one at a time: exit 0. Library commit 4caf362. No `sorry`, no `native_decide`, no existing module changed.

## 7. Suggested text

ROADMAP.md, the old text occurs once.

1. Old: "It sees which exponents are successors and which are limits, no more; its closure contains choices."
   New: "It sees which exponents are successors and which are limits, no more; its closure contains choices. The general step is proved: a calculus on the exponents with ceiling γ gives one with ceiling ω^γ (`lift`); from order alone it gives ω, ω^ω, ω^(ω^ω), …, and the names of all stages are exactly the hereditary Cantor normal forms below ε₀ (`tower_names`, `tower_all`, `tower_cmp`) [Lean, not audited, N:exponent-lift]. So this line gives known notations and is closed. Calculi of another form are not covered."

ROADMAP-DETAILS.md, the old text occurs once.

2. Old: "the choice of the closure looks towards the calculus; `Types` and `Omit` fail [Lean, not audited; `lanes/main/agents-2026-12-23/exponent-next/NOTE.md`]."
   New: "the choice of the closure looks towards the calculus; `Types` and `Omit` fail [Lean, not audited; `lanes/main/agents-2026-12-23/exponent-next/NOTE.md`].

   **The general step, and why the line is closed.** `Cal γ` is an interface for calculi of finite closed sets of ordinals: least copies, comparison by a program, finite hulls, finitely many names in one least copy, embeddings, ceiling γ. It gives the five parts for all α, `Few`, names exactly for the ordinals below γ, and γ as ceiling (`Cal.passes`, `Cal.few_level`, `Cal.names`, `Cal.ceiling`). `lift` turns a `Cal γ` for the exponents into a `Cal (ω^γ)` for the points: S is closed if it is empty or contains 0, is closed for `mrp`, has its sizes seen from 0, and {ε : ω^ε ∈ S} is closed (`lift_closed`). From order alone one gets `mrp` with 0 as fixed first point and sizes seen from 0 (`ord_emb`, `ord_sets`), from marks for successors and limits `enx` (`suc_emb`, `suc_sets`, `suc_same`). Iterated from order alone (`tower`): the points with names in some stage are exactly the ordinals below ε₀ (`tower_names`), the names are the hereditary Cantor normal forms `ONote` of mathlib (`towerNote`, `tower_all`), with the same comparison (`tower_cmp`), and a pattern is determined by a finite set of them (`tower_pat`). So the line gives no more than a known notation. Not covered: calculi from movers that are not of this form, named maps. That each stage is defined from movers and order is [hand] [Lean, not audited; `lanes/main/agents-2026-12-23/exponent-lift/NOTE.md`]."
