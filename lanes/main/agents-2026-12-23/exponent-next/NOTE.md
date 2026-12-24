# exponent-next: a closure from moving maps that sees the next exponent

24 December 2026, Claude lane (Opus 5.6). Modules `RoadCrossRootMainBenchEnx{Def,Num,Pat,Level,Ceil}` (namespace `MainBenchEnx`). [Lean] is checked in Lean, no second reader yet; [hand] is argued here only.

**Result.** The calculus exists. The level `enx` has the five parts for all α > 0, finitely many kinds for each size and a representation theorem. The points with names are exactly those below ω^(ω·ω) = ω^(ω²), so it goes beyond ω^ω. ω^(ω²) is also the new ceiling. No sums as operations were needed.

## 0. Weak or missing

- **What is gained is small.** A pattern is a weak order of steps with marks "exponent 0 or a successor" and "limit". ω^(ω²) is the order type one gets by counting successors and limits among the exponents. It is no sign of strength.
- **The gain comes from a quantifier over the world.** "No y at all" in the mark is what forces a limit exponent; the closure makes it visible inside the finite set. Patterns with this mark and without rules 3 and 4 would name ω^ω too [hand]. The rules are there so that finite closed sets represent the relation, not to reach the number.
- **The closure contains choices** (section 1): rule 4 only from the first point, and rule 3. Rule 3 was chosen because the pattern should decide which exponents are limits, so it looks towards the calculus. The definition was written before the proofs, with one change of the marks (end of section 1); it is in one commit with them, so this cannot be seen from outside.
- **The ceiling is not final**: "the next limit exponent" is also defined from movers and order, and the embeddings do not keep it (`nlim_not_inv`). One can go on; see section 5.
- `Types` and `Omit` fail: 0, ω is no copy; 0, 1, ω without 1 is none [hand].
- The embeddings are few: 0 stays, h (ε+1) = h ε + 1, limits go to limits. Below ω^ω they fix everything [hand].
- α = 0 is left out (no closed set there contains a first point). `min_partsN` gives existence of a finite list, no program. Strength bounds, use in a proof, comparison under iteration: not treated. Literature not searched.

## 1. The relation and the closure, fixed before any proof (00:46 CST)

A mover is a strictly increasing map from α to ordinals. o is the first point of α.

**Relation.** `Fst x y z`: z is the first point above x that can stay when x goes to y (z is least with: x < z and some mover has x ↦ y, z ↦ z). From `closure-fixed`. Expected: for x < y it says z = x + ω^(ε+1), where ω^ε is the leading term of y − x; for y = x it says z = x + 1.

**Closure.** A set S of points is closed (`ClN`) if
1. o is in S;
2. (`Cl`, as for `mrp`) for x < y in S the first point to which x cannot go while y stays is in S;
3. (sizes are seen from o) if x < z are in S and z is `Tight` over x (x can go to every point before z while z stays), then the point p that is `Tight` over o and as far from o as z from x is in S ("as far": `Easier` in both directions);
4. (one step down) if p in S is the first point that can stay when o goes to some y, then the least such y is in S.

**Expected finite closed sets:** 0, tight steps by ω^ε, for each ε that occurs the point ω^ε, and with ω^(δ+1) also ω^δ. So the exponents that occur go down to 0 or a limit.

**Why this closure.**
- Rule 4 is the relation `Fst` read backwards: a closed set that contains the point where a movement stops being felt contains the smallest movement that is felt so far. Forwards the relation has no finite closed sets: 0, 1 gives ω, ω^2, ….
- It makes a negative fact visible. "p is not the first point that can stay, for no y at all" speaks of the whole world. In a closed set it is enough to look at the points of the set. This is what a pattern can say about a limit exponent.

**What is a choice.**
- *Rule 4 only from o.* From every x in S in place of o it leads to infinite sets: from 0, ω one gets 1, then 2, 3, … (to be proved). o is the only point that is distinguished by the order alone, but this is a choice.
- *Rule 3.* Without it a step that is not first seen from o has an exponent about which the pattern cannot say whether it is a limit. The rule uses only `Tight` and `Easier`, the relations of `mrp`. It produces points ω^ε and not all differences z − x; so no sums enter beyond what `Easier` says already.
- *What a pattern says*: the relations of `mrp` and, for each step from x to the next point z, whether z is `Fst x y z` for some y. The case y = x is included: `Fst x x z` says z = x + 1. So the mark means exponent 0 or a successor, no mark means a limit exponent.
- *Embeddings*: those that keep and reflect the relations on closed sets. Expected: ω^ε ↦ ω^(h ε), 0 ↦ 0, h 0 = 0, h(ε+1) = h(ε)+1, limits to limits.

**One change after the first draft.** The relation and rules 1–4 of the closure stand as first written (rule 3 only reworded). What a pattern says was changed once, before the first Lean file: the draft did not separate exponent 0 from limit exponents. With the case y = x of `Fst` exponent 0 gets the mark, and only limits have none; for the embeddings this adds h 0 = 0.

## 2. The relation and the closure, proved

All [Lean].
- `fst_iff`, `fst_self`: `Fst x y z` says z = x + ω^(ε+1) for x < y, ω^ε the leading term of y − x, and z = x + 1 for y = x. `mark_iff`: x + ω^ε is `Fst x y ·` for some y iff ε is 0 or a successor.
- `clN_iff`, `clN_tuple`: the finite closed sets are as expected in section 1. In a closed tuple each exponent is first seen above all exponents before it.
- **`clN_hull`: finite sets have finite hulls.**
- **`down_infinite`: with rule 4 from every point in place of o no finite set with 0 and ω is closed.** This was the first test, and it decided the form of rule 4.

## 3. Least copies

I looked for a failure of the kind of `clF_no_least` first, by hand: one needs a condition that bounds a combination of two free choices. Here there is none. A copy is a choice of exponents, one for each class of steps, and each is bounded from below only by the one before: the next exponent if there is a mark, the next limit if not. So the least choice exists, by induction. No computer search was made, since the proof is this argument.

- `nv`: the least exponents ω·a + b; `copyN_least`, `occursN_iff`: the least copy, and where a pattern occurs [Lean].
- One program compares names in all worlds (`enx_uniform`), so all worlds agree. Which patterns occur along α is decidable for each α; the program depends on α below ω^(ω²) (`enx_occ`) [Lean].

## 4. The level

| requirement | state |
|---|---|
| five parts of `Level.Passes` | yes, all α > 0 (`enx_passes`) [Lean] |
| `Few` | yes (`enx_few`) [Lean] |
| `Types`, `Omit` | no [hand] |
| representation | yes (`enx_rep`): the copies are exactly the finite closed sets; two of them have one pattern iff they are isomorphic for `Easier`, `Tight`, `Fst`; every pattern occurs in each α ≥ ω^(ω²) [Lean] |
| embeddings without patterns | yes (`embN_iff`: exactly the maps that take copies to copies). They keep and reflect `Fst` (`embN_fst`) and all that the embeddings of `mrb` keep (`EmbN.toB`, `Inv.ofB`). The description uses powers of ω |
| restriction to finite observations | `ceilingN`, `min_partsN` [Lean], existence only |
| points with names | exactly the points below ω^(ω²) (`enx_names`) [Lean]; for `mrp` those below ω^ω (`mrp_named`) |
| closure justified, fixed beforehand | partly; see section 0 |
| strength bounds, use in a proof, iteration | not treated |

**The conditions of content-test.** The patterns of `enx` contain no maps. By the rule proposed there (constants and relations defined from maps belong to the part without maps) the part without maps is `enx` itself, so `Own` and `News` say nothing about it, as with `mrp`. If one takes `mrp` for comparison, `News` holds along every α > ω^ω: ω^ω has a name in `enx` and none in `mrp` (from `enx_names` and `mrp_named`; not stated as a theorem). In this sense it says more than `mrp`.

## 5. The new ceiling

- `from_leastN`, `from_belowN`: each finite tuple in any α > 0 is the image of a tuple below ω^(ω²) under an embedding. The exponents that occur are renumbered by ω·a + b.
- **`ceilingN`, `ceilingN_level`**: a property of finite tuples that the maps `EmbN` keep and reflect is given by patterns of `enx` with places and occurs below ω^(ω²) if at all; the points of least copies of such a calculus are below ω^(ω²).
- `min_partsN`: its minimal tuples are parts of the least copies of one finite list of patterns, for all worlds.

**The ceilings have a pattern.** The ceiling is set by what the embeddings must keep about the exponents: only their order gives ω^ω; order and successor give ω^(ω²). With "the next limit" (`Nlim`) in addition I expect ω^(ω³), and in general ω^(ω^n), below ω^(ω^ω) [conj]. The reason: a relation of this kind says about exponents what order, movers and quantifiers say about points, so each step repeats the same calculus one level up. This suggests that one should not add one relation after another, but let the calculus run on the exponents themselves.

## 6. Checks

Official build: exit 0. 30 theorems: at most propext, Classical.choice, Quot.sound (`scratch/Ax.lean`). Kernel replay of the five modules, one at a time: exit 0. Library commit 5c72635. No `sorry`, no `native_decide`, no existing module changed.

## 7. Suggested text

ROADMAP.md, each old text occurs once.

1. Old: "Named movers and relations with quantifiers over all points are not covered."
   New: "Named movers and relations with quantifiers over all points are not covered. One such relation, \"the first point that can stay when x goes to y\", gives a level `enx` with the five parts and a representation theorem, names exactly for the points below ω^(ω²), and that number as its ceiling (`enx_passes`, `enx_rep`, `enx_names`, `ceilingN`) [Lean, not audited, N:exponent-next]. It sees which exponents are successors and which are limits, no more; its closure contains choices."

ROADMAP-DETAILS.md, the old text occurs once.

2. Old: "\"the first point that can stay when x goes to y\" is not (`fst_not_inv`) [Lean, not audited; `lanes/main/agents-2026-12-23/closure-fixed/NOTE.md`]."
   New: "\"the first point that can stay when x goes to y\" is not (`fst_not_inv`) [Lean, not audited; `lanes/main/agents-2026-12-23/closure-fixed/NOTE.md`].

   **With this relation one gets beyond ω^ω.** `Fst x y z` says z = x + ω^(ε+1), ω^ε the leading term of y − x (`fst_iff`). The closure `ClN`: the first point o, the closure of `mrp`, for each tight step the point as far from o, and with p the least y for which p is the first point that can stay when o goes to y. Finite sets have finite hulls (`clN_hull`); the last rule from every point in place of o gives infinite sets (`down_infinite`). The level `enx` has the five parts for all α > 0, finitely many kinds, a representation theorem and embeddings that are exactly the maps taking copies to copies: ω^ε ↦ ω^(h ε) with h 0 = 0, h (ε+1) = h ε + 1, limits to limits (`enx_passes`, `enx_few`, `enx_rep`, `embN_iff`). The points with names are exactly those below ω^(ω²) (`enx_names`), and every property of finite tuples that these embeddings keep and reflect occurs below ω^(ω²) if at all (`ceilingN`). \"The next limit exponent\" is not such a property (`nlim_not_inv`). Weak: the marks say only \"successor or 0\" and \"limit\"; the choice of the closure looks towards the calculus; `Types` and `Omit` fail [Lean, not audited; `lanes/main/agents-2026-12-23/exponent-next/NOTE.md`]."
