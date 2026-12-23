# audit-31: decomposed patterns, and the action that moves R₂-pairs

23 December 2026, Claude lane (Opus 5.6). Read: `RoadCrossRootMainMeasExp{Ind,Min,Pow,Press,Low,Agree,Prog,Clo,Comp}` at 23ca662; `Agree`, `Clo`, `Comp` in full, of the others the definitions, the statements and the proofs of the main theorems (`Ind`, `Min`, `Pow` in full for audit 29). `RoadCrossRootMainTrackTwoMove` in full; `RoadCrossRootMainTrackTwo` definitions, statements and the first two proofs (b936995). `RoadCrossRootMainTrackExt*`: since 0e0dd51 only the header of `ExtClass` has changed. No module was changed. Checks: `scratch/Patterns.lean`, `scratch/Pairs.lean`, no errors, the usual three axioms. Grades: [Lean] ("check" if only in `scratch/`), [hand].

## 1. Wrong or misleading

No definition and no theorem is wrong. In order of weight:

1. **The open item of row TRACK A is settled: there is no action that moves the two points of an R₂-pair by different marks** [Lean, check: `one_mark`, `one_mark_moves`]. The note track-a-5 ("neither found nor excluded") and ROADMAP.md still call it open. Statement and limits in section 3.
2. **"Nothing is lost by looking at closed patterns only"** (header of `Clo`) says more than `in_closed`. Not lost: the copies of P are exactly the restrictions of copies of closed patterns that contain P (`copies_iff` [Lean, check]). Lost, or not given: one closed pattern for P. The closed pattern depends on the copy, and P need not have a least copy (`three_no_least`).
3. **"It has no rule on finite diagrams"** (ROADMAP.md, on `towered_action`) reads as a theorem. None is given; that there is none is not shown.
4. **"The four families and this action satisfy the same laws (`five_new`)"** (ROADMAP.md): since the sentence on `towered_action` was put in before it, "this action" points to the wrong one. `five_new` is about `chained`. For `towered` the same follows from `towered_new` and `Least.weaken`.
5. **The sentence on decomposed patterns stands inside the parenthesis of `three_no_least`**, so "but one without sums" has lost its beginning. New text in section 5.
6. Header of `Clo` on `rigid`: "exactly the ones that come from an increasing choice of seeds". `rigid` is one direction (every copy comes from such a choice). The other one is `ext_alk` for σ increasing on all of I, and `alk_ren` for σ increasing on the seeds that occur; the note names only `ext_alk`.

## 2. Decomposed patterns (A)

**Does `in_closed` say "nothing is lost"?** For the set of copies, yes, along every order and with no new numbers j. For computing, `closings_spec` gives more along ω: a finite computable list of closed patterns such that below each copy of P lies the restriction of the least copy of one of them. It does not say that every copy of P is the restriction of a copy of a pattern on the list. So the list is enough for occurrence and for the lowest copies, not for all copies.

**Does `least_names` give the same names along every well-order?** Yes, for every nonempty well-order that carries a copy, finite ones included (`names_all` [Lean, check]). One tuple of names L serves for all; seed k is read as the k-th element of J.

- For finite J the enumeration `en : ℕ → J` has arbitrary values from |J| on. They are not used: the least copy needs fewer than |J| seeds if J carries a copy. For J = Fin (m+1), `First en` forces en k = k for k ≤ m [Lean, check].
- The hypothesis "there is a copy along ω" is no restriction: a copy along any J gives one along ω (`alk_infinite`).
- Whether J carries a copy does depend on J, if J is finite. `occFin_iff` decides it.
- The empty order is not covered by `least_names`, only by `least_full`. The note says so.

**Does `recover_facts` use only facts that a finite pattern can state?** Yes. The proof uses four kinds of facts: x + y = z, x·ω^(ω^j) = y, x = 1, x closed, each a single true fact on at most three points. In terms of patterns: g is a shift iff g sends copies of finite patterns to copies (`recover_patterns` [Lean, check]). All j are needed: `bounded_facts` gives for each N a map that is no shift and keeps all facts with j < N, true and false, also "indecomposable". So the family of all finite patterns recovers the shifts; no single pattern and no bound on j does.

**The others.**

| Theorem | Verdict |
|---|---|
| `Full` as changed in 67d2174 | right; the order is asked for two different points only, a weaker hypothesis than the one read in audit 29 |
| `leastOf_iff` | right: the program answers iff there is a least copy along ω, and then gives it, for any pattern |
| `cmpName_iff` | right, if both patterns have least copies. Without one the program compares with 0, so its answer then means nothing. It compares the points of least copies; it is no rule on the patterns |
| `alk_infinite`, `occ_iff`, `occFin_iff`, `minCop_iff` | right; `alk_infinite` for all j at once and for different θ |
| `rigid`, `closure_least`, `reach` | right; `rigid` needs all j up to the powers that occur, `closure_least` needs that the seeds are an initial segment |
| `order_needed`, `mul_order_needed`, `least_mul` | right; the counterexamples hold along every order |

For the lane `measure-calculus-5`: the definitions can be used as they are. For an instance of `Level`, the names of points should be patterns that satisfy `Full` and occur, or the comparison needs these two tests first (`isFull_iff`, `occ_iff`).

## 3. The action on patterns (B)

**Do both points move?** Yes. `towered_action` states x < s(x), y < s(y), x ≤₂ y and s(x) ≤₂ s(y) for the omission s of 0, with x < y. More holds for every pair a < b with a ≤₂ b (`same_block` [Lean, check]): either both points stay under all moves, or a = (mark k) + ρ and b = (mark k) + σ with 0 < ρ < σ < `block n`. So they move together, by the same mark, and their distance to the mark is kept.

**In what sense is it an action on patterns?** The names are pointed patterns, compared by the ordinal they denote. An arrow is a map on the ordinals below C, and a name with the new ordinal is then chosen. Since both relations are preserved and reflected, a finite set of points goes to a set with the same diagram: on diagrams alone every arrow does nothing. What moves is the place of the points among all ordinals below C, that is, the larger pattern around them. A rule that computes the pointed pattern of the image from that of the point is not given; `chained` has one (`rule_action`).

**`one_mark`: different marks are impossible.** Let the names of a family be read as the ordinals below C, with the laws `Frame`, `Least`, `Clean`, and let the arrows of words keep the relation R₂. If x = (mark i) + ρ lies behind mark i, before the next one, and x ≤₂ y, then y lies behind the same mark, and each word moves both by the same mark.

Proof. Suppose y lies from mark i+1 on. Words that fix i and move larger numbers give points y' ≥₂ x above any given mark. A word that moves i gives, by iteration, points x₀ < x₁ < x₂ < … behind larger and larger marks, each with x_p ≤₂ z for some z as high as wanted, and x_q ≤₁ z for p < q. Then x_p ≤₂ x_q (`R2_respects_R1`: a ≤ b ≤₁ c and a ≤₂ c give a ≤₂ b). This is an infinite chain in the relation R₂ below C, which does not exist (`no_two_omega`).

Limits: `Least` and `Clean` are used, through `classify`. An action without them is not covered. A pair whose lower point stays and whose upper point moves is not excluded in general; for `towered` it does not occur.

**The other names.** `move_iff`, `post_wall`, `block_tip`, `block_chain`, `block_cofinal`: as the note says. In `move_iff` the point 0 must be left out. `every_moves` proves more than its title: the copy is one map on all positive ordinals up to a, not only on a finite set. No single n serves for all a. `extend_map`, `extend_onto`: unchanged since audit 29; that a family over ℕ has an extension at all is still not shown.

## 4. Open after this audit

- Whether `one_mark` holds without `Least` and `Clean`.
- `one_mark` and `one_mark_moves` are only in `scratch/Pairs.lean`. They can go into a module after `RoadCrossRootMainTrackTwoMove`; the proof uses nothing else.

## 5. Proposed text for ROADMAP.md (C)

Stage 3 row, from "no least copy in general" to "[Lean, audit 26]":

> no least copy in general, already for three points (`three_no_least`), but one without sums (`least_without_sums`), and along ω a computable finite list of the minimal copies (`minCopies_iff`) [Lean, audit 26]. Decomposed patterns, in which each point is a sum of points marked as indecomposable whose order is decided, have a unique least copy along every well-order that carries one, with the same names along all nonempty ones, finite ones included, also with the maps x ↦ x·ω^(ω^j) (`least_full`, `least_names`). The least copy, and the comparison of points of least copies, are primitive recursive (`leastOf_iff`, `cmpName_iff`), by a search that is not practical. The copies of any pattern are the restrictions of the copies of the decomposed patterns that contain it (`in_closed`); different copies may need different ones, so this gives no least copy for the pattern itself. With the maps, all infinite orders still carry the same patterns, and occurrence and the list of minimal copies along ω are primitive recursive (`alk_infinite`, `occ_iff`, `minCop_iff`). A map between iterates is a shift iff it keeps the true facts of all finite tuples; no bound on j is enough (`recover_facts`, `bounded_facts`) [Lean, audit 31]

Row TRACK A, open items: delete "an action of words on patterns of resemblance that moves the two points of an R₂-pair by different marks, or a proof that there is none". In the text, in place of "an action that moves an R₂-pair exists ... `towered_action` not audited]":

> an action that moves an R₂-pair exists (`towered_action`): blocks that contain chains of any given finite length in the relation R₂ move along a chain of marks, both points together, and both relations are preserved and reflected; no rule on finite diagrams is given for it [Lean, audit 31]. The two points of a pair cannot move by different marks, for any action on the ordinals below C with least arrows that keeps R₂ and sends only marks to marks (`one_mark`) [Lean, check in audit 31, not in a module]

In the next sentence: "the four families and the action `chained`" in place of "the four families and this action".

The suggested text at the end of the track-a-5 note is right except for its last sentence ("Open: ..."), which falls away. "A family with the support condition is determined by its part over ℕ" should add "if it exists over all orders".
