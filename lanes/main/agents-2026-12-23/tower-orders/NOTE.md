# tower-orders: the tower rule over all linear orders, and a program that finds the diagram of a name

23 December 2026. Modules `RoadCrossRootMainTrackTor{Find,Value,Locate,Names,Family}.lean`, namespace `MainTrack.Twr`. Everything below is [Lean] unless marked. 99 theorems, axioms at most propext, Classical.choice, Quot.sound. "Diagram", "piece" and "end chain" as in `tower-rule/NOTE.md`; n is the number that fixes the length of the chains.

## What is weak or missing

- **No step towards one construction.** See the last section.
- **The marks of the family over all orders are the critical names over X, not the points of X.** They are put in by definition (`towerOrd`), as in `chainOrd`. With the points of X as parameters (`Pointed n X`) there are order, relations, relabellings and supports, but no words and no marks in the sense of the laws. The points of ℕ cannot simply be taken as the marks there: every support has at most one point, while the support of mark 3 is {0, 1, 2} (`supp_three` in `Extra.lean`) [hand].
- **Two laws fail**: "each name becomes a mark" (`towerOrd_not_laws`), for every n; and the law that was proposed in its place, "each relabelling is the least increasing map with its values on the names that become marks" (`towerOrd_least_fails`). Over ℕ the second one holds for `towered` (`towered_new`).
- **Well-orders:** whether the names over every well-order are well-ordered is the same question as for the critical names (`towerOrd_dilator`). It is not answered. With the points of a well-order X as parameters the names are well-ordered (`Site.wf`), without hypothesis.
- **The names over X are only those of the diagrams**: below the end of the marks, and the n+2 points of the end chain. Other names above the marks do not occur.
- **The comparison in `locate` is slow and has no computed bound.** It goes through natural numbers until one codes an amalgamation of the two patterns. It ends, since an amalgamation exists; the number of steps is at most the code of any amalgamation (`leastCode_le` in the library), and no bound in terms of the pattern is known here. It was not run. It is needed only to decide *whether* the name moves. If the name is known to move, nothing is searched.
- `Primrec` or `Computable` is not proved for the new programs; they are Lean functions without `noncomputable`.

## 1. The family over all linear orders

With parameters from any linear order X (`TorNames`):

- `Pointed n X`: a diagram over X with one of its points; `Pointed.site` its value: a low ordinal, or (x, ρ) with x in X and ρ < `block n`, or a point of the end chain.
- **`common`**: finitely many names over X are the names of points of one diagram D on a finite set S of marks, and there equality, order, R₁ and R₂ of the names are those of the finite pattern `pict D S`. So order and relations are read from diagrams.
- `site_map`, `Site.map_lt`, `Site.one_map`, `Site.two_map`: an order embedding acts by the rule and preserves and reflects order, R₁ and R₂. `site_supp`: two embeddings agree on a name iff they agree on its support, which has at most one point. `site_whole`: a name whose support lies in the range of an embedding comes from there.
- `Site.wf`: X well-ordered ⇒ the names over X are well-ordered.
- **Over ℕ** (`ord_onto`, `ord_rel`, `ord_map`): the names are exactly the ordinals below the end of the marks (a < `post n k` for some k) and the n+2 ordinals of the end chain, with their order, R₁ and R₂; the rule is `shove`.

With the critical names over X as parameters (`TorFamily`), for every n and under total F (`H : Leveled`):

| Law of `OrdLaws` | |
|---|---|
| equality, order, relabellings (identity, composition, order), supports, product, order of the marks, omissions and words on marks, words respect equality, repeated witness | hold (`towerOrd_frame`) |
| each name becomes a mark over a larger order | fails (`towerOrd_not_laws`); exactly the marks do (`towerOrd_reached`) |
| support condition of a predilator (`Whole`) | holds (`towerOrd_whole`) |
| least relabellings (`OrdLeast`) | fails (`towerOrd_least_fails`) |

- `towerOrd_keeps`: all relabellings and all words preserve and reflect R₁ and R₂. `towerOrd_pair_moves`: for n > 0 there is a pair a < b in the relation R₂ over ℕ, and the omission of 0 moves both.
- `towerOrd_critical`: the critical names embed as the marks. `towerOrd_wf`: the names over X are well-ordered iff the critical names over X are.
- `towered_into`: a map from the names of `towered n H` into the names over ℕ of `towerOrd n H`. For names below the end of the marks it preserves and reflects equality, order, R₁ and R₂, and respects omissions and words; marks go to marks. Whether it reaches all names below the end is not studied.

## 2. The program

- `extract n c`, c a finite pattern as data: e is the first point that ends a chain of n+2 points in the relation R₂; v is the first point ≤₁ e that is ≤₂ a later point. The marks are the points u < v with u ≤₁ e. `low` is the part before the first mark, the blocks are the parts between the marks, the last one ends before v. No search.
- **`extract_correct`**: let g be the least copy of c, and let g(p) lie in the block of a mark. Then `extract n c` is a plan C that passes the test, and its point number p has the value g(p). The number of the point does not change, and C does not depend on p.
- `locate n p`, p a pointed pattern: `extract`, then the comparison program `PointedPattern.compare` of the library between the name of p and the name of the point in the plan.
- **`locate_iff`**: `locate n p` gives a result iff some strictly increasing h : ℕ → ℕ moves the name of p, iff the omission of 0 moves it. So this is decided. `locate_some`: the result (C, i) has the same name as p. `locate_moved`: if the name moves, the result is `extract n` of the pattern, with the same point.
- `act_on_names`: h : ℕ ↪o ℕ sends the marks of C below l. Then `Plan.run` and `Plan.place` give a pointed pattern whose name is `shove n h` of the name of p.
- Two examples of `extract` by `decide` (n = 0 and n = 1, two marks).

Why it works: a point ≤₁ e goes to a mark or above all marks, since g(e) ≥ `tip n`. A mark is not ≤₂ a later point, so v lies above all marks. If the first point ≤₁ e goes to a mark, then the diagram gives a covering of the points before v, and g gives one of the diagram; both are least.

## 3. What this gives towards one construction for the four families

Gives: patterns of resemblance and critical names occur in one family over all linear orders, with finite supports, the support condition, R₁ and R₂ and pairs in R₂ that move. The rule is finite, and it uses only an order embedding.

Does not give:

- The two parts stand side by side. The name (x, ρ) is a critical name x and an ordinal ρ below `block n`; the arrows change x and never ρ. Any functor on linear orders could stand in place of the critical names [hand].
- Only the marks become marks, so no pattern point is described by words, omissions or critical points. The uniqueness theorem for families with all laws (`ordLaws_iff`) does not apply.
- Words enter only through their action on the marks. Tables and ultrafilters do not enter at all.
- So the question of TRACK A is where it was.

## 4. Kernel replay

`leanchecker` on the four modules `TrackTwr*` and the five modules `TrackTor*`: all nine exit 0 (`scratch/replay-summary.log`), one after the other, peak 6.5 GB.

## Suggested text (not entered)

ROADMAP, row TRACK A, after the sentence on the tower rule, in place of "the program starts from a diagram, not from an arbitrary name":
> a program decides whether the name of a pointed pattern moves and finds its diagram (`locate_iff`; the diagram is cut out without search, the decision uses the library's comparison of names, which searches without a computed bound); over all linear orders the rule gives a family with the critical names as marks (`towerOrd`): all laws hold except that every name becomes a mark, the support condition holds, the law of least relabellings fails (`towerOrd_frame`, `towerOrd_whole`, `towerOrd_least_fails`); patterns and critical names stand side by side in it, so this is no link and no construction [Lean, tower-orders, not audited]

The page `lanes/main/track-a/EXPOSITION.md` is brought up to date (section 5: actions 3 and 4, a paragraph on all linear orders; section 6). Name check: 104 names, `scratch/page/Names.lean`, axioms at most the three.
