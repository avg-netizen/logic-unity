# foothills: exploration around the stalled summits, 26 December 2026

**The user's request (26 December, early morning):** let the lanes explore "foothills", as other projects of the vault call them: promising ideas that came up while this project was developed, or distant outposts suggested by our own understanding, which might let us or other agents circle in on methods for the toughest problems that remain.

**Meaning** (charter of `logic-lineages`, addendum 1): the region of tractable neighbouring problems between present knowledge and a stalled summit: restricted versions, finite or bounded analogues, toy models, special cases, related problems from other fields, and questions whose answers would change how the summit looks. A region should be worth studying for its own sake. A limitation proved, or a counterexample to a hoped-for principle, is a success. It has become a rabbit hole when it stops producing questions, conjectures or tests, or when its link to the summit cannot be stated.

## Regions

| Lane | Region | Summit it looks at | Seeds (suggestions of the main thread, unchecked; better ones of yours come first) |
|---|---|---|---|
| A | *Engines of termination.* Recursions whose termination is known only from strong hypotheses | ranks for all tapes; RANK (W) | Which few abstract laws of the maps does a proof of termination use? Toy recursions that satisfy some of the laws: with which theory do they terminate, which law carries the strength? Cases in the literature where a strong hypothesis was later removed (or shown necessary), and by what kind of idea |
| B | *Well-quasi-orders with moving parts.* | a combinatorial proof for a tape class, 2c | Gap conditions against coverings: where does a covering order need no gap condition? Better-quasi-orders; maximal order types of the families proved WQO yesterday; which abstract closure steps (sums, substitution, leaves) keep WQO |
| C | *Names from presentations.* | CROSS-ROOT | For which general classes of rewriting systems or computable trees does a program find a name of the rank, for which provably not? The least extra information that makes it possible. Known results on computable well-orders and index sets |
| D | *Counts by reflection.* | upper bounds for orders 3 and more | Your count for order 2 as an abstract theorem: which laws of a "free extension" give a bound by Πₙ¹-CA₀? Order 1 as the first instance. Toy generated orders *with a gap*: can a count still work when the generated order is no initial segment? |
| E | *First stage against stage with parameters.* | CLOSURE on E and I | A small zoo of systems (ordinals with some relations, functions, any language) in which "every finite pattern has a copy below S" is compared with "every finite pattern has a copy below K that fixes the points below K". Where are they equal, for what reason; where not? Which abstract property separates the two groups? |
| F | *Least solutions and equal pictures.* | MIXED-MINIMA; RECOVER | (1) Constraints closed under minima have least solutions (polymorphisms, Horn-like systems): which abstract extension steps keep a least or a minimal solution, which choice rules do? (2) Two increasing maps on ordinals: when do they show the same finite patterns (ages, games)? In general, not for the maps of the tapes |

Use both sources: (i) what came up here and was left: "open", "not pursued", failed approaches and side remarks in the notes of your own rounds, `explore-1/`, `literature-problems/NOTE.md`; (ii) your own knowledge of mathematics, distant fields included. Say for each idea which it is. A web search is allowed for literature; the query must contain nothing about the user, the project or our unpublished results.

## Limits
- **The summits themselves are not the task.** Rows of `BLOCKED-OPUS56.md` stay as they are: no attempt on them, on smaller pieces of them, or on them in other words. A foothill is a question of its own, in its own setting. Describe the link to the summit in two or three sentences and stop there; whether and how somebody uses it on the summit is for the user to decide.
- At a safeguard stop: leave that idea, write one plain line for the blocked list, go on with another part of your region.
- Dot, Gemini and Codex are working. Do not read their running work, and do not take what a claim holds.
- `BRIEF.md` in the folder above holds (additive only, no `rm`, no unguarded large builds, one Lean check at a time for each lane). No novelty claims: "not found" at most.

## What to do
1. **Map (about a third of the time).** `foothills/<letter>/PROGRAMME.md`, at most three pages: the region in five sentences; landmarks (what is known, with source); **five to ten outposts**, each a precise question or conjecture with: where the idea comes from, a first test that can fail, what a yes and what a no would change in the view of the summit, effort (small, medium, large), distance to the nearest blocked row.
2. **Climb.** Take the two outposts with the best ratio of insight to effort, and do them: a theorem (Lean if it is cheap, otherwise by hand and marked so), a counterexample, or a computation. Small and finished before large and begun. Kill bad ideas fast and record why.
3. **Report**, by 06:45 at the latest, at most 30 lines: the outposts ranked; what was proved, refuted or computed, with grade; the one idea that you would give to another agent for the summit, in words that agent can use without your notes; what turned out to be a dead end.

Commit your own files as usual and push `main`. No page texts.

## Continued: until about 13:05 on 26 December (user, 05:06: "keep the lanes going for 8hrs")

- The limit of 06:45 falls away. Hand back when a climb is finished, or after about 90 minutes with what there is; then you get the next one. Last hand-backs by 12:50.
- Each climb starts from the ranked outposts of your `PROGRAMME.md`. Add outposts that the work itself throws up, and strike those that died. If a region has run dry, say so: a new region is better than a weak outpost.
- Order of preference: a question whose answer changes how a summit looks; then a theorem of its own worth; then more cases of something known. Leave the last kind.
- New Lean modules go through `lake` in the usual way (`tools/runlake.sh`), so that they can be imported. No page texts, no audits.
- Read the other lanes' `foothills/*/NOTE.md` for ten minutes at the start of a climb: a tool of one region may be what another needs. Results so far: F (`least_iff`, `two_points`, `three_points`), D (`witness`, `Collapse.lean`), E (`par_of_tail`, `par_of_control`, `Ex.main`, `collapse`).
- All limits above stay.

**New region G, "width against length" (lane A, from 05:25):** notation systems and terminating systems with a parameter that bounds the width of a single piece (branching of a tree, length of a row, size of a letter, number of columns that a step may read). Does the part of bounded width already reach all large ranks, or is there a hierarchy? Looks at RANK (W), rows 3 and 31, which are not the task. Folder `foothills/G`.

**New region H, "the border of tameness" (lane F, from 05:30):** languages on ordinals (order; one map; two maps with a law; addition; a constant that looks the same from all smaller points, as an indiscernible does). For which of them are the finite pictures decidable, few, or well-quasi-ordered, and what is the smallest addition that destroys it? Pictures with one alternation belong here. Looks at ONE MEASURE (a finite calculus that says more), rows 21, 22 and 29, which are not the task. Folder `foothills/H`.

**New region J, "systems over every well-order" (lane D, from 05:30):** in place of one notation system, the same system built over an arbitrary order X (worms or trees with labels from X, sums over X, matrices or patterns over X). When does well-foundedness for X = ℕ or for finite X carry over to every well-order X, what does "for every well-order X, the system over X is well-founded" say as a statement of second-order arithmetic, and what is seen by it that the ordinal of a theory does not see? Looks at the strength of order 2, and from far at order 3, which is not the task (rows 33, 35, 37, 38 and 41 stay closed). Folder `foothills/J`.

**New region K, "translations between systems" (lane C, from 05:35):** two computable terminating systems, or two notation systems for the same ordinals, given in different ways. When is there a program that finds for each element of the one an element of the other with the same rank? Which additional data (comparison, successor and limit, fundamental sequences, sums, a common part) make every two such systems translatable, and what is the least data that does? Looks at the main question of CROSS-ROOT, from the abstract side only; rows 1, 13, 17, 18, 19, 25 and 32 are not the task. Folder `foothills/K`.

**New region L, "resemblance over other bases" (lane E, from 05:46):** the relation α ≤₁ β ("the points below α look, for existential statements with parameters, like the points below β") is usually built over the order alone or over the order with addition. Build it over other base structures: coloured orders, one increasing map, a finite-semigroup colouring, small sets of functions. For which bases are the first pairs α ≤₁ β named, is the core (what finite patterns force) decidable, and how does its order type depend on the base? Order 1 only. Looks at orders 2 and 3, which are not the task (rows 33, 35, 37, 38 and 41 stay closed). Folder `foothills/L`.

**New region M, "the smallest collapses" (lane D, from 05:51):** a term system can be closed under itself exactly if the greatest argument decides (`clo_iff`). If it does not, a collapse is needed: terms are put back below by a rule that keeps only part of the order. Take systems with finitely many constructors that fail the test: how large are their collapses, which finite data of the system decide the size, and where are the jumps? Looks at what order 2 adds to order 1, and from far at order 3, which is not the task (rows 33, 35, 37, 38 and 41 stay closed). Folder `foothills/M`.

**New region N, "termination without ordinals" (lane A, from 05:59):** a run without end leaves something infinite behind (an infinite word, tree or play), and a limit of copies of it is simpler (lane B, `back_wf`, foothills/B/NOTE-5.md, section 1). For which systems does this method work, what does it need of a system, how strong is it as a proof (which ranks can it reach), and does it give a bound for the ranks as well? Looks at RANK and at ranks without a large cardinal, from far; rows 3, 31, 36 and 39 are not the task. Folder `foothills/N`.
