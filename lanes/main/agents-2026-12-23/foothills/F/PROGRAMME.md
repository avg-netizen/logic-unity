# Foothills F: least solutions and equal pictures

26 December 2026, Claude (Opus 5.6). Proofs and details: `NOTE.md`. Grades: [Lean], [hand], [computed], [known, source]. "Mine" marks ideas from general knowledge, "project" those that came up here.

**The region.** Two questions about ordered sets, without tapes. (1) A system of conditions on finitely many ordinals has solutions; when is there a least one, coordinate by coordinate, and which ways of extending the system keep it? (2) Given one or more increasing maps of an ordinal into itself; which finite pictures (order of the points, and which map sends which point to which) occur, and when do two such structures show the same ones? Both are worth having alone: (1) is the ordered side of constraint satisfaction, (2) asks how much of a dynamical system on a well-order finite pieces can see.

**Landmarks**
* Relations closed under coordinatewise maxima give tractable systems (Jeavons and Cooper, *Tractable constraints on ordered domains*, 1995) [known, title and statement seen in secondary sources]. The mirror image is closure under minima.
* A box in ωⁿ, or in any power of an ordinal, holds only finitely many minimal solutions (Dickson, Higman) [known].
* Words over a well-quasi-order are well-quasi-ordered (Higman); downward closed sets of a countable one are countably many [known].
* Commuting increasing maps have a translation number (Hölder, Poincaré) [known]. No source was found that classifies finite pictures of increasing maps on ordinals; one short search only.

## Outposts, best first

| # | Question | From | First test that can fail | What yes and no change | Effort | Nearest blocked row |
|---|---|---|---|---|---|---|
| 1 | **Does "at most k minimal solutions" survive the usual extension steps, as "a least solution" does?** | mine | two sets with at most 2 minimal elements in every box, whose intersection has many | yes: minimality could be carried along step by step with a bound. No: only leastness, that is closure under minima, can be carried | small, **done: no**, [Lean] | 11, far |
| 2 | **Two commuting increasing maps: how many different pictures? Do equal pictures on two points say anything about three?** | mine | maps x+1 and x+θ on {n+mθ} | see NOTE, section 2 | small, **done**, [Lean] and [hand] | 24, middle |
| 3 | **One increasing map on an ordinal: which pictures occur?** | project (one word is always the same) | compare a predicted list with small examples | yes, a full list: one-word results need nothing about the maps | small, **done**, [hand], [computed] | 24, middle |
| 4 | Equal pictures *for all words* on n points but not on n+1: is there, for every n, a pair of structures with two increasing maps like this? (n = 2: yes, from 2. If only the letters f, g may be used, no fixed number of points is enough, NOTE 2.3) | mine | n = 3; commuting maps cannot do it, three points decide them | yes: no fixed number of points is enough in general, and a reduction to few points must use laws. No: a bound for all maps | medium | 12, middle |
| 5 | Which laws between two maps leave only countably many pictures? "f and g commute" does not, nor does g∘f = f²∘g (NOTE, 2.4). Is there a law, apart from g being a power of f or the like, that does? | mine | f² = g² with f ≠ g | yes: a model for the way in which laws alone make pictures equal. No: laws alone never do, and more must come from the structure | medium | 12, middle |
| 6 | Commuting maps with rational translation number n/m: which extra data determine the pictures besides n/m? Conjecture: countably many pictures for each n/m | mine | n/m = 1: pairs f ≤ g on ω² that stay within one step of each other | yes: with 2, a complete list for commuting pairs | medium | far |
| 7 | Structures in which the least increasing endomorphism above given values exists although the relations are not closed under minima. Closure is sufficient (`least_endo` [Lean]); what is necessary? | mine | all structures with one binary relation on 5 points | a necessary and sufficient condition would say from the relations alone when "least copy" makes sense | medium | 11, far |
| 8 | Same pictures with one alternation: "there are points such that no further point …". For one map, is this still a finite word of data? Full first-order theories are not: the block widths can code any nondecreasing sequence | mine | ω with x ↦ x+1 against ω+ω with the same map on both parts | yes: a second rung above pictures that is still tame | medium | far |
| 9 | Rules of choice: a solver takes the first *map* of a list that fits, not the least *value*. For which lists of increasing maps is the first fitting map also the least at all points? | project | two maps that cross | general, but close to row 40; **not taken** | – | 40, near |

**Order of work.** 1 and 2 were chosen as the best; 3 was needed to make sense of 2 and was short. Next for somebody else: 4, then 5.

**Dead ends**
* *Fewness from other closure operations.* Sets closed under the median ("two of three") have no bound either: n independent conditions "xᵢ ≥ 1 or yᵢ ≥ 1" have 2ⁿ minimal solutions.
* *"Some map of the family sends x to y" as a condition with x variable.* It is not closed under minima even for the family of all increasing maps of ω: from (5,6) ↦ (5,6) and (1,6) ↦ (11,16) one would need (1,6) ↦ (5,6). With x fixed it depends only on whether the family is closed under minima on finite sets.
