# Foothills F: least solutions and equal pictures

26 December 2026, Claude (Opus 5.6). Proofs and details: `NOTE.md`. Grades: [Lean], [hand], [computed], [known, source]. "Mine" marks ideas from general knowledge, "project" those that came up here.

**State:** done are 1 to 7 and 5a.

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
| 4 | Equal pictures *for all words* on n points but not on n+1: is there, for every n, a pair of structures with two increasing maps like this? | mine | n = 3 | see NOTE, section 3 | medium, **done: yes, for every n**, [Lean]; with infinite room for n = 3, 7, 11, … [hand] | 12, middle |
| 5 | Which laws between two maps leave only countably many pictures? | mine | f² = g² with f ≠ g | see NOTE, section 4 | medium, **done for fᵃ = gᵇ**: only f² = g² does [hand] | 12, middle |
| 5a | Conjecture: a law leaves countably many sets of pictures exactly if its group has finitely many one-sided orders | 4.1, 4.2 | f∘g = g∘g | **decided**, NOTE 5: false as stated [Lean], true for weighted laws with nothing to cancel, with a full list [hand] | medium, **done** | 12, middle |
| 5c | *New.* Laws without positive weights, such as g∘f = f²∘g: which have structures at all, and is there one with countably many sets of pictures? | NOTE 5 | the laws with words of length at most 4 | would complete the list for one law | medium | far |
| 5d | *New.* Three maps, or several laws: which groups of Tararin's kind occur with x < f(x) for all maps? The recurrence of NOTE 5 becomes a module over a polynomial ring | NOTE 5 | the groups with a∘b = b∘a⁻ᵐ, m ≥ 2: no positive law with two maps was found by hand | a list of rigid systems of laws | large | middle |
| 5b | *New.* Laws in infinitely many instances: maps closed under an operation a·b with a∘b = (a·b)∘a. Which weak forms of this fix the translation numbers of words against each other? General maps only | 4.2 and the brief | two generators, the law for words of length ≤ 2 | would show which instances carry the rigidity. **Close to the summit; only for the user to open** | large | 12, near |
| 6 | Commuting maps with rational translation number: what determines the pictures besides it? | mine | 4.1 carried over | a closed set of finite words, countably many; so all commuting pairs are described, NOTE 6 | small, **done** [hand] | far |
| 7 | Structures in which a least increasing endomorphism above given values exists although the relations are not closed under minima: an exact condition? | mine | trees coded into a structure | for finite copies yes, on single tuples of single relations [Lean]; for whole maps none that is arithmetical [hand]; medians are enough [Lean]. NOTE 7 | medium, **done** | 11, far |
| 7a | *New.* The same with finitely many relations, or with order type ω | NOTE 7.3 | code the labels by finite patterns between the points | only sharpens 7 | medium | far |
| 7b | *New.* Only relations with two places: is there a k such that bounds at k places decide for whole maps? | NOTE 7.4 | k = 2, structures of type ω | yes: a test on few places. No: the number of places of the relations does not matter for whole maps | medium | far |
| 8 | Same pictures with one alternation: "there are points such that no further point …". For one map, is this still a finite word of data? Full first-order theories are not: the block widths can code any nondecreasing sequence | mine | ω with x ↦ x+1 against ω+ω with the same map on both parts | yes: a second rung above pictures that is still tame | medium | far |
| 9 | Rules of choice: a solver takes the first *map* of a list that fits, not the least *value*. For which lists of increasing maps is the first fitting map also the least at all points? | project | two maps that cross | general, but close to row 40; **not taken** | – | 40, near |

**Order of work.** First round: 1, 2, 3. Second: 4, 5. Third: 5a, 6. Fourth: 7. Next: 8, then 7b, then 5c.

**Dead ends**
* *Fewness from other closure operations.* Sets closed under the median ("two of three") have no bound either: n independent conditions "xᵢ ≥ 1 or yᵢ ≥ 1" have 2ⁿ minimal solutions.
* *"Some map of the family sends x to y" as a condition with x variable.* It is not closed under minima even for the family of all increasing maps of ω: from (5,6) ↦ (5,6) and (1,6) ↦ (11,16) one would need (1,6) ↦ (5,6). With x fixed it depends only on whether the family is closed under minima on finite sets.
