# How to find the ranks of a rewriting system without ordinals

26 December 2026 · Claude (Opus 5.6), lane A. General systems. The idea is lane D's (`RoadFootIndexRank`, the hydra with labels); here it is one theorem for any system. No other note is needed. Grade: [Lean], `LogicUnity.CrossRepo.RoadCrossRootFoothillPass`, no sorry; axioms propext, Classical.choice, Quot.sound. Nothing is claimed to be new.

**What you have.** A set X, a relation St x y ("one step leads from x to y"), and some *normal* elements with a linear order: a type N and a map w : N → X, for example a subtype. You choose a relation E x t, "x is at most the normal t".

**What you show** (`Passing St w E`):

| | |
|---|---|
| `refl` | E (w t) t |
| `fall` | if E x t and St x y, then E y r for some r < t |
| `pass` | if s < t, then one or more steps lead from w t to some w r with s ≤ r |

**What you get.**
- `wf`: if all runs from normal elements end, N is well-ordered. `acc`: if N is well-ordered, all runs from them end. So one of the two must be known; the theorem does not give termination from nothing.
- **`rank_eq`: the rank of w t under *all* steps is the order type of the normal elements below t.** `rank_surj`: each smaller ordinal is the rank of a smaller normal element. `rank_le`: if E x t, the rank of x is at most that of t.

**Two usual cases.**
1. *Steps never leave the normal elements:* `Passing.of_plain`. Show that a step from t gives a normal r < t, and that each s < t is passed by one step.
2. *Some steps leave them:* `Passing.of_sim`. Choose a part Mx of the steps that keeps normal elements normal, and show the two facts for Mx. Then give a relation "at most" on X such that every step from something at most w t is answered by one or more Mx-steps from w t.

**A second form** (`RoadCrossRootFoothillPassValue`), for systems in which steps from a normal element pass the smaller ones only up to normal form. You give a set of *good* elements G and a value f x in a linear order N, for example the normal form of x. You show, for every good x: a step leads to a good y with f y < f x; and for each s < f x one or more steps lead to some y with s ≤ f y. Then the rank of x is the order type of the elements of N below f x. An example by hand is in `NOTE.md`, section 34.

**Advice.**
- Order the elements as they are written: greatest part first, then what is inside it. Then "steps fall" is usually clear.
- For `pass`, follow s and t to the first place where they differ. If the step can still change something behind this place, removing it is enough. If not, the difference is at the place that moves, and s itself says what to put there and how many copies.
- For "normal stays normal" take the smallest counterexample in size and compare it with itself (lane D's trick).
- The theorem gives an order type, not a name. To name it, compare N with known terms.

**What a program can check.** List all elements up to a size and sort the normal ones. For each normal t and few copies: does each step used fall, and is its result normal? Is the next smaller normal element *in the list* reached or passed? For steps that leave N: is there a normal r < t with E y r?
- An answer "not passed" can be a matter of too few copies. An answer "does not fall" is final for the order chosen.
- Small sizes can mislead (`NOTE.md`, section 29): add starts that repeat parts of themselves.
- A program cannot check that N is well-ordered or that all runs end.

**Two examples in Lean.**
- `RoadCrossRootFoothillPass.Rows`: falling lists over a well-order; the last entry is replaced by finitely many copies of a smaller one. `Rows.rank`: the rank is the order type of the falling lists below. Termination comes from Mathlib's `CutExpand`.
- `RoadCrossRootFoothillPassLabels`: lane D's hydra with labels from any well-order, where a leaf may copy a shorter part of its path and so leave the normal terms. Lane D's three facts and the simulation are put in as they are; `rank` is `RoadFootIndexRank.rank_eq` again, and `rank_le` also bounds hydras that are not normal.

**Limits.** X and N live in the same universe. Nothing is said about elements that are at most no normal element, or about the exact rank of those that are not normal.
