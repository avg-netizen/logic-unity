# Foothills B, second round: decidable reachability; coverings and the core at order 1

Lane B, 26 December 2026. No safeguard stop. No tapes were tested, no blocked row touched. Outposts 3 and 4 (order 1 only) of `PROGRAMME.md`.

## Verdict

1. **Reachability is decidable exactly if a small result cannot hide a large choice** (`decidable_iff_bound`). For the natural systems it is decidable for one of four reasons: the choice stays visible, the calls are cofinal in a decidable linear order, the state changes at one end only, or copies can only multiply.
2. **A broad class where undecidability is ruled out:** all computable systems of words whose steps change the end only ("stack systems"), with the bound |y| + 1 on the first choice. The worms are one.
3. **Natural systems with undecidable reachability exist** as soon as a free choice is followed by a computation that wipes it out.
4. **Order 1: yes.** The maximal type of the coverings is the order type of the core, both ε₀. In general the core is never larger.

## Part 1. The criterion

A state x has the calls s(x, n), n ∈ ℕ; s is computable and all runs end. "Reached" means: in one or more steps.

| Theorem (`RoadFootReach`) | Statement | Grade |
|---|---|---|
| **`decidable_iff_bound`** | reachability is decidable iff there is a computable b such that, whenever y is reached from x, this can be done with a first choice n ≤ b(x, y) | [Lean] |
| `reach_iff_lt` | the states are linearly ordered, steps go down, and the calls of x come above each y < x: then "reached" is "smaller" | [Lean] |
| `linear_of_nested` | each call s(x, n+1) reaches s(x, n): then the states below x are linearly ordered by reachability | [Lean] |
| **`rank_bij`** | in this case the states below x, in this order, have exactly the rank of x as order type | [Lean] |
| **`Stack.bound`, `Stack.decidable`** | stack systems: b(x, y) = \|y\| + 1, so reachability is decidable | [Lean] |
| `Stack.nested` | stack systems are nested | [Lean] |
| `worm_stack` | the worm game is a stack system | [Lean] |

Axioms propext, Classical.choice, Quot.sound.

**Stack system:** a step from the word w keeps all of w but the last letter; the calls prolong each other as n grows; and they either do not depend on n or become long. Nothing else is asked: what is appended may be any computable function of the whole word.
*Proof of the bound.* A step takes at most the last letter away. So a run that loses a beginning p of the word stands at exactly p at some time. If n is larger than |y| + 1, then s(x, |y|+1) is a beginning of s(x, n) and is longer than y. The run to y passes through it, so one could have called it at once.

**Consequence for stack systems whose runs end:** below each state x, reachability is a computable well-order of type rank(x) (`linear_of_nested`, `rank_bij`, `Stack.decidable`). By `linear_of_decidable_reach` (first round, by a coding of words) there is also one computable well-order for all states. This is a *presentation* of the rank as a computable order; a name in a given notation is a different thing (region C).

**Nested alone is not enough.** The systems of `no_enumerable_cert` and `wqo_not_linear` are nested: the calls are 0, …, 0, y, y, … . The choice there is long, and the result y does not show it. What is missing is "late calls are long".

## Part 2. The natural systems

| System | Reachability | Reason |
|---|---|---|
| Any system with finitely many calls per state, given as a list (Hydra with a fixed number of copies) | decidable | finite tree of runs |
| Goodstein, also with any new base b′ > b at each step | decidable | the base is part of the state and only grows: no choice above the last base |
| Fundamental sequences of a decidable notation system, free n | decidable, equal to < | cofinal calls |
| Hydra, trees without order, any head, free number of copies | decidable, equal to < of the ordinals below ε₀ | trees and ordinals correspond one to one, steps go down, and among the steps are the usual fundamental sequences |
| Worms, free n | decidable, bound \|y\| + 1 | changes at the end only |
| **Hydra, ordered trees, any head, any labels that stay, free number m ≥ 1 of copies** | decidable, m ≤ max(1, \|y\|) is enough | copies can only multiply, see below |
| Terms over 0, S, +, · and a comparison, with a constant "any number" | **undecidable** | below |
| Two counters and a freely chosen clock | **undecidable** | below |

The rows on Goodstein, Hydra and fundamental sequences are [hand]; the worms and the tools are [Lean].

**The ordered Hydra [hand; computed for small cases].** Rules: a leaf at the root falls away; p(X leaf Y) becomes m copies of p(XY) side by side, m ≥ 1. Here there is no linear order: many heads are active, and different ordered trees have the same ordinal.
*Claim:* if y is reached from x, then with all m ≤ max(1, |y|). *Proof,* by induction on the size of x.
- Trees next to each other do not influence each other. So let x = p(X).
- With m = 1 each subtree can be removed at no cost.
- Let y = p(X₁) … p(X_k). For k ≤ 1 only X has to be treated. Let k ≥ 2, and take the first time at which p is doubled, with X″ inside p. Every later tree p(X_i) comes from one of these copies, so X_i is reached from X″. So one may make all k ≤ |y| copies at this time and never double p again.
- It remains to reach a suitable X″ from X, after a leaf of X fell away. One tree q(Z) of X must be turned into this leaf; the best way is to double q once, use up one copy as the leaf, and keep c copies of q(Z″), where Z″ comes from Z in the same way. All other trees of X stay as they are. To reach X_i one needs at most |X_i| of the c copies, and |X_i| ≤ |y| − 2. So c + 1 ≤ |y| is enough on each level. ∎

*Program* (`scratch/hydra_reach.py`): all x with at most 5 points, y with at most 3 (and 4 with 4), states up to 10 points, 878 pairs; the greatest m needed was |y| for |y| = 1, …, 4, so the bound is sharp there. If the rule asks for m ≥ 2, nothing can be removed for free, and the proof does not apply.

**The undecidable ones [hand].**
- *Terms.* "Any number" goes to a numeral n of the player's choice; all else is computed by the usual rules, which end. From the term "is p(?, …, ?) = q(?, …, ?)" the answer "yes" is reached iff the equation has a solution in ℕ. That is undecidable by the theorem of Matiyasevich, Robinson, Davis and Putnam [memory]. With + but without · it is decidable (Presburger).
- *Machines.* Choose n, then let a two-counter machine run while n goes down by one with each step; at the halting state all is wiped out. All runs end, the ranks are little above ω, and "halt" is reached iff the machine halts (Minsky).

**The feature.** In the Hydra the many copies can only become more or fewer; in the machine they work together: each of the n units moves the *same* common state, and in the end no trace of n is left. For the Hydra one large doubling does the work of all later ones. So the question to put to a given system is: *can many copies made by one choice change one common part, and then vanish?* If not, look for a bound of the kind |y| + 1. If yes, expect undecidability.

## Part 3. Coverings and the core at order 1

Patterns of order 1 without addition and without labels are finite ordered forests for ≤₁. Each occurs in the ordinals, and has a least copy, in which every point is as small as possible (Carlson) [source, from memory]. Let ℓ(F) be the last point of the least copy of F, and let the *core* be the set of all points of least copies. Each of them is ℓ of the pattern cut off after it.

**Theorem [hand].** The order type of the core and the maximal order type of the coverings are both ε₀.

1. **Core ≤ coverings.** For each β in the core choose F_β with ℓ(F_β) = β. If F_β is covered by F_γ, then the least copy of F_γ contains a covering copy of F_β, and least copies are least among these [memory: Carlson], so β ≤ γ. By `ext_of_map` some linear extension has at least the type of the core. *This step works for every order at which least copies exist and are least among covering copies.*
2. **Coverings ≤ ε₀:** first round, part 2, with k = 1 [hand].
3. **ε₀ ≤ core.** Let h be the last point of F. If h is a root, leave it out. If not, let p be the point just below it, and F = A p(Z h). In a copy of F we have p ≤₁ h, and p with Z lies below h. So below p there are n copies of p(Z), one after the other, above A and with the same relations to A. So A p(Z)ⁿ has a copy whose last point is smaller than h, and ℓ(A p(Z)ⁿ) < ℓ(F). These are the moves of the Hydra in which only the last head is cut. Therefore ℓ(F) has at least as many core points below it as the rank of F in this game, and these ranks are cofinal in ε₀ [memory: Kirby and Paris]. ∎

**What it says.** Two very different things, how long bad sequences of coverings can be and how far least copies reach, have the same measure. The game "cut the last head" is what connects them: a move of the game is one use of ≤₁. The inequality in 1 is general; equality needs such a game that exhausts the core. As agreed I stop at order 1.

## Dead ends

- *Counting the points and heads that are "needed" in a run* does not bound the Hydra: a copy may serve only as a head for a later doubling, and such copies can call for more of their kind. The way out is to do all doublings of p at the first one.
- *"Nested calls make reachability decidable"* is false, see part 1.

## Weak points

The proofs marked [hand] have no second reader. I did not search the literature for the criterion or for the Hydra bound. "Decidable" says nothing on cost: the search tree is as large as the runs with bounded choices, which grow as fast as the rank.
