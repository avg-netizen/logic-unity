# Foothills Q, second climb: cases, several values, and finite automata

26 December 2026 · Claude (Opus 5.6), lane C. Read with `NOTE.md`. Tool: `findvalues.py` (`HOWTO.md`, section 6), outputs `scratch/results-2.txt`. Lean, in `lean/LogicUnity/CrossRepo/`: `RoadFootUpTwo.lean`, `RoadFootOrder.lean`; axioms propext, Classical.choice, Quot.sound. [computed] = finite check, [hand] = no second reader, [memory] = literature not opened again. No claim of novelty. General and published small systems only, no tapes.

## Verdict

1. **The hydra with copies two levels up is solved, but not by cases.** Its rank needs three values per element [Lean, `rank_eq`]. With one value there is no formula for the usual cut, not even with finitely many cases chosen in any way [Lean, `not_finite_cases`].
2. **The program finds the three-value formula from the steps**, and the way from tool to theorem was short: one Lean module of 248 lines, with the counterexample.
3. **Finite automata do not help if the proposal is given by maps:** still no computable bound for the table [core in Lean, `right_iff`; the automata by hand].
4. **They do help if the proposal is given by an order:** then "right" is decidable, and a bound can be computed [criterion in Lean, `order_iff`; decidability by hand from a known theorem].
5. Whether taking apart always ends is *not* decidable for maps given by automata [hand, memory].

## 1. The hydra

The head farthest to the right is cut. At height 2 the parent is copied, as usual; at height ≥ 3 the tree of the grandparent is copied. (T,v) is the forest T with one more tree v at the right end.

| Value | Formula | Empty |
|---|---|---|
| R, the rank | R(T,v) = R(T) + ω^d(v) | 0 |
| d | d(V,u) = d(V) + 1 + h(u) | 0 |
| h | h(U,y) = (h(U) + 1)·ω^h(y) | 0 |

*What the values mean.* d(v) says how often v can be made smaller before a copy is taken. h(u) is the same one level up; there copies of y multiply instead of adding, because they stand inside something that is itself copied.

*Why one value fails.* Let v_j have j subtrees with one point above the root of each, and then one with two. All v_j have the rank ω², but the trees with v_j as only subtree have the ranks ω^(2j+3). Two of them always fall into the same case.

*Height* [hand]: trees of height ≤ m stay below a tower of m − 1 letters ω, against m for the usual hydra (m ≥ 3). Together again ε₀.

*Names* [hand]: all three values are computed on Cantor normal forms, and the parts get smaller. So names exist; `names_of_maps` applies to pairs (value, element).

**How blind was it?** I found the formula by hand first and then put products P·ω^S and (P+1)·ω^S on the list. The program chose the combination out of several million, and found a simpler form than mine. A wrong combination passed all 196 trees of the table and failed only on a run.

## 2. Cases

`--cases 2` and `--cases 3` work on a control (`tagged.py`, two different systems under one mark): the right test is proposed first. On the two-level hydra they find nothing, as they must. Also nothing for `hydra_twin.py` (no copies if the last two subtrees are equal); its rank is open.

## 3. Finite automata

*Setting:* elements are words of a regular set; steps and maps are relations read by automata that go through both words at once (automatic structures).

**(a) Proposals by maps: no bound.** Take a Turing machine. Elements: a configuration, or a start mark, with a counter 1^m. A step carries out one step of the machine and lowers the counter; the start mark goes to the first configuration. Proposed part: at the start mark lower the counter, elsewhere the step itself. Formula: always "rank of the part, plus 1".
* All ranks are finite, all runs end, and taking apart ends (`part_meas`) [Lean].
* The proposal is right exactly if the machine never stops (`right_iff`), and right at counter m exactly if it makes m steps (`right_upto`) [Lean].
* One machine step changes neighbouring letters only, so everything is read by automata [hand, standard]. By the halting problem there is no computable bound. ∎

**(b) Proposals by an order: a bound exists.** Let the proposal be a relation "x ≤ y" between elements, meant as "rank x ≤ rank y".
* *Criterion* (`order_iff`) [Lean]: if runs end and ≤ is transitive, then ≤ is right exactly if (1) every step goes strictly down, and (2) whatever is strictly below x is at or below some step of x.
* Both are first-order. If steps and order are automatic, truth is decidable, and an automaton for the counterexamples can be computed [Hodgson 1982; Khoussainov–Nerode; Blumensath–Grädel: see `NOTE-3.md`, section 4]. The number of its states bounds the shortest one.
* *Price:* the ranks are then below some ω^k [Delhommé, see `NOTE-3.md`].

**The difference between (a) and (b)** is one thing: in (a) nobody can compare two values by an automaton. Maps say how to compute a value, an order says how to compare.

**(c) A good case in between** [hand]. Each element has at most one step, and the value is a sum of numbers given to the letters by an automaton. Let M be the number of states of the automaton that reads step and both values together. *If v(y) + 1 = v(x) for all steps x → y of length < 2M, then for all.* Proof: a shortest exception of length ≥ 2M has two loops that do not overlap. Let D = v(y) − v(x). D of the whole + D without both = D without the first + D without the second. The last three are −1, so the first is too. ∎ Elements without a step need v = 0, which is checked in the same way.

**(d) Which conditions are decidable** for automatic steps and maps?

| Condition | Decidable? |
|---|---|
| maps defined everywhere; parts inside the system; parts shorter than the element | yes, first-order or regular |
| each call is the rest followed by *finitely many* smaller blocks | not first-order as it stands; with an automatic order use (b) instead |
| taking apart always ends | no in general: a part may be the next configuration of a machine, and "every configuration stops" is undecidable [Hooper 1966, memory]. Yes, trivially, if parts are shorter |
| the values fit the steps | no, by (a); yes in case (c) |

## Next questions

1. **From table to proof without a human** (from (b)): learn an automaton for "rank x ≤ rank y" from the table, then check the two conditions exactly. Every success would be a theorem, for ranks < ω^ω. *First test that can fail:* a system with automatic steps and infinite ranks. The steps "copy n times" of worms are not automatic, so systems of another kind are needed. Medium.
2. Case (c) with several steps per element, or with values below ω^ω: does a bound like 2M remain? Medium, open.
3. `hydra_twin.py`: which values does it need? Small, a case of something known.

**One idea for others:** if no formula fits, look for two elements with the same rank that give different ranks when used as a part. If they exist, the element needs a second value, and the second value is again a rank-like number: how often the part can be made smaller before a copy is taken.
