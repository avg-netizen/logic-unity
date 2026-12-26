# Foothills Q, third climb: from table to proof without a human

26 December 2026 · Claude (Opus 5.6), lane C. Read with `NOTE-2.md`, section 3. Tool: `proveorder.py` (`HOWTO.md`, section 7), systems in `automatic/`, outputs `scratch/results-3.txt`. Lean: `RoadFootOrderEnds.lean`; axioms propext, Classical.choice, Quot.sound. [program] = decided exactly by the program, which has no second reader; [hand] = no second reader; [source] = opened today. No claim of novelty. General and published small systems only, no tapes.

## Verdict

1. **It works.** For 13 small systems with automatic steps the program learned the order of the ranks and proved it, each in a few seconds [program]. Nine of them have infinite ranks, up to all ranks below ω⁴.
2. **Termination need not be assumed.** The learned order itself shows that all runs end, and nothing is lost by asking this of it [Lean].
3. **The reach is limited, and the limit is known.** The method can succeed only if all ranks lie below one ω^k. Worms with letters 0, 1 and the hydra on trees of height ≤ 2 already have ranks up to ω^ω, so they are out of reach in *every* writing.
4. **There is a natural class inside:** loops on natural numbers whose steps are given by linear conditions, as in the literature on program termination.
5. **Question 2 is answered** [hand]: with several steps per element the bound 2M becomes exponential, and no polynomial is enough.

## 1. The method

1. *Table.* Ranks of small elements are guessed. The automaton of the steps tells exactly whether an element has infinitely many successors; only then a limit is guessed.
2. *Learning.* An automaton for "rank x ≤ rank y" is built that explains the table (observation tables, as in Angluin's method).
3. *Exact check* of five conditions for all elements: (a) total, (b) transitive, (c) every step goes strictly down, (d) whatever is strictly below x is at or below some step of x, (e) no infinite descent.
4. A counterexample leads to more continuations or a larger table.

Wrong guesses can do no harm: only step 3 counts. If the order of the ranks is automatic at all, trying out all automata would find it, because step 3 always ends. The learning only makes this fast.

**Where termination enters.** `order_iff` assumes that all runs end. `order_of_checks` [Lean] replaces this by (e). `checks_of_order` [Lean]: a right order always passes (a) to (e).

**How (e) is decided** [hand]. Suppose x₀ > x₁ > … goes on for ever. The words are different, so by König's lemma some infinite word α shares longer and longer beginnings with them. One may pass to a subsequence in which x_(i+1) follows α at least to the end of x_i; it still descends, because of (a) and (b). Such a sequence is a path through a finite graph: one reads α letter by letter and remembers the states for "x_(i−1) against x_i" and "x_i against α". So there is an infinite descent exactly if this graph has a cycle on which a new x_i begins.

## 2. Results [program]

| System | Ranks | States |
|---|---|---|
| `lex2`, `lex3`: lower one counter, the later ones become anything | ω·a + b; ω²·a + ω·b + c | 4; 6 |
| `balls`: a large ball becomes any number of small ones | ω·a + b | 4 |
| `hydra_low`: any head, height ≤ 2, at most 2 heads on each subtree; counts of subtrees | ω²·a + ω·b + c | 6 |
| `evens`: like lex2, but only even numbers may be chosen | ω·a + b | 4 |
| `parity`: only an odd a sets b free | ω·⌈a/2⌉ + b, plus 1 if a > 0 is even | 11 |
| `sequences_normal`, `cantor4`: Cantor normal forms below ω³, ω⁴ as words | the ordinal | 16; 25 |
| `two_loops` | first proof by the program; see the output | 13 |
| `choice`: (x,y) → (x−1,x) or (y−2,x+1) while x, y > 0; known from the literature on termination [memory] | finite, no formula known to me | 123 |
| `half`, `sum`, `nim2` | number of digits; a + b; a + b | 2; 4; 4 |

**How far can the program be trusted?** Three tests, `scratch/attack.py` [computed]:
* The order of the ranks is unique, so every other automaton must be rejected. All 843 changed automata with another language were.
* For nine systems the proved order was compared with the formula on 3,000 pairs of numbers up to 2³⁰: no difference.
* Two orders with an infinite descent were recognised.

Most changed automata already fail at (a), (b) or (c); (d) was the reason only five times, (e) never. So (e) rests on the argument above and the two examples.

**Not proved, and why**
* `sequences`, `stack`: words in any order of letters. To compare two such words one must compare numbers of letters at different places, which no finite automaton can do [hand, sketch]. The *same* system in normal form is proved (`sequences_normal`). **So the writing decides.**
* `euclid` (subtract the smaller number): the rank is the sum of the partial quotients of a continued fraction, surely not automatic [not proved]. `phases`, `countdown`: ranks seem to grow with products or powers.
* `mccarthy`: the 91 function as a loop. Numbers around 100 are beyond the table. With small numbers in place of 100, 10, 11 it needs more than 150 states or is not automatic; open.
* Controls: `loop_forever` was recognised as not terminating, `grow` was not proved.

## 3. The reach

* **Limit** [source, with a step by hand]: if "rank x ≤ rank y" is automatic, then so is the ordinal formed by the ranks (take the first word of each rank). Automatic ordinals are exactly those below ω^ω. So all ranks lie below one ω^k.
* **It is a limit on the order, not on the steps** [source]: automatic well-founded *partial orders* have heights below ω^ω, but automatic well-founded *relations* reach heights above any given computable ordinal. So most systems with automatic steps are out of reach.
* **Natural systems inside:** (i) loops with linear conditions on natural numbers, where also "any number" may be chosen; (ii) changes at the end of a word, kept in normal form; (iii) copying systems with a fixed bound on height and width, written as counts, as in `hydra_low`.
* **Outside:** everything that copies parts of growing length. Not only are the steps not automatic; the ranks reach ω^ω.

For systems of known type (i) to (iii) one could often write down the order by hand. The gain is that nobody has to: `parity` and `choice` show orders I would not have guessed.

## 4. Sources opened

Khoussainov–Minnes, *Three lectures on automatic structures* (arXiv 0809.3430):
* Corollary 2 (Hodgson 1982): the first-order theory of an automatic structure is decidable; Theorem 7 (Khoussainov–Nerode 1995, Blumensath–Grädel 2000) gives the automata.
* Example 21 (Delhommé): the automatic ordinals are exactly those below ω^ω. Theorem 17 (Khoussainov–Minnes 2007): the same for heights of automatic well-founded partial orders. Theorem 32 (Khoussainov–Minnes 2007): for every computable ordinal there is an automatic well-founded relation of at least that height.
* Corollary 16 (Khoussainov–Rubin–Stephan): it is decidable whether an automatic linear order is a well-order. So (e) is known to be decidable; the procedure above is a direct one. Corollary 17: the Cantor normal form of an automatic ordinal can be computed.

Infinite descents of this kind are also studied as "Ramsey quantifiers" (Rubin; Bergsträßer–Ganardi–Lin–Zetzsche, arXiv 2205.09015) [seen only in a search result].

## 5. Question 2: several steps per element [hand]

Setting as in `NOTE-2.md`, 3(c): values are sums of numbers given to letters; the steps are now a relation. An automaton with M states reads x and y together and adds up D = v(y) − v(x), at most W per letter. The proposal is right iff (1) D ≤ −1 for all steps, and (2) every x with v(x) > 0 has a step with D = −1.

* **(1): a polynomial bound.** If some step has D ≥ 0, then one of length ≤ 2M + 2M²W has. Either an accepted path without repeated states has D ≥ 0, or a cycle with D > 0 lies on an accepted path; the rest of the path costs at most 2MW, so 2MW rounds are enough.
* **(2): given (1), an exponential bound.** By (1) there are no cycles with D > 0. So each state q has a greatest value h(q) of D from q to acceptance. Call a transition *tight* if it does not lose against h. A path has D = −1 iff h(start) = −1 and all its transitions are tight. So (2) says that a nondeterministic automaton with at most M states accepts all x with v(x) > 0. A shortest exception has length < 2^M·K, K the number of states that recognise these x. ∎
* **No polynomial is enough.** Take an automaton N on words 0^n. Let x step to every accepting run of N on x, and to one fixed word of length n − 1; a run is a word whose letters fall away one by one. The proposal "value of x = n + 1" is right iff N accepts all words. With one cycle for each prime 2, 3, 5, 7, 11, N has 28 states up to a constant, and the first failure is at length 2,309 (`scratch/brute2.py`). In general the first failure grows faster than every power of the number of states.

So the picture is: one step per element 2M; several steps, exponential but computable; maps in general, no bound.

## Next questions

1. **The rank itself, not only the order.** From the automaton compute the Cantor normal form of each rank (possible by Corollary 17). Then the output is a formula. Small to medium.
2. **Combine both tools.** Beyond ω^ω a formula with maps (`findvalues.py`) cannot be checked by automata over words. Tree automata reach ordinals below ω^(ω^ω) [Delhommé, seen in a search result]. *First test:* the hydra on trees of height ≤ 2 without a bound on the width. Medium, uncertain.
3. Certificates: let the program write its automaton and the five checks as a Lean proof, so that nobody has to trust the program. Medium.

**One idea for others:** before you try to compare elements, bring them into a normal form in which equal things stand at equal places. The same system went from impossible to one second.
