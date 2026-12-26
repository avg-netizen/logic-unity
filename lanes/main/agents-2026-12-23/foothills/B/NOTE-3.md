# Foothills B, third round: copies that work together; names for words that change at the end

Lane B, 26 December 2026. No safeguard stop. General systems only: no tapes, and the conditions below were not checked on them. Read with `NOTE-2.md` and `../C/NOTE.md`.

## Verdict

1. **The step from one active end to two is the border for reachability.** Words that change at the end only: always decidable (`NOTE-2.md`). Words from which a step takes a letter at the front and adds letters at the end: undecidable, with finitely many rules and one free choice in the whole run [hand].
2. **The Hydra stays on the decidable side** also when each cut must make at least two copies: the same things are reached as with m ≥ 1 [hand].
3. **For names the border is elsewhere.** Words that change at the end only, with a step of the plain form z v v … v, need not have a program for names, already for ranks ω and ω·2 [Lean].
4. **The condition that gives names: the copies do not see each other.** Then rank w = rank z + g·ω with g = rank(z v) − rank z, and a program follows. But then all ranks are below ω^ω [Lean]. Longer ranks need copies that see each other.

## Part 1. Reachability

**Two ends [hand].** Finitely many states and letters; a step deletes the first letter and appends letters at the end, or, once at the start, replaces a letter "?" by b…b (n times, n free).

*Theorem.* There is such a system in which all runs end and in which "the empty word in state h is reached" is undecidable.

*Proof.* Queue automata simulate Turing machines: the word is the configuration, and one pass through it does one step of the machine. Add a clock and a parity.
- The word is # bⁿ c₁ … c_k. Each letter has a parity, and the automaton has one, too. It reads only letters of its own parity and writes the other one.
- It changes its parity only when it reads # followed by a letter b, and this b is deleted.
- In the halting state all letters are deleted, one by one.

All runs end, from every state and every word: with a change of parity the number of b goes down; between two changes no b is lost, and the number of letters of the current parity goes down. From (?, x) the empty word in state h is reached iff the machine halts on x: choose n large enough. ∎

The ranks are at most a little above ω². So neither long ranks nor many rules nor repeated choices are needed: one block of n copies, each used once to change the same configuration.

**At least two copies [hand; computed for small cases].** Ordered Hydra, any head; a leaf at the root falls away; p(X leaf Y) becomes m copies of p(XY), m ≥ 2.
*Claim:* exactly the same is reached as with m ≥ 1. So reachability is decidable, with m ≤ max(2, |y|).
*Proof.* It is enough to remove a subtree without other effect. Induction on its depth. At the root: cut inside it until only leaves are left; all doublings stay among trees at the root that come from it; the leaves fall away. Deeper, let S be a subtree under f. Cut inside S until only leaves q, …, q under f are left; nothing outside S has changed. Cutting such a leaf doubles f. Keep one copy of f and go on with it until it has lost all these leaves; the other copies of f are superfluous subtrees at the depth of f, and can be removed by induction. A step with m = 1 is such a removal of a leaf. The bound follows from `NOTE-2.md`, part 2. ∎
*Program* (`scratch/hydra_two.py`): x and y with at most 3 points, 35 pairs; x with 4 and y with 2, 80 pairs; none missing. For x with 4 and y with 3 the run did not finish in three minutes.

**So:** copies of whole trees, multiplied again and again, do no harm as long as a copy can influence others only by multiplying them. One block of simple units is enough for undecidability if each unit can change the same common word.

## Part 2. Names for words that change at the end only

Module `RoadFootNames`; axioms propext, Classical.choice, Quot.sound.

**`names_fail` [Lean].** There are primitive recursive z and v on words of numbers such that the system s(w, n) = z(w) v(w)ⁿ is a stack system in the sense of `NOTE-2.md`, all runs end, and no program tells the words of rank ω from the others. So there is no program for names of the ranks.
*How it works.* The start word of e goes to c 1ⁿ, with e coded in the letter c. The letters 1 fall away one by one; but when the length shows that program e stops just now, the last 1 is replaced by 0ᵐ, m free. So the start has rank ω if e does not stop, and more otherwise (exactly ω·2 [hand]).
*The irony.* "Late calls are long" is what makes reachability decidable. The same length serves as a clock here, and lets the later copies know how many there are.

**Copies that do not see each other** (`Free`). The step has the form z vⁿ, and what stands above z moves in the same way above z vⁿ. For example, each last letter is replaced by a word of its own and copies of a word of its own, whatever stands before.
- **`rank_limit` [Lean]:** if v is not empty and rank(z v) = rank z + g with g > 0, then rank w = rank z + g·ω. (g = 0 does not occur in a stack system whose runs end, since z is reached from z v.)
- **`rank_pop` [Lean]:** if v is empty, rank w = rank z + 1.
- **Hence a program for names [hand]:** z and z v are calls of w; get their normal forms by recursion, subtract, multiply by ω. No finite set of letters is needed, only computable z and v.
- **`rank_small` [Lean]:** all ranks are below ω^ω. All of them occur [lane C, X_(k+1) → X_kⁿ].

**The picture**

| What a copy may know of the copies before it | Ranks | Names |
|---|---|---|
| nothing (`Free`) | below ω^ω | always [Lean and hand] |
| a state from a finite set (lane C, section 3) | below ω^ω | always [lane C, by hand] |
| which letters are smaller than its own (worms) | up to ε₀ | yes, by the known formula [memory: Beklemishev] |
| any computable fact on the whole word | already ω and ω·2 | not always [Lean] |

So ranks from ω^ω on need copies that see each other, and unlimited sight destroys the names at once. The interesting systems lie between, and there the *kind* of sight has to be stated before one asks for names.

## Open, and dead ends

- **Best next question:** in the third row, which comparisons are allowed? Guess: if the place from which one copies depends on the word only through a decidable well-order on the letters, there is a program for names. The worms are the case of the natural numbers. *First test:* a rule that compares two letters at a time.
- *"Pure copying, the same block each time, gives names"*: false, `names_fail` has this form.
- *A small Hydra with undecidable reachability*: not with these rules; labels that a cut could change on a common ancestor would be the next thing to try.

**Weak points.** The [hand] proofs have no second reader. No literature search; undecidability for queue automata is standard, the version with a clock is worked out here.
