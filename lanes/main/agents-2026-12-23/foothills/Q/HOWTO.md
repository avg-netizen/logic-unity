# findmaps.py: how to use it

You have a terminating system and do not know what the parts of its elements are. You write down the steps, and nothing else. The program proposes maps: a rest P, a part S, sometimes a label k, all inside the system, with a formula such as rank x = rank P + ω^(rank S).

    python3 findmaps.py systems/worms.py

**1. The file of your system** (examples in `systems/`):

| Name | Meaning |
|---|---|
| `KIND` | `'word'` (tuple of numbers ≥ 0), `'tree'` (tuple of subtrees) or `'number'` (pair of base and number) |
| `elements(n)` | all elements of size n |
| `calls(x,n)` | list of the elements that x may step to when n is chosen, n = 0, 1, 2, …; empty list: no step |
| `sample(r)` | optional: a random larger element, r is a `random.Random` |
| `inside(x)` | optional: False for parts outside your system, for example words with a wrong first letter. The steps are not asked for these |
| `maps()` | optional: your own lists of rests, parts and labels, in place of the built-in ones (`systems/square_maps.py`) |

If the calls of x are the same for n = 0, 1, 2, 3, the program takes them as all calls and reads the rank off from them. All other x need maps.

**2. Options.** `--seconds 60` time; `--limit 700` number of elements; `--runs 400` runs followed; `--phi` only formulas with φ; `--automata 2` tries all small automata with 2 states in place of the list (words over 2 letters; more letters or states soon take too long); `--copies 4` how far n goes beyond the size of x.

**3. The test.** A proposal gives every element a value. It is rejected if
* *a step does not lower the value*, or *taking apart does not end* (an element comes back), or *a map is not defined*. The first two are proofs that the proposal is wrong. In the third case the maps would first have to be completed.
* *the steps stay too low*: the calls do not get near the value. This depends on how far n goes. If you believe in a proposal rejected in this way, repeat with a larger `--copies`.

**4. Reading the result.**
* **FOUND** is a conjecture, checked on the elements named there. It is not a proof, and no size of table makes it one (`NOTE.md`, section 3).
* Several proposals with *one* rank function: choose the one that is easiest to prove. Several rank functions: at least all but one are wrong; make the table larger.
* `condition 1 of log_rank: yes`: each call is the rest followed by smaller blocks. Then `log_rank` (`RoadTranslateLog`) is the way to a proof. For P (+) ω^S it is `nat_rank` (`RoadTranslateSum`), for φ `phi_rank` (`RoadTranslatePhi`). For names use `names_of_maps`: the maps must be computable, and taking apart must end.
* **NOTHING FOUND** says that no map of the list fits. It does not say that there are no names.

**5. Before you believe a result.** Does your table contain elements on which your system differs from a simpler one? A bound on the letters can hide them. The runs help against this, but look yourself.

**6. When one value is not enough: `findvalues.py`** (same system file; ω-formulas only, no φ)

    python3 findvalues.py systems/hydra_up2.py --values 3     several values per element, the first is the rank
    python3 findvalues.py systems/tagged.py --cases 2         one value, but two (3: up to four) cases with their own maps

* `--values m`: value j of x is computed from values of its rest and its part; the program chooses the formulas and which values are used. For trees and words only, with a short list of cuts.
* `--cases`: the program proposes the tests itself (a label above 0, 1 or 2; equality of two parts), best first: those that separate the elements on which some one-case proposal does well.
* Try `--values 2` and `3` first: these runs are quick to fail, and several values are more often the reason than cases. A quick sign: two elements with the same rank whose use as a part gives different ranks. Then no formula with one value exists for this cut.
* *From FOUND to names:* `names_of_maps` (`RoadTranslatePhi`) holds for any function r, not only for the rank. Use it for the pairs (j, x) with r(j,x) = value j of x.

If nothing is found, both programs now look for this quick sign themselves and print such a pair. The ranks in it are guessed from the steps for n = 1, 2, 3; where a formula is known, no guess was wrong (`scratch/guess.py`).

**7. Proofs without a human: `proveorder.py`** (needs numpy and scipy)

    python3 proveorder.py automatic/lex2.py

*For which systems?* Those whose steps can be read by a finite automaton, with ranks below some ω^k. Two ways to write them (examples in `automatic/`):

| Numbers | Words |
|---|---|
| `VARS=2` and `step(a,b,a2,b2)`: a formula from sums, `==`, `<=`, `<`, `&`, `\|`, `~`, and `proveorder.mod(x,m,r)`. Put every comparison in brackets. | `LETTERS=3` and `RULES=[('1','0*'), …]`: the end 1 of a word is exchanged for any word of 0*. With three entries the first one says what must stand before. |
| `elements(a,b)`: optional condition | `WORDS='2*1*0*'`: optional, the words that count |

* **PROVED** is not a conjecture. The program has an automaton for "rank x ≤ rank y" and has checked exactly, for all elements, that it is right and that all runs end. The guesses only serve to find the automaton. You trust the program, not a table. (The ranks printed as examples are guesses; only their order is proved.)
* **NOT PROVED** says nothing about your system. Try a larger `--bound`, or another way of writing the elements: normal forms often help.
* `--show` prints the automaton.

**8. The proof for Lean: `--lean`** (systems on numbers)

    python3 proveorder.py automatic/lex2.py --lean RoadFootAutoLex.lean

The file imports `LogicUnity.CrossRepo.RoadFootCert` and contains, checked by the kernel (axioms propext, Classical.choice, Quot.sound; no `native_decide`):
* `step_iff`: what the steps are, as a readable formula. **This is the statement to read**; the tables need no reading.
* `main`: all runs end, and the automaton `L` reads "rank x ≤ rank y".
* `order_iff'`: the order as a formula, if FILE also has `def order(a,b,a2,b2)` (see `automatic/lex2.py`).
* A formula for the rank itself: `RoadFootCert.rank_eq_of`; examples `rank_lex2`, `rank_hydra` in `RoadFootAutoRank`.

Limits: at most 255 states; no words yet. With an `elements` condition all other tuples count as end points. 123 states take 100 s.

**9. Trees: `provetree.py`**

    python3 provetree.py trees/hydra2.py

For elements of unbounded width, where words no longer suffice (ranks unbounded in ω^ω and beyond). The automata read binary trees from the leaves up; the head of the program says how to write a file, `trees/hydra2.py` is the pattern: a list of numbers c₀, c₁, … is a spine with chains. If the guesses take too long (new copies of new copies), give a candidate `order`, as in `trees/multiset_pairs.py`; it is checked exactly. No Lean proof yet for trees.

**10. Loops with integer variables: `loopdsl.py`**

    from loopdsl import loop
    VARS,step,elements,order = loop('q:N z:Z', ['q>0: q=q+z-1,z=-z'])

One entry for each possible step: conditions, colon, simultaneous assignments; `x=?` is an arbitrary value, `x_` the new value. `Z` is an integer. `N` is a natural number, and a negative result becomes 0: **use it only if all negative values behave like 0** (after `while x > 0` they do, after `while x >= 0` shift x by 1).

*From the table to a formula:* `python3 loops/ranks.py NAME` prints the ranks of small states; formulas are often visible at once. Give yours as a third argument, `['conditions: b, c', …]` for ω·b + c, and it is checked exactly. This also works where the search finds nothing.
*From the formula to Lean:* `rank_of_nat` and `rank_of_abc` in `RoadFootLoops`: two conditions for `omega`, no automaton. Nine examples stand there.
*When it cannot work:* the rank contains a product or quotient of variables, a square or a square root (`NOTE-5.md`, section 3).
