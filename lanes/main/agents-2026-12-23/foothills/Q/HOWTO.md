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
