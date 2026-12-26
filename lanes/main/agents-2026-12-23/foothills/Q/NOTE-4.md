# Foothills Q, fourth climb: certificates in Lean, and trees

## 1. The proof no longer rests on the program

`proveorder.py --lean FILE` writes its automaton and finite tables as a Lean file. The general module `RoadFootCert` proves once and for all that the finite checks suffice (`cert`): all runs end, and the automaton reads "rank x ≤ rank y". The kernel evaluates the checks; axioms propext, Classical.choice, Quot.sound.

| condition | certificate | why it suffices |
|---|---|---|
| steps are the formula | pairs (formula, state), closed under "last binary digit off" | `link_of` |
| total, transitive, down | closed set of joint states of 2 or 3 runs | `total_of`, `trans_of`, `down_of` |
| nothing left out: some y | a machine reading (z,x) whose states carry sets of states for y; every member has a predecessor, so y is read off backwards | `all_of` |
| no infinite descent | a counter on joint states of (limit,limit), (previous, this), (this, limit) that never grows and drops when a new element begins | `no_descent`: a descending sequence has a limit word along a subsequence (compactness) |

**Sizes** (time and peak memory of the whole file; the imports alone take 4.6 GB and 3 s):

| system | states | triples | descent | time | peak |
|---|---|---|---|---|---|
| lex2 | 4 | 24 | 16 | 3 s | 4.7 GB |
| hydra_low | 6 | 54 | 33 | 17 s | 5.5 GB |
| choice | 123 | 4152 | 1496 | 94 s | 6.5 GB |

All ten proved systems on numbers have a certificate (`RoadFootAuto{Lex,Hydra,Choice}`, built officially; seven more in `certs/`, checked, not part of the library). Not covered: the three proved systems on words (`sequences_normal`, `cantor4`, `two_loops`).
What made it fast: lookup trees written with the recursor itself (three times faster), numbered formulas instead of a search through a list, dropping dominated members of the sets for y (149 → 28 states for hydra_low), and cutting the check of all triples into 16 theorems.
**Negative test** (`scratch/spoil.py`): 22 certificates with one changed entry, all rejected.

**Rank formulas** (question 2 of the third climb, in Lean): `rank_eq_of`: a map r into the ordinals with the certified order whose values form an initial segment is the rank. With `lex_le` and `lex_init` for normal forms: rank = ω·a + b for lex2, ω²·a + ω·b + c for hydra_low (`RoadFootAutoRank`).

## 2. Trees

Words cannot do more than ranks bounded below ω^ω: automatic ordinals are exactly those below ω^ω, tree-automatic ones exactly those below ω^(ω^ω) (Delhommé, C. R. Acad. Sci. Paris 339 (2004) 5–10; seen in a search summary of the abstract and of arXiv 1205.1775, not read in full; according to the summary, Huschenbett remarks that the note gives no proof of its decomposition theorem for trees). `provetree.py` makes the same five checks for tree automata. Not in Lean.

| system | how the order was found | order type |
|---|---|---|
| hydra of height ≤ 2, any width, any number of copies | by the program, from 32 elements | ω^ω |
| multiset order on numbers | by the program, from 32 elements | ω^ω |
| multisets of pairs, (i,j) → copies of (i,j−1) or one (i−1, any) | candidate given by hand, checked exactly | ω^(ω²) |

(The order types are read off by hand from the automaton's order; the program proves the order.)

**No infinite descent for trees.** Take a descending sequence x_j with a limit tree α and finite shells D_0 ⊂ D_1 ⊂ … such that x_j lives in D_j and agrees with α on D_(j−1). By Ramsey's theorem at each place and a diagonal choice, the state of (x_i, x_i') at a place does not depend on i < i' as soon as both lie beyond its shell. So each place carries three states: for later pairs, for (x_j, x_(j+1)), for (x_(j−1), x_j). A descent exists exactly if such a labelling exists in which every path meets infinitely many shells; this is a greatest fixed point around a least one on finitely many labels. (Proof by hand.)

**Tests.** For hydra2 and multiset each: 150 random changes of the automaton and all changes of an accepting state (158 in all): 109 touch only combinations that change nothing for valid elements and pass, 49 change the order and are all rejected; 65,536 pairs agree with the formula. Two orders with an infinite descent ("first place first", and the right order reversed) are recognised, two without are too (`scratch/attack_trees.py`). The changes were caught by total, transitive and "left out"; the check for descent was tested only on those four orders. The step automata agree with the rules written directly on multisets, on 39,016 pairs (`scratch/steps_trees.py`).

**The limit.** The hydra of height ≤ 3 has order type ω^(ω^ω). By Delhommé's bound no tree automaton reads its order of ranks, in any coding of the elements: a quotient of a tree-automatic structure by a tree-automatic congruence is tree-automatic again (Colcombet–Löding, from memory). So with finite automata on finite trees the full hydra ends exactly at height 2; with multisets of n-tuples one gets as far as ω^(ω^n) for each fixed n.

## 3. Open
1. Certificates for words (rules instead of formulas) and for trees; the five statements carry over, `no_descent` needs the argument with shells.
2. Guesses for systems like the multisets of pairs, where the bounded runs are too long to be tabulated.
