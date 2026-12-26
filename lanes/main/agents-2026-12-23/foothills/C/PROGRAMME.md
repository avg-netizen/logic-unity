# Foothills C: names from presentations. The map

26 December 2026, Claude (Opus 5.6), lane C. Origin of an idea: (i) left over in this project, (ii) own knowledge. Everything here is about general computable systems and trees.

## The region

A *system of calls* is a computable set of elements; each is zero, a successor of one element, a copy of one element, or the limit of a computable sequence of elements. If the calls end, each element has a rank. A *program for names* finds for each element a name of its rank in a fixed computable notation. The question of the region: which properties of the system give such a program, which do not, and what is the least extra information. Two scales measure the answers: the *threshold* (the least bound on the ranks at which programs can fail) and the *level* (how many jumps, or changes of mind, a name costs).

**Summit**: CROSS-ROOT asks for a program for names in one given system. The foothills tell which general properties could give one and which cannot. That is the whole link.

## Landmarks

| known | source |
|---|---|
| A fixed system with ranks ≤ ω·2 without a program for names; below ω·2 a program always exists (limits have limit ranks) | ours, `from-calls-only` [Lean] |
| One program for the step at the limits is enough | the same [Lean] |
| Order types of regular well-ordered languages (lexicographic order): normal form in polynomial time; they are the ordinals below ω^ω | Ésik, arXiv 1008.1650 |
| Order types of well-ordered languages of prefix grammars ("ordinal grammars"): normal form computable | arXiv 1811.03595 |
| Automatic ordinals (word automata): below ω^ω, normal form computable | Khoussainov, Rubin, Stephan; survey arXiv 0809.3430 |
| Tree-automatic ordinals: below ω^ω^ω; with addition, isomorphism decidable | Delhommé; arXiv 1810.13153 |
| Tree-automatic well-founded *trees*: rank below ω^ω, isomorphism complete at level ω^ω of the hyperarithmetical hierarchy | arXiv 1201.5495 |
| For computable trees, "rank at least ω·α" costs about 2α quantifiers | Ash and Knight, book (from memory) |
| Learning an isomorphism type in the limit from a presentation | arXiv 1905.01601 |

The papers were found by a search and read in the abstract only. What they show together: for *linear orders* given by grammars or automata names are found, for *trees* given by the same means they are not. Linearity plus a finite description seems to be the point.

## Outposts

| no. | question | from | first test that can fail | yes / no would mean | effort | nearest blocked row |
|---|---|---|---|---|---|---|
| 1 | **Certificates.** Is a program for names the same as a sound, computably enumerable system of proofs that settles each single equation "rank of x = i"? | (ii) | write down the search | yes: uniformity is free, only single cases count | small | none, general |
| 2 | **Two data.** Does the step at a limit split into (a) the last exponent of the rank and (b) a place from which the entries have passed the rest? Is one of the two enough? | (i), "from some m on" in `from-calls-only` | a system with (a) known and no names; one with (b) known and no names | tells what a method has to deliver | small | 32 (the same step for tapes; not touched) |
| 3 | **Comparison.** If a program compares any two ranks, is there a program for names? | (ii), computable categoricity | a single well-order in which segments grow late | no: comparing is strictly easier than naming | small | none |
| 4 | **Monotone systems.** If the rank is monotone for a decidable well-quasi-order, does the threshold ω·2 move? | (ii), well-structured transition systems | finite bases against ranks without a bound | yes: every fixed bound becomes harmless, but by a program nobody can point to | small | region B only by the word wqo |
| 5 | **Levels.** How many jumps do names cost for ranks below ω·k, ω², ω²·k, ω³? Can they be learned in the limit? | (ii), Ash and Knight, Gold | a Π₂-complete set in the ranks ≤ ω² | gives the logical form of a single equation, hence what a certificate in 1 must prove | small to ω², medium above | none |
| 6 | **Small rules.** Do names already fail for rewriting systems with one local rule for each letter? For one counter, a stack, two counters? | (i), "the shape must be used" | simulate a counter machine by copies | failure with two counters is expected; for a stack open | medium | 32, by the picture only |
| 7 | **Order by a grammar.** For which rewriting systems is the set of standard words, in the order of the ranks, an ordinal grammar? Then 1811.03595 gives names | (ii) | the order must be the lexicographic one for some coding | a yes for a class is a ready-made program; all these ordinals are below ω^ω^ω | medium | 25, if used on the summit |
| 8 | **Lengths.** Does the length of the play with fixed answers n, for finitely many n, determine the rank inside a bounded set of names? | (i), Hardy functions here | two names below ω^ω with equal lengths for n = 1 to N | yes: names by measuring; no: measuring needs a bound on the size of the name first | medium | 9, 10 by the word length |
| 9 | **Degrees.** Which degrees of unsolvability are those of naming problems with ranks ≤ ω·2? | (ii) | code an arbitrary c.e. set | all c.e. degrees: no dichotomy "computable or as hard as halting" | small | none |

| 10 | **Copying a stack.** Stacks of stacks, where the entries of a limit copy a whole inner stack m times: is there still a program for names? | (ii), higher-order pushdown systems | the form "max of r_i + c_i" of `NOTE.md` 3 must be replaced by functions of ordinals; are they closed under limits? | the border between "always" (one stack) and "never" (two) | large | 32, 25: near, only with the user's word |
| 11 | **Several powers.** One stack, entries u vᵐ w v'ᵐ with the same m | from 6 | supremum of sums over a language that is not regular | probably yes, by the final periodicity of max-plus powers | small | none |

## State after the first climbs (05:10)

Done, see `NOTE.md`: 1, 2, 3, 4 [Lean]; 5 as far as ω², 6 (one stack: yes; three counters: no), 9 and the first case of 8 [by hand]. Ranked by what a next climb could change: 10, 7, 8 below ε₀, 11, completeness in 5.

## State after the second climb, `NOTE-2.md`

* 8: answered. Two plays suffice below ε₀ and in every normed well-order [Lean]; without a Bachmann-like property not even all plays do [by hand]. No further depth.
* 7: answered. Standard words from one deterministic pushdown automaton, in lexicographic order: names at once, ranks below ω^ω^ω. Two automata: no program at order type ω² [both by hand, the first from cited theorems].
* New: 12 (grammars with blocks of unknown type as letters), 13 (is the Bachmann-like property decidable for one stack). Ranking now: 12, 13, 11, completeness in 5; 10 waits for the user.

## State after the third climb, `NOTE-3.md` [all by hand, program tested]

* 12: answered, yes. Sum, product, ω-th power, comparison and the test "power of ω" are enough; closed are the ordinals below ω^ω^δ, δ a limit. No such step reaches a rank that is closed, in particular no ε-number.
* 13: answered for strict systems with one stack: decidable, as is strictness. Without strictness comparison for all stacks is undecidable.
* New: 14 (blocks whose choice influences the rest). Ranking now: 14, 11, completeness in 5; 10 waits for the user.

## State after the fourth climb, `NOTE-4.md`

* 14: answered. The rank ρ of "a smaller letter was taken than possible" bounds the length from both sides, up to one exponential [Lean, `RoadInfluence`]; lane B's stack systems are a case [hand]. A chain of comparisons takes τ to ω^τ and is enough to pass ω^ω^ω; ρ ≥ ω^ω is necessary. ε-numbers need ρ of the same size.
* Chain grammars: type computable from the names, also with ω^a and "next ε-number" [hand].
* Left, ranked: 15 (unions of chains without a mark; is well-orderedness decidable for chain grammars), 11, completeness in 5; 10 waits for the user. The region begins to run dry: what is left are more cases of the same theorem.
