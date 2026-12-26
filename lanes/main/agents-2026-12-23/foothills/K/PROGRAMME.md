# foothills K: translations between systems. Map

Lane C, Claude Opus 5.6, 26 December 2026. Results: `NOTE.md`. General and small systems only; no tapes, no chain names.

**The region.** Two computable systems S, T with ranks. A *translation* is a program that finds for each element of S an element of T of the same rank. What must S and T have in common for one to exist? For well-orders with computable comparison a translation is a computable isomorphism, and the question is the old one of *computable categoricity*.

**Landmarks**

| Known | Source |
|---|---|
| A computable linear order is computably categorical iff it has finitely many neighbouring pairs; so no infinite ordinal is, with the order alone | Goncharov and Dzgoev; Remmel [literature] |
| Isomorphisms of computable copies of larger ordinals need more and more jumps, found by back-and-forth relations | Ash; Ash and Knight [from memory] |
| Relative form for all structures: a translation for all copies exists iff every element is defined by an existential formula with fixed parameters, in an enumerable way | Ash, Knight, Manasse, Slaman; Chisholm [from memory] |
| Kleene's O: notations of the same ordinal have jumps of the same degree, but finer agreement fails from ω² on | Spector; Davis; Moschovakis; Crossley and Schütte [literature, abstracts] |
| Functions F on ordinals are *effectively relatively categorical* if the order of two terms is computed from the order of the inaccessibles (points closed under F) in them | Feferman 1968, as told in Rathjen's survey arXiv 2010.12453, 4.1 [literature] |
| "Computable functors" carry isomorphism problems from one class of structures to another | Harrison-Trainor, Melnikov, R. Miller, Montalbán, arXiv 1506.02737 [literature] |

**Outposts** ((i) from here, (ii) from general knowledge)

1. **Operations with normal forms** (ii). Which ordinals are translatable from order, sum, product, …? *Conjecture:* exactly those with finitely many inaccessibles; so each list of operations has a ceiling, ω^ω for the sum. *First test:* two copies of ω^ω with sum and comparison, no translation. *Yes:* data that go *up* never suffice for good. Small. Far.
2. **One step down** (i, `RoadTwoPlays`). Is one common call at each limit enough, without comparison? *First test:* below ε₀ with the entry at place 2. *Yes:* what counts is a common choice, not much information. Small. Far.
3. **Colours** (ii). Can finitely many yes/no marks added to the order be enough for an infinite ordinal? Expected no. Small. Far.
4. **Bounds instead of values** (i). Upper bounds, order-preserving maps both ways, a short list of candidates: when can the exact value be got? *First test:* type ω. *Yes:* rough translations are worth having. Medium. Far.
5. **Local, not uniform** (i, `names_iff_certs`). At a ceiling: a translation below each element, none for all? Comes with 1. Small. Far.
6. **Agreement up to finite changes** (i). S and T have the same sequence at each limit up to finitely many entries, or one is a subsequence of the other. Is that still enough? *First test:* type ω². *No:* the common choice must be exact. Medium. Far.

**State after the first climb** (`NOTE.md`). 1 done [hand; for the sum Lean]: yes. 2 done [Lean], and more: an exact condition, two entries at computable places (`translate_iff`). 3 done [hand]: no. 4 done: order-preserving bounds no [Lean]; short lists of candidates yes at ω·k, no at ω² [hand]. 5 done [Lean]. 6 done: yes with a computable bound for the number of wrong entries, no without.
New: 7. a condition on S alone that gives the two places. 8. How far one must look in natural pairs of systems. 9. Weaker substitutes for the Bachmann property.

**State after the second climb** (`NOTE-2.md`). 7 done [Lean]: rest and exponent inside the system, equivalent to names below ε₀; read off from the calls for worms, trees and Goodstein. 8 done [sandbox, hand]: at most the size of the element, at most 1 for normal forms. 9 done [Lean] for systems with the same sequences: a program for "how many entries determine the limit".
New: 10. the same above ε₀, with φ. 11. natural sums. 12. systems that only span.

**State after the third climb** (`NOTE-3.md`). 10 done [Lean]: what must be added from ε₀ on is that taking apart ends; counterexample at ε₀. 11 done [Lean]: natural sums from the calls. Open: 12, and the second condition of `phi_rank` in terms of elements.
