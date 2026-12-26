# Foothills C, second climb: names by playing, names by grammar

26 December 2026, Claude (Opus 5.6), lane C. General systems only. Lean: `RoadTwoPlays` (official build passed; imports mathlib only; axioms propext, Classical.choice, Quot.sound). "By hand": no second reader. Nothing is claimed to be new.

## 1. Two plays are enough, for every length of the order [Lean]

A play from x with fixed answer n goes to the predecessor at a successor and to entry n at a limit. Only its length is seen; the second answer may depend on the first length.

* **`eps_two_plays`.** Below ε₀, with the usual sequences: let k be the length of the play with the smallest answer, j the length of the play with answer k. Then k and j determine the ordinal. So the number of plays is 2 and does not grow with the height of the tower.
* `one_play_not`. One play with a fixed answer never suffices: ω and n+2 give the same length. Nor does any finite set of answers fixed beforehand (`NOTE.md` 5, by hand, already below ω^ω).
* **`two_plays`**, the reason. In any linear order with moves and a size N: (a) one move with the small answer lowers N by at most 1, so the first length bounds N; (b) a play with answer n jumps over no element of size ≤ n. Then the second play from the larger of two elements passes the smaller one, and is longer.
* **`normed_two_plays`.** Any well-order with N(x+1) ≤ N(x)+1 and finitely many elements of each size will do, if answer n leads from x to the greatest y < x with N(y) ≤ N(x)+n. So neither strength nor length of the order makes more plays necessary. (Such sequences are known as normed ones, Buchholz, Cichon, Weiermann 1994; from memory.)

**If the kinds of the steps are seen** (successor or limit), *one* play with constant answer 2 is enough below ε₀, ω^(b+1)[n] = ω^b·n [by hand]. For limits x ↦ x[2] is one-to-one: γ+ω^(b+1) goes to γ+ω^b+ω^b, and γ'+ω^λ to γ'+ω^(λ[2]). If the two values are equal, then λ[2] = b and γ' = γ+ω^b with b < λ, which is no normal form; the other cases go by induction on the last exponent. So the record of the play can be undone from its end.

**The condition (b) is needed** [by hand]. Below ω^4 take the usual sequences except (ω²·k)[n] = ω·n for n < k and k ≥ 2 (then as usual), and ω³[n] = ω²·(n+2). All sequences are strict and cofinal. But for *every* n the plays from ω³ and from ω²+1 have the same length 2+n(n+1). So without a Bachmann-like property not even all plays together tell two ordinals apart.

*Tests* (`scratch/plays2.py`): among the names with at most 8 symbols ω^, 258 records with answer 2 were short enough to run (228 were cut off at 3,000 steps): all different, all undone correctly. Lengths of ω³ and ω²+1 equal for n < 40.

**What it means.** The question "how many measurements" is answered and has no depth: it is two or it is hopeless, and the dividing line is (b). For a system of calls whose sequences are the standard ones, two runs of the system name the rank. For other sequences the lengths say nothing certain.

## 2. Ordinal grammars: what they give at once [by hand, from cited theorems]

**Cited.** *Ordinal grammar*: a context-free grammar in which the language L(X) of each nonterminal X is prefix-free and well-ordered by the lexicographic order. (G) The order type of the language is computable from the grammar, in normal form (Gelle, Iván, arXiv 1811.03595, Theorem 4). It is below ω^ω^ω (Bloom, Ésik, arXiv 0907.0877). I read the statements, not the proofs.

**Theorem 1.** Let D be a set of words over a finite ordered alphabet, given by a *deterministic pushdown automaton*, and well-ordered lexicographically (a word comes before its proper extensions). Then one program computes from the automaton and w ∈ D the order type of {u ∈ D : u < w}.

*Proof.* Put an end mark $, smaller than all letters, behind each word; the order stays the same and D$ is prefix-free and deterministic. {u$ : u < w} is regular, so D_w = {u$ ∈ D$ : u < w} has a deterministic automaton. Take the usual grammar with nonterminals [p,X,q]: the words that lead from state p with X on top to state q at the first moment when X is gone. By determinism each of these languages is prefix-free. A useful nonterminal has words a, b with a·L·b ⊆ D_w; as L is prefix-free, this keeps the order, so L is well-ordered. Hence it is an ordinal grammar; apply (G). ∎

The same holds for D given by any ordinal grammar.

**Theorem 2 (names of ranks).** Let S be a rewriting system on words whose set D of standard words is as in Theorem 1. For x ∈ D let D_x = {y ∈ D : y < x}. Assume: no standard word is a mere copy of another; x is zero only if D_x is empty; the predecessor of a successor x is the greatest element of D_x; the entries of a limit x lie in D_x, are cofinal in it, and D_x has no greatest element. Then the rank of x is the order type of D_x, and one program names all ranks. (Induction along the order.) All ranks are below ω^ω^ω.

**Theorem 3 (the limit of the method).** For *intersections of two* deterministic context-free languages there is no such program, although the order type is only ω².
*Proof.* Letters 0 < 1 < 2 < others. Fix a machine whose halting problem is undecidable. D consists of the words 1^e 0 1^i 0 and of the words 1^e 0 2 h 1^i 0, where h is the finished computation with input e, written as a chain of configurations, every second one reversed, ending with a mark. There is at most one h. Two deterministic pushdown automata check the even and the odd steps, the second also the input against the first configuration. The part with number e has type ω or ω·2, the parts follow one another, so D has type ω². The word 1^(e+1) 0 0 stands at place ω·(e+1+the number of f ≤ e with an end). These places decide halting. ∎

**Together with `NOTE.md` 3**: twice the same border. One stack in the *rules*: always a program, ranks below ω^ω. One stack for the *set of standard words* with the lexicographic order: always a program, ranks below ω^ω^ω. Two stacks: no program, at ω·2 and at ω².

**Bounds of use.**
* A system in which the standard words are ordered lexicographically with type ≥ ω^ω^ω has no ordinal grammar for them. So the method never names such a system as a whole.
* It can still serve for a *step*: if the standard words between entry 0 of a limit x and x form a set as in Theorem 1, given by a program, then rank x = rank(x[0]) + the type of this interval. This only works for intervals shorter than ω^ω^ω.
* Theorem 2 needs the order. A tree of calls without a linear order on the standard words is not covered.

## 3. New outposts

* **12. Blocks as letters.** In (G) replace some letters by blocks of unknown order type, with a name for the type of each block. Is the type of the language computable from the names of the blocks? The case analysis in the paper uses only products, ω-th powers, and maxima of order types and a comparison of types; this suggests yes. Then the bound ω^ω^ω would hold only relative to the blocks. Effort: medium; it needs the proofs of the paper.
* **13. Is condition (b) decidable** for a system given by one stack, and does (b) plus computable size give names in a system that is not known to be standard? Effort: small to medium.
* Outpost 10 (stacks of stacks) was not touched; section 2 does not lead into it.
