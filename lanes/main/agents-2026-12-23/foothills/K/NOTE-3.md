# Foothills K, third climb: from ε₀ on, and natural sums

26 December 2026 · Claude (Opus 5.6), lane C. Read with `NOTE-2.md`. Lean, in `lean/LogicUnity/CrossRepo/`: `RoadTranslatePhi.lean`, `RoadTranslateSum.lean`; axioms propext, Classical.choice, Quot.sound. [hand] = no second reader; [sandbox] = finite check, `scratch/gam.py`. No claim of novelty. General and published small systems only.

## Verdict

1. **What must be added at ε₀ is not more information about x, but that the passage to the parts ends.** Below ε₀ that is automatic. At ε₀ rest and exponent alone fail [Lean].
2. **If it ends, everything works, with any operation** in place of ω^x: φ, natural sums, or a mixture [Lean]. For systems whose ranks form an initial segment this is an equivalence [Lean].
3. So below Γ₀ the data are: rest, index and argument for φ, taken apart until nothing is left. Three published or known systems have them; in one of them an element often is its own argument, and the recursion ends all the same.
4. Natural sums (hydra, any head) can be read off from the calls [Lean].

## 1. The step at ε₀

**`own_exponent` [Lean].** One fixed system with ranks ≤ ε₀ and with programs for "rank 0?", rest and exponent, so that always rank x = rank(b x) + ω^rank(c x). No program tells the ranks below ε₀ from ε₀; so there are no names.
*It is very small:* elements (e, n), rest 0, exponent of (e, n) is (e, n+1), and (e, n) is 0 iff program e has ended by step n. If e ends, the ranks are towers ω^ω^…; if not, every (e, n) is its own exponent and has rank ε₀.

**What helps, and what does not** [hand].
* A yes/no answer to "is x its own exponent?" is enough for ranks below ε₁ and no further: ε₀ and ε₁ both say yes, both with rest 0 and exponent x.
* So one needs an index and an argument: rank x = rank(b x) + φ_(rank i x)(rank a x). The same example works one level up, with "x is its own argument for φ_j" and φ_(j+1)(0) in place of ε₀, and at Γ₀ with "x is its own index". At every level the missing thing is the same: that the chain of parts ends.

## 2. The general form

**`names_of_maps` [Lean].** Let each x be a base element with a known name, or have a label k x and parts b x, i x, a x in the system, all found by programs, with

  rank x = G(k x; rank b x, rank i x, rank a x),

G any function on ordinals, and a program that does with names what G does with ordinals. **If there is no infinite chain x, part of x, part of this part, …, then a program finds names for all ranks.** The parts need not have smaller ranks. A part that is not needed is set to a base element.

**`names_iff_maps` [Lean].** If the ranks form an initial segment, and the names themselves come with such parts, of smaller value, then the converse holds: a system with names has programs for such parts, and their chains end.

With G = p + φ_q(s) and the normal forms below Γ₀ (exact statement: the parts of a normal form are smaller; known, not proved in Lean for concrete terms) this is the form asked for. `names_iff_log` is the case G = p + ω^s below ε₀, where chains end by themselves if parts have smaller rank.

## 3. The systems

| System | label, parts | G | chains end because |
|---|---|---|---|
| **Goodstein with the Ackermann function** (Arai, Fernández-Duque, Wainer, Weiermann, arXiv 1906.00020): m = A_a(k,b) + c in their normal form; bound Γ₀ | (k,c), (k,a), (k,b) | φ′_a(b) + c, φ′ without fixed points | the numbers get smaller |
| **Worms with ordinal letters** (Fernández-Duque and Joosten, arXiv 1212.3468; steps: `../B/NOTE-4.md`) | x = u 0 y, m the least letter of y, ω^d its first power: rest u 0; index d; argument: y with ω^d taken away from the left of each letter | p + ω^s for d = 0, p + φ_d(−1+s) for d > 0 | the letters get smaller |
| **Raised copies from the parent** (`../B/NOTE-5.md` 2) | T, S; label: jump j+1 | φ_j(g + ω^s), g the greatest with φ_j(g) ≤ rank T; for jump 1: rank T + ω^s | the words get shorter |

* For worms the system consists of the words and the letters; the letters are base elements, their names must be known, and that is necessary (lane B).
* *Own arguments are common, not exotic.* The worm 1 ω has rank ε₀, and so has its argument 0 ω. Among the words of length ≤ 4 with letters 0, 1, 2, ω, ω+1, ω·2, ω², ε₀ the argument has the rank of the block itself in 1,277 of 4,095 decompositions [sandbox]. So a condition "the parts have smaller rank" would throw out these systems; "chains end" is the right one.
* *Raised copies:* here G is no sum. One has to undo φ_j on the rank of T. That is allowed, since G may be anything that a program can do on names.
* *Checks* [sandbox]: worms, 4,680 words, names by maps = lane B's formula, and 49,140 calls all lower and rising with the number of copies. Ackermann, bases 2, 3, 4, all m ≤ 3000: parts smaller, the assigned ordinals rise with m (their Proposition 5.2). The third system was not run again; see lane B.
* That the rank of (k, m) is exactly this ordinal, if one may pass to any greater base, follows from their Propositions 5.2, 6.1 and Lemma 7.3 [hand, from the source].

## 4. Read off from the calls

**`phi_least` [Lean].** φ_i(a) is the least γ > 0 that is closed under γ′ ↦ γ′+γ′ and under φ_j for j < i, and lies above φ_i(a′) for all a′ < a.

**`phi_rank` [Lean].** rank x = rank(b x) + φ_(rank i x)(rank a x) for all nonzero x, if x is given in normal form (rank a x < φ_(rank i x)(rank a x)), and
1. each call is b x followed by blocks that are small beside x: a smaller index with an argument that is itself small beside x; or an index not greater with a smaller argument; or a block not above a x;
2. let the calls *reach* d if some call has rank ≥ rank(b x) + d. They reach 0; with d also d+d, and φ_j(d) for j < rank i x; and φ_(rank i x)(d) for d < rank a x.

Condition 1 can be checked inside the system; 2 speaks of ordinals. The normal form is needed here, not for the names. No published system was checked against these conditions; the tests above are for section 2 only.

**`nat_rank` [Lean], natural sums.** Each x has a finite multiset of blocks, given by exponents in the system. If
1. a call takes one block with exponent c and puts finitely many blocks with exponents of rank below that of c in its place,
2. every block can be worked on: for each call v of c and each n some call leaves n blocks of exponent ≥ v, or one of greater exponent (and if c = 0, the block can be removed),

then rank x is the natural sum of the ω^rank(c). Again the number of copies may depend on everything.
*Example:* the hydra (ordered or unordered trees) where any head may be cut, n+1 copies one level up. Blocks are the subtrees at the root. If a call v of c comes from a cut deeper inside c, one uses: either c has a head at its root, and cutting this one gives copies of rank ≥ v; or rank c is a limit, and there is a greater call. [hand; sandbox: 26,364 cuts, trees with ≤ 8 nodes.] Names follow from `names_of_maps` with G = natural sum of p and ω^s. So the rank of the hydra with any head is that of its tree, as is known; what is added is the freedom in the number of copies.

## 5. Consequence for looking at a new system

One question decides: **can each element be taken apart by programs into elements of the same system, so that the rank is a computable function of the ranks of the parts and taking apart comes to an end?** Yes gives names; and if the ranks form an initial segment, names never come without it. Height does not enter: the test is the same for ε₀, Γ₀ and beyond, as long as the parts lie in the system itself. A formula in which parts are *larger* than the element (collapsing functions) is also covered by `names_of_maps`, if the parts are elements and chains end; no such system was looked at.

## 6. Open

1. A form of condition 2 in `phi_rank` that speaks only of elements, and a check for one of the three systems.
2. `read_iff` for systems that only span (outpost 12).
3. Whether "chains end" can be weakened to "chains end, or repeat an element": then a program would have to recognise an own argument, and one needs its index. Probably this gives nothing new.
