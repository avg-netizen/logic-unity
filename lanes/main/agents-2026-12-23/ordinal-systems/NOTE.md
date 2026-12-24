# Ordinal systems: finite systems of facts about unknown ordinals

23 December 2026, Claude lane (Opus 5.6). Grades: [Lean] is in a library module, [hand] is argued here only, [source] is quoted from a paper, [open] is not known to me. Not audited. New modules `RoadCrossRootMainOrdSys{Def,Press,Bridge,Pull,Copy,Main,Prog,Defin}.lean` (namespace `LogicUnity.CrossRepo.OrdSys`). One existing module is changed, as allowed: the row `sds` in the table of `RoadCrossRootMainBench.lean`.

## 1. Wrong, weak or missing

1. **It is a use of the calculus, but not a needed one.** The bound has a direct proof by normal forms (`pull_down`) that uses no iterates. Solvability was already decidable by known results: the products x·ω^(ω^j) are definable from + alone (`mul_def`) [Lean], and the first-order theory of ⟨ω^ξ; +⟩ is decidable for every ξ (Büchi) [source]. See section 6.
2. **The candidate (a) is half wrong.** There need not be a least solution: "not x + y = z" has none (`no_least`) [Lean]. The bound ω^(ω^ω) is right for all systems together. For one system it is too large: ω^(ω^(J+1)) suffices if all j are at most J, and this is best possible.
3. That there are only finitely many minimal solutions is no achievement of the calculus: it holds for every set of n-tuples of ordinals [hand; Dickson's lemma for well-orders]. The content is that a program lists them.
4. **The proof does not go through closed sets.** `in_hull`, `lab_front` and `minY` are not used. What is used is the older level with + and x·ω^(ω^j) (`MeasExp`), mainly its list of minimal copies.
5. The programs are primitive recursive, but not practical: they search all tuples of names up to a very large size. I have not run them on an example, and there is no statement on complexity.
6. The atom x = 1 was added to the candidate's list. The proof that the bound is best possible does not use it.
7. "Definable" in `mul_def` is a Lean definition (`IsMul`) that visibly uses only +, < and quantifiers over ordinals. First-order formulas as objects, and the decidability of the full theory, are not formalized.

## 2. The systems

`Atom`: x < y; x + y = z; x·ω^(ω^j) = y for a given number j; x = 1. `Sys`: a finite list of atoms, each with a sign (true or false). `Sol S x`: the ordinals x₀, x₁, … satisfy S, with +, · and ω^ of mathlib's `Ordinal`. `Upto S J`: all j in S are at most J. `MinSol S x`: x is a solution and no other solution is below it, point by point.

Products x·y = z of two unknowns are left out: x is a natural number iff 1 + x = x + 1 (`nat_iff`) [Lean], so every polynomial equation in natural numbers would be a system, and solvability would be undecidable (Hilbert's tenth problem) [hand, from the known theorem].

## 3. The theorems [Lean]

| Statement | Name |
|---|---|
| Below every solution, point by point, there is one with all values below ω^(ω^(J+1)), if all j ≤ J | `pull_down` |
| For every J and δ < ω^(ω^(J+1)) there is a solvable system with all j ≤ J, each of whose solutions has a value ≥ δ | `bound_sharp` |
| ω^(ω^(J+1)) < ω^(ω^ω), so ω^(ω^ω) is a bound for all systems | `small` |
| "not x + y = z" is solvable and has no least solution | `no_least` |
| The minimal solutions are exactly the members of the finite list `sols S` | `minSol_iff` |
| Below every solution there is a minimal one | `below_min` |
| The minimal solutions lie below ω^(ω^(J+1)) | `minSol_lt` |
| S has a solution iff `sols S` is not empty; the universe does not matter | `solv_iff` |
| `sols` and "S has a solution" are primitive recursive | `sols_primrec`, `solv_primrec` |
| x·ω^(ω^j) = y is defined from + and < | `mul_def` |

No hypothesis is a large cardinal or anything beyond Lean's axioms.

**Small systems by hand.** Large gaps are forced by chains: x₀ + x₀ ≠ x₀ and x_{i+1} = x_i·ω^(ω^J) for i < k give x_k ≥ ω^(ω^J·k) (`chain_ge`); the supremum over k is ω^(ω^(J+1)). "not x + y = z" has the three minimal solutions (0,0,1), (0,1,0), (1,0,0) [hand].

## 4. Proof of the bound

Write the values as sums of powers of ω and collect the finitely many exponents e. Among exponents only the order and the maps e ↦ e + ω^j matter. Write e = ω^(J+1)·a + f with f < ω^(J+1). Replace the finitely many a by their numbers 0, 1, 2, … and ω^(J+1) by ω^J·N with N large (`press`). This keeps the order and the maps with j ≤ J, never goes up, and lands below ω^(J+1).

## 5. The bridge and what the calculus does

Let X be a linear order and φ: X → ordinals strictly increasing. Seed i becomes ω^(ω^ω·(1+φ i)), as you guessed. Then [Lean]:

| Statement | Name |
|---|---|
| Comparison and equality of names are those of the ordinals | `cmp_ord`, `nrm_ord` |
| Joining names is +, the product of names is ·ω^(ω^j) | `ord_append`, `ord_mul` |
| If φ is onto β, the names give exactly the ordinals below ω^(ω^ω·(1+β)) | `ord_onto`, `ord_lt` |
| A tuple of names is a copy of the pattern of S iff its ordinals solve S | `cop_ord` |

So for a well-order X, N(X) with these operations is an initial segment of the ordinals with their own arithmetic.

- **The calculus alone** proves: a system with a solution of any size, in any universe, has one below ω^(ω^ω·(1+ω)) (`solv_calc`, by `occ_infinite`). This bound is weaker than the direct one, and it says nothing about "below the given solution".
- **For the list** the theorems used are `minCop_iff`, `minCop_primrec` and `isCp_iff`. They supply a bound for the number of terms and coefficients, which `pull_down` does not give.

## 6. The sceptic's question

*Is there a direct proof by normal forms that is as short?*

- **For the bound: yes, and it is better.** `Press` and `Pull` need only sums of powers of ω, and give the best bound with "point by point below". `solv_calc` gives less.
- **For solvability: it was known, in effect.** For x ≠ 0, x·ω^(ω^j) is the least ω^f > x with f a nonzero multiple of ω^j. These f are found by going to limits j times, so the relation is first-order over + (`mul_def`). Decidability of the first-order theory of ⟨ω^ξ; +⟩ is due to Büchi, as quoted by Bès and Choffrut [source: https://arxiv.org/abs/1803.01418]; Cachat gives a proof by tree automata for ω^(ω^i), i < ω, with a complexity bound [source, read through a summary of the page only: https://ar5iv.labs.arxiv.org/html/cs/0610166]. With the bound of section 3, solvability in the ordinals is a sentence over ⟨ω^(ω^ω); +⟩ [hand]. That argument decides all first-order questions, not only systems.
- **For the list of minimal solutions:** a direct proof would have to bound terms and coefficients too. That is the same small-model argument as in the calculus; I have not written it out and do not claim that it is longer.
- The contrast is multiplication by ω from the left: the first-order theory of ⟨ω^ω; +, x ↦ ωx⟩ is undecidable (Choffrut, quoted in the same paper by Bès and Choffrut) [source].

I found no source that treats these systems with ·ω^(ω^j) directly, and looked only briefly. **No claim of novelty.**

## 7. Checks

Official build through `tools/build.sh`: exit 0, 6942 jobs (`scratch/build-summary-2.log`). Axioms: 179 declarations in the eight modules, only propext, Classical.choice, Quot.sound (`scratch/AxOrd.lean`). No `sorry`, no `native_decide`. leanchecker: exit 0 on the eight modules and `RoadCrossRootMainBench` (`scratch/kernel1.log`, peak 3.8 GB).

## 8. Suggested changes to ROADMAP.md

- Under "use in a proof": "A theorem on ordinals is proved with the calculus of + and x·ω^(ω^j): the minimal solutions of a finite system are listed by a program (`minSol_iff`, `sols_primrec`). It is a use, not a needed one: the bound has a shorter direct proof (`pull_down`), and solvability follows from Büchi's theorem because these products are definable from + (`mul_def`)."
- So the item "use in a proof" should stay open in the sense "a proof that needs the calculus".

## 9. Next target

Systems with a parameter. Fix a system S(α, y) and a regular uncountable κ. Claim to test: there is a club of α < κ on which solvability of S(α, y) is constant, and on which the minimal solutions are given by finitely many fixed normal forms in α. The statement mentions neither iterates nor patterns; one seed plays the part of α. The sceptic's question is the same there, and a direct proof may again be shorter. It uses no functions F, but you should compare it with row 22 of the blocked list before assigning it.
