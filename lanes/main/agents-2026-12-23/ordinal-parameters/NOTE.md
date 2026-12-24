# Ordinal parameters: systems of facts about ordinals over fixed parameters

23 December 2026, Claude lane (Opus 5.6). Grades: [Lean] is in a library module, [hand] is argued here only, [source] is quoted from a paper, [open] is not known to me. Not audited. New modules `RoadCrossRootMainOrdPar{Press,Def,Copy,Main}.lean` (namespace `LogicUnity.CrossRepo.OrdPar`). No existing module is changed. Only <, +, products by ω^(ω^j) and the atom x = 1; no functions F, no moving maps.

## 1. Wrong, weak or missing

1. **Again a use of the calculus, not a needed one.** That solvability does not depend on the parameters, and that the normal forms are the same for all parameters, comes from a direct argument (`press_sol`, `pullN`) and the comparison of names. The calculus supplies only the finite search, that is, the program. See section 6.
2. **It probably follows from known theorems, in a stronger form** for all first-order formulas over + [hand, a sketch, not checked in detail]. See section 6.
3. The theorem holds for parameters from one class of ordinals. For others the answers differ, and the class cannot be enlarged (`good_max`).
4. The program is primitive recursive but not practical. I have not run it on an example.
5. Only systems, that is, existential statements without parameters inside quantifiers, are treated.
6. "Regular" is not needed for the club form: κ uncountable suffices. It is used only to show that the club is the largest one.

## 2. Statement

The systems are those of `ordinal-systems`. The first n variables are parameters.

- `Good α`: α = ω^(ω^ω·γ) for some γ ≠ 0. This is the C you expected.
- `Par n α`: α₀ < … < α_{n-1} are good.
- `SolP n S α x`: x solves S and has the values α_i at the parameters. `MinP`: a minimal such x, point by point.
- `valP α v`: normal forms in α: finite sums of terms ω^e and α_i·ω^e, with e = ω^k₁ + ω^k₂ + …, k natural numbers.

Everything is stated in mathlib's `Ordinal`, without iterates, filters or patterns.

## 3. The theorems [Lean]

| Statement | Name |
|---|---|
| **For all good α₀ < … < α_{n-1}: x is a minimal solution of S over α iff x is one of the finitely many normal forms `solsP n S` in α.** The list depends on n and S only | `minP_iff` |
| Below every solution there is a minimal one | `below_minP` |
| S is solvable over α iff the list is not empty; so solvability is the same for all good parameters, also in different universes | `solvP_iff`, `solvP_same` |
| The list and solvability are primitive recursive in n and S | `solsP_primrec`, `solvP_primrec` |
| Below every solution there is one with values below α_{n-1}·ω^(ω^(J+1)), if n > 0 and all j ≤ J | `pullP_lt` |

**What C is.**

| Statement | Name |
|---|---|
| α is good iff 1 < α and α is closed under x ↦ x·ω^(ω^j) for every j | `good_iff` |
| α is good iff every system with one parameter has the same answer over α as over a fixed good β | `good_max` |
| For uncountable κ the good ordinals below κ are a club (mathlib's `IsClub`) | `good_club` |
| The form with a club, one C for all systems and one program for all κ; minimal solutions lie below κ, and solvability in κ and in the ordinals agree | `club_form` |
| For regular uncountable κ, any club on which all systems with one parameter have constant answers lies inside C | `club_max` |

So the stronger form without κ and club holds, as you expected, and the club form is a corollary. No hypothesis is a large cardinal.

**Small examples** [hand]: "α < y" has the minimal solution y = α + 1. "α + y = y" has y = α·ω. "y + z = α" has two, (0, α) and (α, 0). "y·ω = α" has none; over the ordinal ω^(ω^ω + 1), which is not good, it has one.

## 4. Proof

1. **Pulling down with fixed points** (`pressB`, `press_sol`). The exponents of the parameters are the multiples b_i = ω^ω·γ_i of ω^ω. Write each exponent as b + e' with b the largest of 0, b₀, …, b_{n-1} below it, and press e' as in `ordinal-systems`. The parameters stay fixed, nothing goes up, and all new exponents are b_i + f or f with f < ω^(J+1). So the new solution is a normal form in the parameters (`pullN`).
2. **Names do not see the values of the parameters.** Order, + and ·ω^(ω^j) of names are computed from the names (`cmp_ord`, `nrm_ord`, `ord_mul` of `ordinal-systems`).
3. **One list for all** (`minP_sd`), next section.

## 5. Which theorem of the level is used (your question 3)

Minimal copies over fixed seeds were not in the library, but they reduce to ordinary minimal copies. The pattern `datP n S` says in addition that the first n points are closed, not 0, not 1, and increasing. Its copies over ℕ are the solutions whose parameters are any increasing seeds (`isCpP`).

- **`min_std` [Lean]: in a minimal copy the parameters are exactly the seeds 0, …, n-1, and no other seed occurs.** So minimal copies are the same as minimal solutions over fixed seeds.
- Then `minCop_iff` and `minCop_primrec` of `MeasExp` give the list and the program. `isCp_iff` and `tst_iff` give the tests.
- The fact "closed" of the patterns is used here, unlike in round 4. The theorems on finite closed sets (`in_hull`, `lab_front`, `minY`) are not.

## 6. The sceptic's question

- **Direct proof.** Steps 1 and 2 of section 4 give independence and "minimal solutions are normal forms in α, the same for all α". Step 1 is direct in Lean; step 2 is proved in the library through iterates, but `two_lt` of `ordinal-systems` shows the direct way. Finiteness of the list then follows because every set of n-tuples of ordinals has only finitely many minimal elements [hand]. Only the program needs a bound for the number of terms and coefficients, which the calculus supplies. A direct proof would need the same search bound; I have not written it.
- **Known theorems** [hand, sketch]. The products are definable from + (`mul_def`). First-order statements over ⟨ω^ξ; +⟩ become weak monadic second-order statements over the exponents ⟨ξ; <⟩; this is the way by which decidability is derived from Büchi's theorem in Bès and Choffrut [source: https://arxiv.org/abs/1803.01418]. Good parameters cut the exponents into intervals whose lengths are nonzero multiples of ω^ω. Büchi showed that the monadic theory of a countable ordinal depends only on a small part of it, the ω-tail [source: Büchi 1973, Theorem 4.9, as quoted in "Covering of ordinals", https://arxiv.org/abs/0911.4792]; so these intervals should all look alike. That would give independence of the parameters for all first-order formulas over +. I have not checked the step for weak monadic logic and uncountable intervals, nor opened Büchi's paper.
- **What could need the calculus?** For ordinals with + and these products I think no theorem does, because normal forms describe these structures completely and Büchi's method decides more than systems. A theorem that needs it would have to speak about something normal forms do not describe, above all the measure itself; that is close to row 22 of the blocked list, and I have not pursued it.

**No claim of novelty.** The literature search was brief.

## 7. Checks

Official build through `tools/build.sh`: exit 0, 4051 jobs (`scratch/build-summary-1.log`). Axioms: 75 declarations in the four modules, only propext, Classical.choice, Quot.sound (`scratch/AxPar.lean`). No `sorry`, no `native_decide`. leanchecker: exit 0 on the four modules (`scratch/kernel1.log`, peak 3.8 GB).

## 8. Suggested changes to ROADMAP.md

- Under "use in a proof", after the sentence on `ordinal-systems`: "With parameters α₀ < … < α_{n-1} of the form ω^(ω^ω·γ), γ ≠ 0, the minimal solutions are finitely many fixed normal forms in the parameters, listed by one program (`minP_iff`, `solsP_primrec`); below an uncountable κ these ordinals are a club, for regular κ the largest one with this property (`club_form`, `club_max`). Again a use, not a needed one."
- "Statements about ordinals with + and x·ω^(ω^j) are not expected to need the calculus [hand]." So the item "a proof that needs the calculus" stays open, and this line of targets should end here.

## 9. Next target

Round 5 is done; I pause. I propose no further target on ordinal systems. If one is wanted: the sketch in section 6 as a theorem, "for first-order formulas over + the truth value does not depend on good parameters". It would be about Büchi's theorem, not about the calculus.
