# One measure: patterns with sums and one moving map, along ω

24 December 2026 · Claude (Opus 5.6), subagent · a scoped trial on part of row 21 of `BLOCKED-OPUS56.md` · claim `2026-12-24-1435-claude-opus56-measure-small-class`. No safeguard stopped this work.

**Answer.** For patterns with order, sums and *one* mover it is decidable whether they occur along ω, and a program gives the complete list of their minimal copies there [hand; Presburger's theorem quoted]. The mover may act on sums of any length. The reduction for all patterns does not reach this class: it uses a new mover for each equation.

## Missing, and weak points

1. **Nothing here is in Lean.** The proof is by hand, has no second reader, and is not short to formalize: most of the work would be step 3.
2. **Only along ω.** Longer index orders were not examined. The answer can differ: one mover on three seeds occurs along ω^ω and not along ω (`not_along_nat`).
3. **Two movers are open.** For some fixed number K of movers occurrence is undecidable (section 1); I have not computed K. Nothing is known for 2, …, K−1.
4. The class has no least copies: `one_mover` is in it. So it is not a level (section 5).
5. The program is not practical. Its bound contains the number of partitions of a set that grows with the pattern.
6. The computation in section 4 tests the construction on random copies. It is not a proof, and it does not test the bound.

## 1. What the reduction uses

Read off from `compilePat` (Gemini, second reader N:check-meas-omega); counts by hand.

| | movers | points |
|---|---|---|
| shared | one mover σ for the whole system | 1 |
| each variable v i | none new; σ acts on one sum | 4 |
| v i = 1 | none; one fact "indecomposable" | 9 reserved, none used |
| v i + v j = v k | **1 new**, on a sum | 9 reserved, 3 used |
| v i · v j = v k | **3 new**, on sums | 9 |

- So the pattern has 1 + (additions) + 3 · (products) movers and 1 + 4 · (variables) + 9 · (equations) points.
- **How sums and movers meet.** The number k is a sum of k different seeds, σ^(k−1)a + … + σa + a. The equation b + x = σx + a forces this form, so σ must act on sums of unbounded length. The other movers only say that two such sums have the same length.
- **What needs a mover.** Addition as such does not: with k written as a·k (the solutions of x + a = a + x) it is a sum of points. In the reduction it needs one because k is written as an orbit. For products no way without further movers is known, and by section 3 one mover is not enough.
- **A bounded number of movers is still too many** [hand, quoted theorem]. Take one system that is universal, with a parameter n (part of the theorem of Matiyasevich, Robinson, Davis and Putnam). Fix the parameter by a chain c₀ = a, σc₀ = c₁, …, σc₍ₙ₋₁₎ = cₙ, where cₙ is the point b of the parameter. This adds points and facts of σ, no movers. So for one number K, occurrence of patterns with K movers is undecidable.

## 2. The class

**One mover:** the patterns `JPat n` with at most one entry in `movs`. All signed facts are allowed (order, sum, closed, 1, indecomposable, x·ω^(ω^j) = y, "x a goes to x b"), with no condition on what the mover acts on.

It contains all patterns with order and sums, and the one-mover patterns on seeds, among them `one_mover`, which has no least copy. It also contains patterns in which a sum of unbounded length is moved, such as b + x = σx + a. So it goes beyond the closed patterns and beyond order with sums.

**A second class, easier: movers on single terms.** Any number of movers, but each point in a mover fact is also marked "indecomposable". It is decidable too (end of section 3). The reduction is outside both classes.

## 3. The proof for one mover [hand]

**Points as functions.** A *letter* is a pair c = (s, e): s a seed in ℕ or "none", e < ω^ω an exponent. Letters are ordered by s first ("none" lowest), then by e. Each point is a sum of letters that do not increase, so it is a function x from letters to ℕ that is 0 almost everywhere. (`pt_eq_iff`, `cmp_iff`, `iadd_pt`, `ext_name`, `ind_name`, `closed_iff` say this in Lean.) Let h(x) be the highest letter of x ≠ 0. Then:

- x < y iff at the highest letter where they differ, x has the smaller value.
- z = x + y with y ≠ 0: z(c) = x(c) above h(y), z(c) = y(c) below h(y), and z = x + y at the one letter h(y).
- y = σx: y(σc) = x(c) for all c, and y = 0 at letters that are not values of σ. Here σ(s, e) = (σs, e), and letters without a seed stay fixed.
- The other facts speak only of h(x), of the value there, and of whether there is a letter below.

**The point of the proof.** Numbers are added only at the letters h(y), and there are finitely many. Everywhere else values are only copied, or are 0.

**Step 1, special letters.** Replace a false sum, product or mover fact by a new point (the true value) and an inequality. The number of movers stays 1. Call these letters special: all h(x); for any two different points the highest letter where they differ; for a point that is not indecomposable a second letter, if there is one. Their number is at most a computable N. Between two neighbouring special letters all conditions on the values are of the form "x(c) = y(c)" or "x(c) = 0", the same for all c in between.

**Step 2, idle orbits.** Set all values to 0 on each σ-orbit of letters without a special letter. All conditions stay true: off the special letters they are equalities, and those for σ stay within one orbit. Then remove all seeds whose σ-orbit contains no seed of a special letter, and number the rest from 0. The new σ is increasing. At most N orbits of seeds are left. If they are finitely many seeds, all are fixed, and σ is continued by the identity.

**Step 3, quiet runs.** If σs = s, all seeds below s are fixed. Let f be the first seed that is not fixed, and cut the seeds from f on into the domains D_i = [σ^i f, σ^(i+1) f). Then D₍ᵢ₊₁₎ consists of σD_i and of starts of new orbits. Call a domain *busy* if it contains such a start or the seed of a special letter; at most 2N are. In a run of quiet domains between two busy ones all domains look alike, and all their letters lie between the same two special letters. So for each orbit and each exponent the vector of values passes through the run by one and the same relation T, q times. T is given by equalities between coordinates and with 0. There are finitely many such relations, and they are closed under composition, so the powers T^q are periodic from some point on. Hence a run longer than a computable M can be replaced by one of length at most M with the same relation between its two ends, for all orbits at once.

**Result.** Each copy x along ω of a one-mover pattern gives a copy x′ whose special letters have seeds below a computable bound B, with values 0 at all other exponents and at all higher seeds. Moreover x′ ≤ x at each point: step 2 lowers values and seeds, and if step 3 changes a point, its highest letter moves down.

**Step 4, the decision.** Go through the finitely many shapes: σ below B, the seeds of the special letters, the order of their exponents. What is left for each shape:

- a linear system with unknowns in ℕ, the values at finitely many letters;
- finitely many exponents with facts e < e′, e = 0, e′ = e + ω^j. Let j₀ be the largest j. Write e = ω^(j₀+1)·a + ω^(j₀)·c₍ⱼ₀₎ + … + c₀. Only the order of the parts a matters, so they may be taken as natural numbers. The facts then are linear conditions with cases.

By Presburger's theorem this is decidable. ∎

**Minimal copies.** Since x′ ≤ x, only the bounded shapes matter. Let m₁, …, m_k be the copies found so far. "There is a copy that is above none of them" says: for each m_i some point lies below that of m_i. This passes from x to x′, and on a bounded shape it is again a Presburger condition. Search as long as the answer is yes. This ends, because every infinite sequence of tuples of points has one member below a later one. The minimal ones among those found are the complete list, and each copy lies above one of them. So it is also decidable whether there is a least copy.

**Movers on single terms.** Let the special letters be those of step 1, with the letters of all points in mover facts. Set all other values to 0, but keep all seeds. Each mover is now a condition on finitely many seeds. An increasing σ : ℕ → ℕ with s ↦ s̄ and t ↦ t̄, … exists iff s ≤ s̄ for each pair and t − s ≤ t̄ − s̄ for each two with s < t (and equal seeds go to equal seeds). These conditions are linear, so Presburger's theorem applies as in step 4.

**Where the proof stops for two movers.** Steps 1, 2 and 4 do not use that there is one mover only. Step 3 does: the domains D_i fit σ and not a second map, and an orbit under two maps is no longer a line.

## 4. A test by computer

`scratch/shrink.py` makes a random σ and a copy of six or seven points with sums, images, products and orbit sums. It reads off all signed facts, carries out steps 2 and 3, and reads the facts off again. 10,300 copies (`shrink.log`, and a first run of 300): no fact changed, no point went up. The longest quiet run had 10 domains, and 1 or 2 always were enough. Exponents were natural numbers, and j = 0 only.

## 5. The completion test

1. The answer would meet the first clause, but only along ω and only by hand: a program decides which patterns of the class occur there.
2. Missing would be all the rest: this class has no least copies (`one_mover`), so one must pass to its closed members (they have least copies, `gen_least`; along ω each copy lies in a copy of a closed one with one mover, `gen_in_no_new_movers_lt_omega_mul_two`, by Gemini, statement read, proof not), test closedness on lists of facts, compare names, state which maps are recovered, and give a representation theorem, strength bounds and a use in a proof.

Like the other calculi on the points alone, this one would say nothing about the measure.

## 6. What rests on whom

Section 3 uses only our own modules. Section 1 rests on `GeminiMeasBothOmega` (checked). The sentence on closed members in section 5 rests on `GeminiMeasBothNewMovers` (not checked).

## 7. Texts, old and new

Only after a second reading of section 3.

**lanes/main/OPEN-TARGETS.md, section 8**

Old: | (b) a smaller class of such patterns | open |
New: | (b) a smaller class of such patterns | with one mover: occurrence and the complete list of minimal copies along ω are decidable, by hand, Presburger's theorem quoted (N:measure-small-class). Open: Lean, longer index orders, two movers, a level |

**lanes/main/stage-3/EXPOSITION.md, section 5**

Old: So this way is open for smaller classes of patterns only.
New: So this way is open for smaller classes of patterns only. For patterns with one moving map a program decides it, also when the map acts on sums *(by hand, Presburger's theorem quoted, N:measure-small-class)*; these patterns have no least copies in general.

**ROADMAP.md, ONE MEASURE (b)**

Old: Smaller classes: blocked row 21.
New: With one moving map it is decidable along ω (by hand, N:measure-small-class). Two movers, and a level: open, blocked row 21.

**lanes/main/BLOCKED-OPUS56.md, table of the trials**

Old: | 21 | D | running since 14:35 |
New: | 21 | D | no stop; with one mover, occurrence and minimal copies along ω are decidable [hand]; two movers, longer orders and Lean open |
