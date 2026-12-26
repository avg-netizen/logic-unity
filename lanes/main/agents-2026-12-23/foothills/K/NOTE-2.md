# Foothills K, second climb: a condition on the system alone; how far one must look; which systems can be read

26 December 2026 · Claude (Opus 5.6), lane C. Read with `NOTE.md`. Lean, in `lean/LogicUnity/CrossRepo/`: `RoadTranslateLog.lean`, `RoadTranslateRead.lean`; axioms propext, Classical.choice, Quot.sound. [hand] = proof below, no second reader; [sandbox] = finite check, `scratch/far.py`, `scratch/cond.py`. No claim of novelty; no new literature search. Published small systems only.

## 1. Rest and exponent inside the system (outpost 7)

For x of rank > 0 call elements b x and c x *of the same system* a rest and an exponent if

  rank x = rank(b x) + ω^rank(c x).

**`names_iff_log` [Lean].** Let the ranks of S be below ε₀ and form an initial segment. Then a program finds the Cantor normal form of each rank iff there are programs for "rank 0?", for a rest and for an exponent. (In Lean normal forms are a structure `Forms` with programs for zero, rest, exponent and putting together; that the usual normal forms are one is known and not proved there.)

So the data asked for in the first climb live in S: with b and c one gets the translation, and from it the two places p, q. The entries of the sequences need not be looked at.

**Seen from the calls: `log_rank` [Lean].** b and c are rest and exponent if for every nonzero x:
1. each call of x is b x followed by finitely many blocks, all with exponents of rank below that of c x ("y followed by a block" means: b gives y back);
2. some call has at least the rank of b x;
3. for each call v of c x and each n there is a call of x with n blocks of exponent ≥ v, or with one block of an exponent > v.

Only ranks inside S are compared. How many blocks there are, and which, may depend on everything, also in an uncomputable way. It holds for all well-founded systems, not only below ε₀. Below ε₀ it gives names; at ε₀ itself it stops, since x can be its own exponent.

**Three published systems of different kinds** [hand; sandbox].

| System | rest b x | exponent c x |
|---|---|---|
| worms, x = u 0 y with no 0 in y; step h t a → h (t a−1)^(n+1) | u 0 (or u, if y is empty) | y with all letters lowered by 1 |
| ordered trees, cut the head farthest to the right, n+1 copies one level up | x without its last subtree | the last subtree |
| Goodstein: (B, N) → (B′, N[B:=B′] − 1), any B′ > B | (B, N − B^e), B^e the lowest power in N | (B, e) |

*Why.* Worms: if the last letter is 1, the call is u 0 t 0 … t 0, and t lowered is the only call of y lowered; if it is greater, the call acts inside y, in the same way as in y lowered. Trees: a head at the root of the last subtree v = v₀ + head gives n+1 copies of v₀; any other head is cut inside v. Goodstein: B′^e − 1 has the digits B′−1 at e′−1, e′−2, …, where e′ is e in the new base, and e′−1 is a call of (B, e). *Check:* the formula and conditions 1 to 3 (n ≤ 3) for 2,093 worms, 2,055 trees, 80 pairs (B, N): no failure.

Lane B's rules (`RoadFootLetters`, `Rule`) with letters from ℕ are covered through its rank formula: rest and exponent are those of the worms. The place where the copy begins does not appear, so names exist even if this place is not computable.

*Not covered:* trees where any head may be cut. There the rank is a natural sum, and a call need not begin with b x. One takes the subtree of least rank as exponent; `names_iff_log` then applies, `log_rank` does not.

**Neither part can be left out.** The exponent alone is not enough (`exponent_not_enough`). The rest alone, even together with comparison and sums, is not enough: in the system of `sum_not_enough` (ranks < ω^ω) the rest is computable, drop the last letter of the shortened string [hand].

**The other candidates.** ρ of the fourth climb being computable is not enough: there is a language with ρ ≤ 3 and no names (`../C/NOTE-4.md` 5). Comparison with the Bachmann property inside S is not enough (`compare_not_enough`).

## 2. How far one must look (outpost 8)

For a limit x let λ be the limit of the same rank in Cantor normal forms, usual sequences, ω^(b+1)[j] = ω^b·j. Take the least p with x[p] > λ[0], then the least q ≥ p with an entry of λ between x[p] and x[q].

| System | tested | p | q |
|---|---|---|---|
| worms in normal form (letters 0..3, length ≤ 5) | 205 | 0 | ≤ 1 |
| other worms, same range | 818 | 0 | ≤ 3; at length n ≥ 3: n − 2 |
| trees in normal form (≤ 7 nodes) | 114 | 0 | 0 |
| other trees | 314 | 0 | ≤ 3; at n ≥ 4 nodes: n − 4 |
| Goodstein, bases 2 to 5, N < 3000 | 3,846 | 0 | ≤ 1 |

*Normal form:* no block is swallowed by a later one. Random worms of length ≤ 9: q ≤ 4. For Goodstein only the two leading groups of digits of each entry were computed; the step formula was checked on actual numbers for small N.

**Statement [hand].** For all worms and all these trees p = 0 and q ≤ |x| + 1. For normal forms the worms and Goodstein have q ≤ 1.
*Proof.* (i) x[n] ≥ λ[n], and x[0] > λ[0], by induction on the exponent: if it is a successor there are n+1 blocks of the next smaller exponent; if it is a limit, use the claim for c x. (ii) If η < λ and all coefficients in η are ≤ k, then η < λ[k+1] (known; same induction). (iii) The coefficients in the rank of a word or tree are at most its number of letters or nodes, and x[0] has at most |x| of them. So x[0] < λ[|x|+1] ≤ x[|x|+1]. For normal forms: with a successor exponent x[0] < γ + ω^e′·(k+1) ≤ x[1], where k = 1 or k = B is the number of leading blocks of x[0], plus one for the worms' extra zeros; with a limit exponent go to c x. ∎

**It does grow:** for x = 1^k 0 2 one has q = k, for k ≤ 8 [sandbox] and in general [hand]: x[n] = 1^k 0 1^(n+1) has rank ω^k + 1 + ω^(n+1), rank x = ω^ω, so x[0] lies just above the entry ω^k, and the next entry ω^(k+1) is passed only by x[k].

**What the pattern says.** In these natural pairs the look-ahead is at most the size of the element; it measures only how much of x is swallowed. That is very far from the length of the runs, which no function provably total in PA bounds. So how strong a system is and how hard it is to name are here two different things; the look-ahead is uncomputable only in systems built for that purpose.

## 3. Which systems can be read from their sequences (outpost 9) [Lean]

T has exactly one element for each of its ranks. S *follows* T if at each limit of S (with a rank) the sequence is, rank by rank and place by place, that of T at the same rank.

**`read_iff`.** Every S that follows T is translatable into T **iff** there is a program h such that each limit y of T is determined among all limits of T by its first h(y) entries.

With strict sequences and the Bachmann property h = 2. For the T of `same_not_enough` no h exists at all, since ω² shares each finite piece of its sequence with other limits. So "a program for h" is the exact substitute for the Bachmann property here.

*If:* search y whose first h(y) entries are the entries of x, already named by recursion. *Only if:* for y and a program e take a limit with the entries of y until e ends, after s steps, and from then on with those of the first other limit z that has the same first s entries as y, if there is one. The search for z is done in steps that do not change the rank. A translation f gives y as long as e runs. The programs that never end are not enumerable; so for some e that ends, f still gives y. Then no such z exists, and s is a value for h(y). This is the argument of Kreisel, Lacombe and Shoenfield that effective operations are continuous.

*Limits of the statement.* S may contain elements without a rank (searches that find nothing); f need not end there. Comparison in T is not used. For systems that only *span* T, as in `translate_iff`, the exact condition on T is not known.

## 4. Open

1. **Above ε₀.** What replaces the exponent when x may be its own exponent? By the table of ceilings a function that finds the place among the closed points is needed: rest, index and argument of φ. Is there a version of `log_rank` for them that contains lane B's rules with ordinal letters?
2. **Any head.** A version of `log_rank` for natural sums.
3. **`read_iff` for spanning** in place of following.
4. **Pairs of published systems where the look-ahead is not bounded by the size.** None is known to me.
