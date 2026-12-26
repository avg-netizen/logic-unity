# Foothills B, seventh round: Γ₀ proved; values for larger jumps from the rule (16); unlimited and limited jumps mixed (17)

Lane B, 26 December 2026. No safeguard stop. General systems only, one row of letters, no tapes. Read with `NOTE-6.md`.

> **Correction, 26 December, tenth round (`NOTE-10.md`).** Everything here for **finite m ≥ 2** falls: each such bound gives the words 0 N the same rank as no bound [Lean]. This concerns verdict 3, the rules of section 2 for r ≥ 1 with m ≥ 2, and two lines of the table in section 3. Γ₀, m = 0, m = 1 and mixtures of "no bound" with 0 or 1 stay.

## Verdict

1. **Proved [Lean]: for m = 1 and jumps ≤ 2 the ranks end exactly at Γ₀**; the word 0 3 has rank Γ₀. Module `RoadFootGamma`.
2. **m = 1, all jumps: the formula now has no error** [computed; reasons by hand]. It was derived from the rule before the test. No wrong pair, no double value, no missing term, also for letters not tried before. The two wrong pairs of round 6 are gone.
3. **m ≥ 2: failed again.** Smallest wrong pair (0,3,4,2,5,5,5) < (0,3,4,2,5,6), for m = 2 and m = 3. The cause is known (end of section 2); not repaired, as ordered.
4. **Outpost 17: yes, there are steps between Bachmann–Howard and ψ₀(Ω_ω).** If the kinds 1, …, K go down without a bound and all others over at most m points, the ceiling is the ladder of round 6 with Ω_(K+1) in place of Ω: ψ₀ of a tower of m+1 letters Ω_(K+1) with ω on top [computed for m = 0, 1 and K = 1, 2].
5. **At least, only the number of unlimited kinds counts, not which ones** [hand; single calls checked by program]: with K unlimited kinds, wherever they lie, the ceiling is at least ψ₀(Ω_(K+1)); with infinitely many it is at least ψ₀(Ω_ω).

## 1. Γ₀ [Lean]

Words with jumps 1 and 2 are written as forests: `n S X` is S and then a point of jump 1 with contents X, `d S X` the same with jump 2. `c Z k` is the call with k+1 copies. That `c` is the rule on words was checked by program (`scratch/gammacheck.py`; 1,197,848 calls, length ≤ 9), not proved.

* **From above** (`V`, `V_c`, `Ve_G`): each forest gets two ordinals below Γ₀, a value V and an index e. V(S 1(X)) = V(S) + ω^V(X); V(S D(X)) is a value of φ_e(X) after V(S). V falls with every call. These values are larger than the ranks; that does no harm.
* **From below** (`G_self`): let q be a lower estimate of the rank (see below), and say X reaches e if, for every S, q(S D(X)) is at least the first value of φ_e after q(S). Every X reaches 1, also the empty one (`G_one`); D(X) after R reaches one more than R (`G_d`); D(1(Y)) adds the value of Y (`P_n`). So if X contains a D, then **D(X) reaches its own whole value**. This is w ↦ φ_w(0).
* `rank_top`: the word 0 3, with the calls 0 2 4 … 2k, has rank exactly Γ₀. `rk_lt_gamma`: all forests with jumps ≤ 2 are below.

A trick worth knowing: `q` counts +1 only when a leaf of jump 1 without neighbours is taken away, and otherwise passes to the supremum of the calls. It lies below the rank and is continuous by definition; with the rank itself the limit steps would need the monotony in the contents.

## 2. Larger jumps: what the rule says (written before the test)

A point of *kind* i has jump i+1. A leaf of kind i goes up from its parent, over points of kind ≥ i, at most m of them, and copies from the point c where it stops; the copy has kind i−1 in the place of the leaf. Points of kind 0 have countable values. Let g be the nearest point of kind 0 below, p₁, …, p_d the points between g and the point E in question, r = m − d.

**(a) Contents of a point of kind 0, read from left to right.** t is the value of what stands before.
* A child of kind 0 with contents X: t + ω^(value of X).
* A child of higher kind with exponent Y: **the next ordinal after t in the class K(Y)**, K(Y) = {ψ₀(Z) : Z a multiple of ω^Y}. *This is "counting on".* If Y contains countable ordinals v, then no element of K(Y) lies below v. The element v itself is allowed only if v stands at the very end of Y, occurs nowhere else in it, and lies in K(Y with Ω in place of v): the diagonal, as φ_v(0) = v for v = Γ₀. In all other cases one counts on from the greatest v, not from t.

**(b) Exponent of a point E of kind i with contents R.** κ = the least of i and the kinds of p₁, …, p_d. E is *held* if i > κ: then a leaf in its place does not get to g, but stops at the nearest p_l of kind < i.
* r = 0: Y = Ω·κ + v. If E is not held and R has only points of kind 0, v is the sum of their values. Otherwise v is the value of the contents of p₁, cut off after E(R), as contents of a point of kind 0 (of R itself if m = 0). Reason: every leaf in E(R) finds the same c there, and what is reached is the fixed point.
* r ≥ 1: Y = base + the children in order, one step deeper.
  - Not held: base = Y_r(i), as in NOTE-6.
  - **Held: the base is one unfolding.** The leaf becomes a point of kind i−1 with the contents of p_l, in which E stands again one step deeper. So base = exponent of that point, with E inside treated in the same way; at r = 0 the unfolding stops with Ω·κ + v, v the value of the contents of p₁ cut off after the leaf E.

What was wrong in round 6: the sum of all exponents was put under one ψ₀ and repaired afterwards, where (a) must be applied at each child; and for m ≥ 2 the contents of p₁ were not cut off after E on the deeper levels.

### The test, once

`scratch/ladder2.py`, `onto2.py`. Before it the program was run on cases known to be right (0 3 with m = 1, 2, 3; 0 4 with m = 0, 1).

| Start | m | Length | Words | Order wrong | Terms (signs) | Missing |
|---|---|---|---|---|---|---|
| 0 5 | 1 | ≤ 7 | 57,912 | 0 | 585 (≤ 6) | 0 |
| 0 6 | 1 | ≤ 7 | 180,006 | 0 | 586 (≤ 6) | 0 |
| 0 7 | 1 | ≤ 6 | 45,284 | 0 | 158 (≤ 5) | 0 |
| 0 4 | 1 | ≤ 8 | 81,905 | 0 | 578 (≤ 6) | 0 |
| 0 4 | 2 | ≤ 8 | 84,533 | **405**, all of length 8 | | |
| 0 4 | 3 | ≤ 8 | 84,982 | **419**, all of length 8 | | |
| 0 5 | 2 | ≤ 7 | 59,607 | **470**, all of length 7 | | |
| 0 5 | 3 | ≤ 7 | 59,902 | **503**, all of length 7 | | |

For m = 1 all values are in normal form and different. The runs 0 5 (≤ 7) and 0 4 (≤ 8) contain words of round 6, the two wrong pairs among them; 0 6 and 0 7 are new.

**Why m ≥ 2 fails [hand].** Take a point E at r = 1 with a point of kind 0 above it at the end: E(R 0). It calls E(R), E(R) E(R), E(R) E(R) E(R), …. The countable v deep inside each copy is the value of everything *before* it, so v grows from copy to copy. My formula takes v once and adds 1. So the trailing points of kind 0 must act on v and not on the exponent. For m = 1 this cannot happen: there E stands at r = 0 and v is the value of the whole. The same cause gives the smallest wrong pair with jumps ≤ 2: (0,2,4,6,8,4,6,8) < (0,2,4,6,8,5), m = 2, which the formula of round 6 had right. So neither formula contains the other.

## 3. Some jumps without a bound, the others with one

**The rule.** m may depend on the kind i of the leaf. Unlimited kinds go down to the first point of smaller kind, as in Buchholz's case.

**The values** (`scratch/mixed.py`), for unlimited kinds 1, …, K and at most m points for the rest: read what stands above a point of kind ≤ K by the rules (a), (b) of section 2, with Ω_(K+1) in place of Ω and kinds counted from K. Below that take ψ_K, …, ψ₀ as in Buchholz's case. *Reason:* a leaf of kind > K never gets past a point of kind ≤ K, so the points of kind K play for it the part that the points of kind 0 play in round 6.

| K | m | 0 N (first ones) | Ceiling |
|---|---|---|---|
| 0 | 0 / 1 | 0 3: φ₂(0) / Γ₀ | ψ₀(Ω^ω) / ψ₀(Ω^Ω^ω) |
| 1 | 0 | 0 3: ψ₀(Ω₂), Bachmann–Howard; 0 4: ψ₀(Ω₂²); 0 N: ψ₀(Ω₂^(N−2)) | ψ₀(Ω₂^ω) |
| 1 | 1 | 0 4: ψ₀(Ω₂^Ω₂); 0 5: ψ₀(Ω₂^Ω₂²) | ψ₀(Ω₂^Ω₂^ω) |
| 2 | 0 | 0 4: ψ₀(Ω₃); 0 6: ψ₀(Ω₃³) | ψ₀(Ω₃^ω) |
| K | m ≤ 1 | 0 (K+2): ψ₀(Ω_(K+1)) | ψ₀(tower of m+1 letters Ω_(K+1), ω on top); ~~any m~~ |
| K | finite m ≥ 2 | 0 N: ψ₀(Ω_(N−1)) | ~~ψ₀(Ω_(K+2))~~ ψ₀(Ω_ω) |

The last two lines are computed only for m ≤ 1, K ≤ 2; beyond that they are the pattern.

*Test:* 0 4 with K = 1, m = 0 (length ≤ 8): 76,201 words, 0 wrong, 1,928 terms with ≤ 6 signs, 0 missing. 0 4 and 0 5 with K = 1, m = 1 (≤ 7): 14,662 and 59,451 words, 0 wrong, 0 missing. 0 5 with K = 1, m = 0 (≤ 7): 51,288 words, 0 wrong, 6 of 2,211 terms missing (for 0 4 the same six appear at length 8). 0 4 and 0 5 with K = 2, 0 6 with K = 2 (≤ 6): 0 wrong, 0 missing. The first run gave the right order but terms not in normal form, since ψ₀(ψ₁(Z)) = ψ₀(Z) was not used; I corrected this way of writing once, the order was right before.

**Only the number counts, from below [hand].** Let the unlimited kinds be i₁ < i₂ < … < i_K, the others arbitrary. Let a kind k of the wholly unbounded system with kinds ≤ K be represented by any kind in [i_k, i_(k+1)), with i₀ = 0. Then each call there is imitated here:
1. A last letter a of kind ≥ 1 can be lowered to a − 1: the first copied letter is a − 1, and the letters behind it can be taken away (calls with one copy). So the leaf comes down to kind i_k exactly.
2. This leaf is unlimited. It passes the same points and stops at the same place, because the intervals keep the order.
3. The new point has kind i_k − 1, and this represents k − 1. All other points keep their kinds.

So the ranks here are at least those there. The unbounded system with kinds ≤ K has the ceiling ψ₀(Ω_(K+1)). 200,000 random calls agree (`scratch/blocks.py`).

*From above:* open. If the unlimited kinds are 1, …, K, the ceiling is below ψ₀(Ω_(K+2)) by the table. If they lie elsewhere I expect the same, but have neither a formula nor a proof. It would follow from "less reach never gives more rank", which looks obvious and which I cannot prove.

## Open

* **16, rest:** m ≥ 2, with the hint at the end of section 2.
* **18. Less reach, less rank.** If the bounds are lowered, does every rank become smaller or stay the same? With it, the ladder of section 3 holds for any set of unlimited kinds.

**Weak points.** Sections 2 and 3 are computed and by hand, no second reader. "0 N has this rank" rests on the values being the ranks; that is proved only for m = 1 and jumps ≤ 2. I did not look for the mixed systems in print.
