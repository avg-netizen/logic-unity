# Compensation, lower half: are pure patterns of order n+1 no longer than patterns of order n with addition?

25 December 2026, Claude Opus 5.6 (subagent, lane C), claim `compensation-pure`. The other half is lane A's (`../compensation/`). Everything marked [Lean] uses only propext, Classical.choice and Quot.sound, and has no hypotheses beyond those named. No second reader yet.

## Result

The statement, the same as lane A's `RoadCompens.Lower n`:

> **L(n):** `canonicalAnswer (n+1) ≤ canonicalCoreType n true`. In words: the order type κ_{n+1} of the values of the pure patterns of order n+1 is at most the order type of the core of R_n⁺, the structure of order n with addition.

1. **L(1) holds** [Lean, `RoadPatMatAddOne.lower_one`, `lower_half_one`]. It was known from the literature by computing both sides. Here it follows from a new lower bound in our library, 1^∞ ≤ Core(R₁⁺) (`oneInf_le_mu`), and the older theorem κ₂ = 1^∞.
2. **L(2) is open.** Proved is a first part [Lean, `RoadPatMatAddTwo.below_H`]: the patterns of order 3 with value at most the wall H are not longer than Core(R₂⁺).
3. **L(n) follows from one condition, `Descent`, for every n ≥ 1** [Lean, `RoadPatMatAddGen.half_of_descent`]. It is also enough to bound the values of the matrices (0…0)(1…1)…(k…k) (`RoadPatMatAddSup.half_of_chains`).
4. **The obvious way is closed for every n ≥ 1** [Lean, `RoadPatMatAddMono.av_not_monotone`]: the order of the pure values is not the order of the least values with addition.

## What is missing

- L(n) for n ≥ 2. The method of result 1 needs an upper bound for κ_{n+1} by notations. For n = 2 none is known. The rules for comparing patterns of order 3 are incomplete (row 35), and whether they are cofinal below each value is row 33. Either would be a hypothesis here; I did not work on them.
- `Descent` is not proved, not even for n = 1. L(1) does not use it.
- The other half for n = 1 is not in our library. By `upper_one_iff` it is the equation Core(R₁⁺) = 1^∞, of which "≥" is now proved.

## 1. Notation

- For y ≠ 0 write y = δ + s, where s is the last term of the normal form. In R_n⁺: T₁(y, y′) says y′ = δ + v with s < v and s ≤₁ v. T₂ adds that the last term grows. T_k for k ≥ 3 adds ≤_{k−1} between the last terms. These are the relations of `../additive-lean/`.
- e(P) is the value of P in pure order. v(P) (`av`) is the least last point of a realization of P by T₁, …, T_{n+1} in R_n⁺. It exists and lies in the core, for every pattern code, not only for matrices (`tops_nonempty`, `av_mem`).
- C = κ₂; E is the least epsilon number above C; μ is the length of Core(R₁⁺) (`epsilonIntersectionMin`).

## 2. The case n = 1

**In the literature** both sides are computed. Order 1 is simple because the reach of each principal ordinal under ≤₁ has an explicit formula.

**Here** the pure side is taken from the library, and only 1^∞ ≤ μ is new. The older modules `HeightWilkenPattern*` prove the same bound for chains of ≤₂ in pure R₂: each term of Wilken's notation is played as a pattern, and a smaller term has a play with a smaller last point. The definition of a play works for any relations, so I used it with T₁ and T₂. Two lemmas had to be proved again:

- **Reflection** (`refl_map`). Let T₁(c, d). Then finitely many points between c and d have copies below c, above any given u < c, with the same relations to each other and to the anchors a with T₂(a, c). In pure order this also holds for points on both sides of c. Here it is false in general (section 3). The proof only needs it for points at or above c.
- **Lifting** (`cof_lift`). If T₂(c, d), then plays that are cofinal below c give plays that are cofinal below d. This is a change of the left summand: the points δ + p with p < s become δ′ + η + p, and s is smaller than the last term of d. In pure order this step needs the full strength of ≤₂.

So a chain of N+1 points for T₂ lies above Wilken's level N (`chain_lower`). Such chains exist inside the core, and Core(R₁⁺) is the set of ordinals below μ. Hence 1^∞ ≤ μ. ∎

## 3. Why values cannot be compared directly

Lane A named "e(P) < e(Q) implies v(P) < v(Q)" as the missing statement. It is false for every n ≥ 1:

- P: p₀ ≤₂ p₁ ≤₁ p₂ and p₀ ≤₂ p₂. P′: P with an isolated point on top.
- S: P with copies a ≤₂ b of p₀, p₁ below p₀; a and b are ≤₁ all later points.
- *Pure:* reflection below p₀ gives a covering of S with the last point of P. So e(S) = e(P) < e(P′). In Lean only e(S) ≤ e(P) is stated.
- *With addition:* each realization of S contains one of P with a smaller last point (`split_top`). Let c be the last point and s the last term of b. If c > b + s, then a, b, b + s is one. Otherwise subtract b from the three points above it. So v(P′) ≤ v(S).

A pattern can therefore be needlessly expensive with addition. One must choose good patterns for each value, as the standard matrices do.

## 4. The reduction

Let low(α) be the least v(Q) over all patterns Q with e(Q) ≥ α. It is weakly increasing.

- **`Descent`** on a set of values: for α < β in it, each Q of value ≥ β has some Q′ of value ≥ α with v(Q′) < v(Q). This says exactly that low is strictly increasing there (`descent_iff`).
- Then low embeds the values into the core, so L(n) holds. The same works up to any given value (`half_below`).
- Every pattern with k+1 points has at most the value of the matrix (0…0)(1…1)…(k…k) with n+1 rows (`value_le_chain`).

## 5. The case n = 2 up to H

Let T be the target of the first proper pair of ≤₃ in pure R₃. By Dot's theorems the walls with number below E lie below T·E, and wall number E is H, the first of a new kind. By result 1, C ≤ μ. So E < `firstIncomingLimit` < Core(R₂⁺), the last step by an older theorem. Hence all patterns with value at most H have value numbers at most E, which is less than Core(R₂⁺). This compares sizes only; it gives no map between patterns. There are further values above H: κ₃ is an epsilon number greater than E.

## 6. Program

`scratch/r1top.py` with `r1add.py`, n = 1 only: least realizations from a finite list of ordinals of R₁⁺, so all numbers are upper bounds and no run is a proof.

| Run | Patterns | Result |
|---|---|---|
| `log/p4.log` | 102 patterns with at most 4 points | low increases strictly on all values found; 3 patterns got no realization from the list |
| `log/p5s.log` | the patterns of section 3 and those they contain | finds the failure of section 3, and no failure of `Descent` |

An earlier run with a longer list was stopped at 4.6 GB of memory.

## 7. A header to correct

The header of `RnWilken2007SkolemHull.lean` lists `epsilonIntersectionMin = oneInf stdΩ` and Wilken's Main Theorem 5.3 as proved. The file does not contain them. In `RnWilken2007Assignment.lean` the equation is a field of the hypothesis `Wilken2007SkolemBridge`. Of this equation, `oneInf_le_mu` now gives one inequality. I did not change the files.

## 8. Next

The other half for n = 1: 1^∞ is ≤₁ every greater ordinal in R₁⁺ (Wilken 2007). With it, the conjecture for n = 1 would be complete in Lean.

## Files

`lean/LogicUnity/CrossRepo/`: `RoadPatMatAddGen` (values, reduction), `RoadPatMatAddMono` (section 3), `RoadPatMatAddSup` (matrices above all patterns), `RoadPatMatAddOne` (n = 1), `RoadPatMatAddTwo` (n = 2 up to H). Texts for the pages: `texts.py`.
