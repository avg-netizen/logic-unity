# The finite form for terms, the finite form for descents of canonical codes, and the one for tapes

[hand, plan; now proved in Lean, see NOTE.md] All statements in RCA₀, for the bound k + i.
- FT: for every k there is n such that among n terms over c, g, f, the i-th with at most k + i symbols, an earlier one is embedded in a later one (`ftmSent`).
- FD: for every k there is n such that no sequence of n canonical codes, the i-th with at most k + i rows, descends.
- FC: the finite form for covering of recognized tapes, the i-th with at most k + i rows (`flmArSent`).

**Claim.** FC ⟹ FD ⟺ FT.

**Sizes.** σ(u) = number of symbols of the term Q(u) of the expression u (A's map; the inner terms are counted from the stage of the outer move, so a raise of the whole expression costs 1). ρ(u) = number of rows of u. For parts of u at the stage j with r terms in the sum and no exponents: ρ(u) = ρ(p) + (r+1)(6j + 6 + ρ(p) + ρ(q)) + Σρ(kids).
1. σ(u) ≤ M^n, if u has n rows and M is a polynomial in n: each part has fewer rows, there are at most n raises, terms and letters.
2. ρ(u) ≤ M^n, if σ(u) ≤ n: the same with the formula above.
3. The value of a bad sequence t₀, …, tᵢ with at most k + j symbols in t_j: a quotient by t multiplies the weight of a name by at most 2^(4|t|). So σ(V(Wᵢ)) ≤ 2^(4(k+i)(i+1)) · const. This bound is more than linear; the reason is that the rest W/t copies W for each part of t.

**Slowing down.** For a size f with f(X(a,p,q,r)) ≤ f(a) + C(1 + p + q + r), where X(a,p,q,r) is an expression that is compared first by a, then by p, q, r: a descent aᵢ with f(aᵢ) ≤ 2^(k^(i+1)) gives a descent b_t with f(b_t) ≤ K + t; K depends on k and C only. (The numbers are those of B's `clock`.) Both σ and ρ have this property.

**FT ⟹ FD.** Codes with k + i rows have σ ≤ 2^(k'^(i+1)) by 1; slow them down for σ; the terms Q(b_t) have at most K + t symbols; an embedded pair gives b_i ≤ b_j for i < j.
**FD ⟹ FT.** From a bad sequence of terms the values V(Wᵢ), slowed down for σ by 3, then have ρ ≤ 2^(k'^(t+1)) by 2; slow them down again, now for ρ; the canonical codes have at most K + t rows, since tidying does not add rows.
**FC ⟹ FD.** A covered pair excludes that the sequence descends.
