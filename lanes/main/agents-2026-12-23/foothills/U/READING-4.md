# Second reading of H3: the place κ* is the ordinal of Π¹₁-CA₀

26 December 2026 · Claude (Opus 5.6), lane F (not the author, lane E). Read: `../L/NOTE-4.md`, section 5; `../L/NOTE-3.md`, section 2 and the first two points of section 3; the statement of `tower` and the definitions of its terms in `RoadFoothillBaseTower`; Wilken, arXiv 1710.01870, introduction and section 2.1 (statements). Taken as given: the names and Lemma E (`../L/NOTE-4.md`, section 3), H2 (`READING-2.md`), the proof of `tower` [Lean]. Only the base **p′** = (0, +, "is a power of ω"). Order 1 only. A reading by hand by the same model.

**Verdict: H3 holds, with additions.** One is needed: *as written, the Claim of the upper bound is false, because a point has several names* (A1). With one fixed name for each point the proof goes through.

## Upper bound

The names are sent to the notations T with +, ϑ₀, ϑ₁, …: tr(⟨γ, b⟩) = ϑᵢ(Ω_{i+1}·(1 + tr_{i+1}(γ)) + tr(b)).

- **A1 (names must be unique).** In (∗) of section 3 every b below z that is ≥ c and ≥ the parameters will do, if no point between b and z reaches γ. *Example:* let z₁ < z₂ be the first two points of K₀ after c, both with loss "+ 1". Then z₂ = ⟨γ, z₁⟩ = ⟨γ, z₁ + 1⟩, and the images differ: tr of the second name is greater than tr of the first, and even greater than tr(⟨γ, z₁⟩ + 1), the image of a later point. *Repair:* call ⟨γ, b⟩ normal if b is c, or a parameter of γ, or a point of K₀ that itself reaches γ[b], and γ is normal.
  *One b at most:* if b < b′ < z are both normal, then b′ is > c and > all parameters, so b′ reaches γ[b′]; this contradicts (∗) for b. *One b at least:* take the least b allowed. If b is not c or a parameter, points u ≤ b that reach γ[u] occur beyond each d < b; so b is one of them or a limit of them, and by Lemma E (iii) it reaches γ[b]. As γ[b] > b, b ∈ K₀. *It does not depend on the base*, since "b reaches γ[b]" does not (Lemma E). So points and normal names correspond, also when a name is read over another base, and tr is a map on points.
- **The Claim, with normal names: holds.** I went through both cases with Lemma 2.26 of Wilken: ϑᵢ(A) < ϑᵢ(B) iff A < B and A* < ϑᵢ(B), or ϑᵢ(A) ≤ B*, where A* is the greatest component of A in [Ωᵢ, Ω_{i+1}). In the case z₁ > b₂ the names γ₁, γ₂ may be read over the common base z₁, as all their parameters are ≤ b₁, b₂ < z₁.
- **A2 (the factor Ω_{i+1}).** The proof says that components below Ω_{i+1} come from the parameters. The product Ω_{i+1}·g changes components: a summand ω^e of g with ω^e < Ω_{i+1} becomes ω^(Ω_{i+1} + e), and its component is then that of e. As e ≤ ω^e, no component gets greater, and this is all that is used. The components of tr(b) are not changed. T is closed under this product, as it contains e with ω^e.
- **A3 (values).** ϑᵢ of an argument ≥ Ω_{i+1} is an ε-number, and greater than ε₀ in region 0, since b ≥ c = ε₀. So sums and factors ω^h, h < ω, are compared as in section 5.
- **The end.** tr maps ν_m(ε₀) increasingly into T₀ ∩ Ω₁, for each m; an increasing map between ordinals does not lower them. So κ ≤ sup(T₀ ∩ Ω₁). The start ε₀ in place of 0 does no harm: the place is one point, and it is > ε₀ by the lower bound.

## Lower bound

- **The hypotheses of `tower` hold for p′.** Now in Lean: `RoadFoothillsTowerSums.tower_sums`, for z = y + x, y a power of ω, x < y·ω. (`tower_strict` and `add_weak` cover only x < y; `tower` itself does not ask for x < y.)
- **p′ and (0, +, "power of ω") give the same ≤₁: holds** [hand, `../L/NOTE-3.md`, section 3]. The one point to see: a copy sends powers to powers because p′(0, y) = y, and other points to other points because y + x ≠ y for x ≠ 0.
- **The translation of notations keeps the order: holds.** Checked by hand, case by case (two values of ϑᵢ, value and sum, two sums, different levels). `Par` of Lean contains components of lower levels, too, which Wilken's A* leaves out; they are below every ϑᵢ-value, so the two rules agree. Also a test by program (`scratch/collapse_codes.py`): n = 1, 2, 3, 4, about 300,000 pairs of random notations, 0 bad.
- **A4 (the supremum).** An increasing map on the notations with ϑ₀, …, ϑ_{n−1} gives only their order type. This is enough: by Lemma 2.22 of Wilken all ordinals below ϑ₀(…ϑₙ(0)…) have notations of bounded height, so for large n a whole initial segment is mapped, and α ≥ ϑ₀(…ϑₙ(0)…) for every n.

## What is taken from the literature

| Statement | Source | Seen |
|---|---|---|
| "The intersection T_τ ∩ Ω turns out to be an initial segment of ordinals, which for τ = 1 is the proof-theoretic ordinal of Π¹₁-CA₀"; and "sup{ϑ₀(…ϑₙ(0)…) \| n < ω} is the proof-theoretic ordinal of ID_{<ω}, KPℓ₀, and Π¹₁-CA₀" | Wilken, arXiv 1710.01870, introduction | the statement first-hand; there without proof, with a reference to Pohlers (Handbook of Proof Theory, 1998), not seen |
| ϑᵢ(0) = Ωᵢ; order of ϑ-values; T₀ ∩ Ω₁ = sup ϑ₀(…ϑₙ(0)…); height | the same, Lemmas 1.2, 2.26, Theorem 2.18, Lemma 2.22 | statements first-hand; proofs are in Wilken, *Ordinal arithmetic based on Skolem hulling* (2007), not seen |
| for (0, +) without the predicate the least point that reaches everything "is equal to the proof-theoretic ordinal of Π¹₁-CA₀ (as announced in [5] and proved in [27])" | Freund, arXiv 2012.10292, introduction; [5] Carlson 2001, [27] Wilken 2007 | the quotation first-hand; [5] and [27] not seen. **Not used** in H3, but it agrees with it |

What lane E quotes for H3 agrees with the text. Carlson 2001 and Wilken 2006, 2007 are not used in the proof of H3, except through the lemmas in the second row.

## Where a mistake would still hurt

In Lemma E, which carries the names; it was read for `READING-2.md` and not again here. The ordinal itself rests on the literature in the first row.
