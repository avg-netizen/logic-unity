# Is Core(R₃⁺) ≤ |Π¹₃-CA₀|? Feasibility of the way of chains-two for order 3

25 December 2026, Claude Opus 5.6 (subagent, lane D), claim `chains-three`. By hand; no program, nothing new in Lean. No safeguard stopped this work. Rows 33, 35, 37 were not worked on; section 3 says where the path meets them, and there I stopped.

## Answer

**Not by this way as it stands.** The first step that fails is the last one, from the generated order to the core:

> For order 2, Carlson's rules are complete: the generated order C_k^∞ *is* an initial segment of R₂⁺ (14.8 (8), 14.9). Only so does "C_k^∞ is well-ordered" bound the core. For order 3 this statement is **false for every sound set of rules** (section 2), because the core has a gap. Soundness alone gives the inequality in the wrong direction: the generated order lies *below* each chain.

What is needed in its place is that sound rules reach cofinally many points of the core below each point of it. With addition this is the question of row 33, and for order 3 it leads into row 35. So I stop there.

| Question of the order | Answer |
|---|---|
| 1. A finite reflection property for ≤₃ with addition | **yes**, down and up; proved for the elementary relation, nearly all in Lean (section 1) |
| 2. Is soundness of the rules enough? | **no** (section 2); what would be enough: section 3 |
| 3. Is a quantifier lost? | **no**, as far as I can see: one level of the hierarchy for each row, so β₃-models are right [outline] (section 4) |

What remains true (section 3):
- *Conditional* [hand]: if some sound, computably enumerable rules are cofinal in this sense, then Core(R₃⁺) ≤ |Π¹₄-CA₀| at once, and ≤ |Π¹₃-CA₀| if the outline in section 4 is carried out.
- *Without condition* [outline]: the part of the core that the rules of section 1 generate has type |Π¹₃-CA₀| exactly. So a counterexample to compensation for n = 3 could only come from points that no such rule reaches.

## Weak points first

- Section 4 is an outline. The free extensions for three rows were not written down, and their laws were not checked.
- "Every sound set of rules" in section 2 means rules in the sense stated there. It does not say that Core(R₃⁺) ≤ |Π¹₃-CA₀| is false, nor that another proof is impossible.
- One reader, the author.

## 1. Reflection for ≤₃ with addition

Let a <₃ b in R₃⁺ (elementary). T₁(p): p ≤₁ z for all z > p. T₂(p): p ≤₂ z for all z > p with T₁(z). Below a and below b, Tᵢ(p) says exactly p <ᵢ a, or p <ᵢ b (i = 1, 2) [Lean, `CP_iff`, with and without addition]. Tᵢ is Πᵢ. This is the point: "p <₂ b" is not visible as a statement on cofinally many points, since b may be the first ≤₂-successor of p above a; T₂ makes it visible.

- **Down.** X < a, Y ⊂ [a, b) finite, X ∪ Y closed, η < a. There is a copy Ỹ in (η, a) over X with y <ᵢ b ⟹ ỹ <ᵢ a for i = 1, 2. *Proof.* "There is Ỹ above η of this type with these T₁, T₂" is Σ₃ and true in b. Without sums: `reflect` [Lean]. With sums: the same sentence with the graph of + [hand]; the passage to indecomposable points is (R1) of `../additive-general/NOTE.md`, section 2.
- **Up.** Let Y ⊂ [a, c), a ≤₁ c. For each η < b and finitely many p <ᵢ b (i ≤ 2) there is a copy Ỹ in (η, b) over X with p ≤ᵢ ỹ for each y with a ≤ᵢ y, and with y ≤₁ c ⟹ ỹ ≤₁ b, if a ≤₂ c. *Proof.* "For all η and p with Tᵢ(p) there is such Ỹ" is Π₃ and true in a. [Lean: `transfer_up`; with sums `copy_top`, without the last clause.]

Both hold for all rows k with i < k in place of i ≤ 2, for every n.

**Against order 2.** The clause upwards is no longer "a pattern covered cofinally below a is covered cofinally below b". It is a clause with "for all marked p there is Ỹ". For k = 3 the weaker clause is true, too, but it loses the relations p ≤₂ ỹ, which are needed (matrices with bad root in row 4, `additive-general`, section 3).

## 2. Why soundness is not enough

A *sound rule* here is a pair P ⊂ P⁺ of finite closed patterns such that every covering of P in R₃⁺ extends to one of P⁺. Let P^∞ be the union of a chain P = P₀ ⊂ P₁ ⊂ … by sound rules.

**The direction.** Each covering of P extends to P^∞. So the type of P^∞ is at most the place of any covering. A theory that proves "P^∞ is well-ordered" thereby bounds P^∞, and nothing above it. The bound for the core needs the converse, a covering of the chain *inside* an order of small type.

Can the well-ordered model itself serve? Let E be a well-order with ⊑₁, ⊑₂, ⊑₃ that satisfies laws and reflection, of type λ. To cover its chain in R₃⁺ below λ one would show, by induction on b, that a ⊑ₖ b implies a ≤ₖ b. But below b there can be true relations that E does not have. The reflection of E then does not keep them in the copy, and a ≤ₖ b can fail. For order 2 Carlson excludes such relations by minimality, 14.8 (8).

**It cannot be repaired by better rules.**

> **Proposition** [Lean since 25 December, later: `RoadRulesGap.no_generation`, all n ≥ 3, pure and with addition; `../rules-gap/NOTE.md`]. For no set of sound rules is it true that P^∞ is isomorphic to an initial segment of R₃⁺ for every least set P.

*Proof.* The core of R₃⁺ has a gap: a < b, b in the core, a not (`RoadOrderThreePlainProof.gap`). Let P be a least set with b ∈ P, and h an isomorphism of P^∞ onto an initial segment λ. A covering g of Pₙ extends to an increasing map of P^∞ into the ordinals, so h ≤ g on Pₙ. So each h[Pₙ] lies below all its coverings, and all ordinals < λ are in the core. The identity is a covering of P, so h ≤ id on P; and h is a covering of the least set P, so h = id on P. So a < b < λ, and a is in the core. Contradiction. ∎

For orders 1 and 2 there is no gap, so there is no such objection.

**Type and supremum.** For order 3 the place of the chain and the type of the core below it are different things. The upper half of compensation speaks of the type, `canonicalCoreType 3 true`. A covering below λ would give more than is asked. The next section uses the type only.

## 3. What would be enough

Fix k and the least copy C of the chain C_k. The least sets that contain C are closed under unions.

> **Lemma** [hand]. Let E be a well-order with relations and sums in which C has a covering. Suppose: for each least U ⊃ C, x ∈ U and core point y < x there are a core point y′ with y ≤ y′ < x and a least V ⊃ U ∪ {y′} such that every covering of U in E extends to V. Then the core below the top of C has type at most that of E.

*Proof.* By induction on x: if U ⊃ C is least, x ∈ U and f is a covering of U in E, then the place of f(x) is at least the type τ(x) of the core below x. For y < x take y′ and V, and extend f to g. Then g(y′) < f(x), and the place of g(y′) is ≥ τ(y′) ≥ τ(y). ∎ Now take U = C, x the top of C.

So the hypothesis needed is **cofinality**: below each core point the extensions that E obeys are cofinal. It is weaker than completeness, and it is weaker than the statement refuted in section 2. Call a set S of rules *cofinal* if V can always be chosen among the patterns that S generates from U. Take for E the order E_k generated from C_k by a computably enumerable S; it obeys the rules of S. Then with T ⊢ "E_k is well-ordered" for each k:

> **Conditional theorem** [hand]. If S is sound, provably in T for the structures in which T finds the chains, and cofinal, then Core(R₃⁺) ≤ |T|.

- T = Π¹₄-CA₀ needs nothing new. `../compensation/NOTE.md`, section 3, read for N = 3: chains of β₄-models give coverings of C_k in R₃⁺ up to some well-order; strong Σ¹₄-DC₀ is Π¹₄-conservative over Π¹₄-CA₀, and "E_k is well-ordered" is Π¹₁. The rules of section 1 are sound there by finitely many formulas.
- T = Π¹₃-CA₀ needs section 4.

**Where I stop.** Whether some S is cofinal is the question H_N (row 33) with addition. For the pure patterns of order 3 the known rules do not decide the comparison (row 35, C_N is false for N ≥ 3), but this does not refute cofinality. I did not look at it.

**No way around it that I see.** Every bound of this kind shows that the type of Core(R₃⁺) is a recursive ordinal. We do not know that it is. What T proves without rules is "there is a well-order δ such that R₃⁺ up to δ covers C_k". That is Σ¹₂, and the least such δ is not bounded by |T| for this reason alone (`../kappa-upper/NOTE.md`, section 3, has the same obstacle for pure patterns, with examples).

## 4. The quantifiers [outline]

Claim: the models of chains-two can be built for three rows with β₃-models. The count:

| Notion | Order 2 | Order 3 |
|---|---|---|
| good for row one | certificate with "realized or illegal"; exists: Σ¹₂ | the same |
| good for row two (I₂) | the points x_h, got from β₂-models | certificate for row two; exists: **Σ¹₃** |
| top of the chain | ⊑₂ all later good points | ⊑₃ all later points of I₂, got from β₃-models |

**Certificate for row two.** A sequence N_l as before, such that for each l, X, Q and each set D of marks there is l′ ≥ l with:
- (a) Q with D good is realized above N_l in N_{l′+1}, or no N″ ⊃\* N_{l′} in 𝕂 realizes it;
- (b) Q is illegal over N_{l′}, or Q is legal over all N″ ⊃\* N_{l′} in 𝕂.

Here 𝕂 is the class of models with marks for row one only, in which the points of I₂ ∩ N_{l′} are ⊑₂ all later good points. It is Σ¹₂. So (a) and (b) are Boolean in Σ¹₂, and "there is a certificate" is Σ¹₃. The proofs of cases 1 to 3 in chains-two, 2.4, use of the β₂-model exactly (a) and (b). One β₂-model that contains N gives an extension of N with a new point that has such a certificate, so such points exist after every model.

**Two places where a quantifier could have been lost, and is not:**
- *The part below v may contain new points of I₂.* As a model with both marks it is Σ¹₃, too much for (a). But for x ⊑₂ v only the marks of row one are needed. Forget the others: the part below v is then in the Σ¹₂ class 𝕂.
- *Points that are ⊑₂ v without a certificate of their own.* If x ⊑₂ cofinally many y below v, or x ⊑₂ w with w certified, then x is semantically as good as a certified point. So let I₂ be the points that are ⊑₂ some certified one. To copy a mark "x ⊑₂ v" below x_h, let N″ contain v as well; then the copy x̃ is ⊑₂ the copy of v, so in I₂.

**The third row.** 𝕂³: both marks certified, x₁, …, x_i are ⊑₃ all later points of I₂. It is Σ¹₃. x_h is the top of a sequence in M_h ∩ 𝕂³, M_h a β₃-model, with the tasks: realize Q with marks D₁ ⊂ I₁, D₂ ⊂ I₂ if some N″ does; and go to an N″ over which no member of 𝕂 realizes (Q, D₁), if there is one ("no member" is Π¹₂, so the task is Σ¹₃, and such a failure persists). The clause "up" of section 1, for all marked p there is Ỹ with marks of row one, is then Π¹₃ over M_h, as it should be. β₃-models come from strong Σ¹₃-DC₀, which is Π¹₄-conservative over Π¹₃-CA₀.

*Not checked:* explicit formulas for the copies in three rows with the marks p ≤₂ ỹ, and that the laws of patterns survive them; Lemma 1 for these; the law (C) for rows two and three at the new tops.

**A check from below.** No smaller theory can do this. The proof of `additive-general` uses only the two clauses of section 1, sums and least values. So it can be read in E_k: the standard matrices with 4 rows below (0000)(1111)…, k columns, embed in E_k [hand, not written out]. By the outside theorem their type is |Π¹₃-CA₀| in the limit. So with the outline the generated part has exactly this type.

## 5. All n

- Section 1 is there for all n (`CP_iff`, `copy_top`, `transfer_up` in Lean).
- The count in section 4 does not depend on 3: goodness for row i costs Σ¹_{i+1}, the chain in row n costs βₙ-models.
- Missing for n = 3: cofinality of some rules (rows 33, 35), and the outline.
- Missing in addition for n ≥ 4: the reduction to chains. `core_lt_chain` has 2 ≤ n ≤ 3, since it uses least coverings, and these rest on the exactness that is open for n ≥ 4 (row 37).

## 6. What could be done without touching the closed rows

- Write out section 4. Result: "the generated part of Core(R₃⁺) has type |Π¹₃-CA₀|", and the conditional theorem with the right theory.
- (Done: the proposition of section 2 in Lean, `../rules-gap/NOTE.md`.)

Page texts: `texts.py` (not applied).
