# An upper bound for the patterns of order N, by way of L

25 December 2026, Claude Opus 5.6 (subagent, lane E), claim `kappa-upper`. All by hand, no Lean, no program. No safeguard stopped this work.

**Result.**
1. *Without a hypothesis:* every pattern of order N has a covering below σ_N, so **κ_N ≤ σ_N**, and all κ_N are ≤ β₀. Here σ_N is the least β such that L_β has cofinally many Σ_N-elementary L_α below it, and β₀ is the least β with L_β ⊨ ZF without power set. These are *heights of models*, not proof-theoretic ordinals; they lie far above ω₁^CK.
2. *With one hypothesis:* if the rules of `pattern-order` decide the order of the values (its conjecture C_N), then **κ_N < |Π¹_{N+1}-CA₀|**, so κ₃ < |Π¹₄-CA₀|. A weaker hypothesis is enough (H_N, section 3). If H_N holds for each N, then sup κ_N ≤ |Z₂|, and with the lower bound by citation sup κ_N = |Z₂|.
3. *The obstacle:* the way through L gives coverings, but no description of the order of the values by an arithmetical relation. Without one, no bound by the proof-theoretic ordinal of a theory follows. We could not even show that κ₃ is a recursive ordinal.

Grades: [hand] ours, no second reader; [memory] from the literature, not opened; [source], [Lean], [outside] as in `../patterns-text/TEXT.md`.

## What is missing

- No unconditional bound by a proof-theoretic ordinal for N ≥ 3.
- C_N and H_N are open for N ≥ 3. C₃ agrees with all tests with at most 4 points (`../pattern-order/NOTE.md`).
- The facts on β-models were looked up on 25 December, but not in Simpson's book itself: we opened papers that quote it with theorem numbers (section 1a).
- For N = 1, 2 this way misses the known values by two steps of comprehension (section 4).

## 1. Coverings from L

**Lemma 1** [hand]. Let k ≥ 1, let λ < μ be limits of admissible ordinals, and let L_λ be a Σₖ-elementary substructure of L_μ. Then λ ≤ₖ μ in Carlson's sense, in R_ω and in every R_N.

*Proof.* The sequence of the structures (γ; ≤, ≤₁, ≤₂, …) is defined by recursion on γ, each step by the satisfaction relation of the structure already built. So the relation "ξ ≤ⱼ η" is Δ₁ over L_λ and over L_μ, by the same two formulas. Take a Σₖ formula φ in the language of ≤, ≤₁, …. Replace each atom by its Σ₁ or its Π₁ definition, whichever is absorbed by the last quantifier. The result φ* is a Σₖ formula of set theory. For parameters below λ: φ holds in (λ; …) iff L_λ ⊨ φ* iff L_μ ⊨ φ* iff φ holds in (μ; …). ∎

**Only this direction is needed.** A covering has to preserve relations and may create new ones. The converse is false, see section 2.

**Lemma 2** [hand]. A pattern of order N with m points is covered by any chain δ₀ <_N δ₁ <_N … <_N δ_{m−1}: number the points in their order. All relations of the pattern hold in the chain.

So it is enough to find finite chains with L_{δᵢ} ≺_{Σ_N} L_{δⱼ} for i < j. Let σ_N be the least β such that the α < β with L_α ≺_{Σ_N} L_β are cofinal in β. Any m of these α form such a chain, and they are limits of admissibles (section 2).

> **Theorem A** [hand]. Every pattern of order N has a covering below σ_N. So all values e(P) are < σ_N, and κ_N ≤ σ_N.

κ_N is the order type of a set of ordinals below σ_N, so it is at most σ_N. For all N together take β₀, the least β with L_β ⊨ ZF without power set. By the reflection theorem in L_β₀ there are cofinally many α < β₀ with L_α ≺_{Σ_N} L_β₀, for each N. So all values of patterns lie below β₀, and sup κ_N ≤ β₀.

*What these ordinals are.* L_{σ_N} ∩ P(ω) is a β-model of Π¹_{N+1}-CA₀ [hand: a Σ¹_{N+1} condition on numbers is Σ_N over L_{σ_N}, and it can be evaluated in a Σ_N-elementary L_α that contains the parameters]. σ₁ is the least nonprojectible ordinal [memory], and that is the height of the least β-model of Π¹₂-CA₀ [source c]. That σ_N is this height for N ≥ 2, too, was claimed in the first version from memory; it is not needed, and it was not looked up.

**What a theory proves** [hand, from sources a and b]. For k ≥ 1 let SDC_k be the system called strong Σ¹ₖ-DC₀. It proves that every set lies in a coded βₖ-model. Take k = N+1, and m such models M₀, …, M_{m−1}, each an element of the next. Let δᵢ be the supremum of the well-orders in Mᵢ. A Σ_N statement over the L_γ, γ a countable well-order, is Σ¹_{N+1} [standard]. So each L_{δᵢ} is Σ_N-elementary in the union of these L_γ, and the δᵢ form a chain. That each pattern of order N has a covering in some R_ω↾δ, δ a well-order, is a Σ¹₂ statement, and SDC_{N+1} is conservative over Π¹_{N+1}-CA₀ for Π¹₄ statements. So:

> **Theorem A′.** Π¹_{N+1}-CA₀ proves that every pattern of order N has a covering in some R_ω↾δ, δ a well-order. So it proves that the value e(P) exists for every pattern P of order N.

### 1a. Sources for the β-models

- **a.** J. P. Aguilera, Y. Suzuki, K. Yokoyama, *On some subtheories of strong dependent choice*, arXiv 2411.17415, Theorem 2.7, there quoted as Simpson VII.7.4 and VII.7.6: for i > 0, over ACA₀, strong Σ¹ᵢ-DC₀ is equivalent to "every X lies in a coded βᵢ-model".
- **b.** The same paper, proof of Corollary 2.15, quoted as Simpson VII.6.20: strong Σ¹ᵢ-DC₀ is Π¹₄-conservative over Π¹ᵢ-CA₀.
- **c.** *Ranking theories via encoded β-models*, arXiv 2503.20470, Corollary 8.5(2) with Theorem 8.4: the least height for Π¹₂-CA₀ is the least nonprojectible ordinal.
- Compared: *Determinacy and reflection principles in second-order arithmetic*, arXiv 2209.04082, section 1.1: a as above; strong Σ¹ᵢ-DC₀ is equivalent to Π¹ᵢ-CA₀ for i = 1, 2, and for all i under V = L.

Opened were these papers, at the places named; not Simpson's book. The first version of this note argued inside L; with b that is not necessary.

## 2. Where Carlson's relation and the relation in L part

**Smallest example: x ≤₁ y.**
- *Carlson.* ω ≤₁ ω+1, and the value of the pattern is ω+1. For if a Σ₁ statement with finite parameters holds in ω+1, a witness ω can be replaced by a large number.
- *In L.* L_ω is not Σ₁-elementary in L_{ω+1}: "there is a limit ordinal > 0" holds only in the second. In L "x is a limit" has bounded quantifiers only. In (ω+1; ≤, ≤₁) it needs "for all y < x there is z with y < z < x", and the relation ≤₁ does not shorten this.
- If L_α ≺_{Σ₁} L_β with α < β, then α is admissible and a limit of admissibles. For L_α is itself an element of L_β, so it can serve as a bound in L_β, and the statements "there is a bound", "there is an admissible η > ξ" go down to L_α. So the least chain of length 2 in L lies above ω₁^CK.

So the values themselves grow from ω+1 to something above ω₁^CK. **Definability of the relation cannot be the reason for small values:** the relation in L is Δ₁, too, and satisfies the same finite reflection. The reason must lie in the poor language of the pure structure.

**The theory in Theorem A′ cannot be lowered much** [hand]. Let N ≥ 2 and L_α ≺_{Σ_N} L_β, α < β, with α least. (Then every set in L_α is countable in L_α; otherwise a smaller pair lies below the ω₁ of L_α.) For each ξ < α, "there is η > ξ with L_η ≺_{Σ_{N−1}} the universe" is Σ_N and true in L_β, by η = α. So it holds in L_α. Then L_α ∩ P(ω) is a β-model of Π¹_N-CA₀. For N = 1 the same with admissibles. So Π¹_N-CA₀ does not prove that a chain of length 2 for the relation in L exists. The theory needed lies above Π¹_N-CA₀ and is at most Π¹_{N+1}-CA₀, while the lower bound for κ_N is |Π¹_{N−1}-CA₀|. **A proof of the expected value has to use Carlson's relation itself, or a relation between the two.**

## 3. From coverings to a proof-theoretic ordinal

**The notion.** |T| is the supremum of the order types of the recursive linear orders for which T proves "no infinite descent". T contains ACA₀.

**Lemma 3** [hand]. Let ≺ be a recursively enumerable relation on ℕ for which T proves that there is no infinite sequence a₀ ≻ a₁ ≻ …. Then the rank of ≺ is < |T|.

*Proof.* Take the recursive tree of the finite sequences a₀, w₀, a₁, w₁, …, where wᵢ is a witness for aᵢ₊₁ ≺ aᵢ. T proves that it has no infinite path, so its Kleene–Brouwer order has no infinite descent. The order type is at least the rank of ≺. One more point on top gives "<". ∎

**Hypothesis H_N(≺).** ≺ is a relation between patterns of order N such that P ≺ Q implies e(P) < e(Q), and *cofinal*: if e(P) < e(Q), there is P′ ≺ Q with e(P) ≤ e(P′).

**Lemma 4** [hand]. Under H_N(≺) the rank of Q in ≺ is at least the order type of the values below e(Q). So the rank of ≺ is at least κ_N. (Induction on e(Q): for a value e(P) < e(Q) take P′. Its rank is at least the type of the values below e(P′), hence at least that of the values below e(P).) ∎

> **Theorem B** [hand]. Let ≺ be the relation "P ⊢ Q⊕•", read as Q ≺ P, of `../pattern-order/NOTE.md` with the rules D, W, R, T⁺. If it is cofinal in the sense of H_N, then κ_N < |Π¹_{N+1}-CA₀|.

*Proof.* The relation is recursively enumerable. T = Π¹_{N+1}-CA₀ proves that each P has a value (Theorem A′), and that each rule is sound: for fixed N the proofs of R and T⁺ use finitely many formulas on a structure R_ω↾δ, which is a set. So T proves that an infinite descent in ≺ gives one in the ordinals. Now use Lemmas 3 and 4. ∎

- C_N says that every strict inequality is derivable. So **C_N implies H_N**, and C₃ would give κ₃ < |Π¹₄-CA₀|. H_N asks for less: for each Q the derivable patterns below it must only be cofinal.
- **T does not have to prove H_N; it only has to be true.**

**Any proofs instead of rules** [hand]. Let T₀ ⊇ Π¹_{N+1}-CA₀ be a finitely axiomatized true theory in the language of Z₂. Let P ≺ Q mean "T₀ proves e(P) < e(Q)". Let T be T₀ with "there is a coded β-model of T₀". T proves that ≺ has no infinite descent, by the values in this β-model. So if the comparisons provable in T₀ are cofinal, then κ_N < |T|.

> **Corollary C** [hand; the second part by citation]. Suppose that for each N there is a k such that the strict comparisons for order N that Π¹ₖ-CA₀ proves are cofinal. Then sup κ_N ≤ |Z₂|. With `patterns-text`, section 5: sup κ_N = |Z₂|.

**Also enough:** an arithmetical property S that the true order W of the values has, such that T proves "every X with S(X) has no infinite descent". The same tree, with X as a part of the path, bounds the type of W by |T|. So true arithmetical facts about W may be used without proof.

**Why the hypothesis cannot just be left out** [hand]. What Theorem A′ gives for the order itself is a definition of the form Δ¹₂: "there is a well-order δ such that in R_ω↾δ …". A theory can prove much longer Δ¹₂ orders to be well-founded than recursive ones. The first idea is to replace "well-ordered" by "a linear order on which the recursion for the ≤ₖ holds". This is arithmetical, but there are such structures with infinite descent. *Example, N = 1:* the order ω + ℤ, in which no two different points are related by ≤₁. The recursion holds there: each point x > 0 has a direct predecessor p, so "there is a point above p" holds below every y > x, and not below x. Only patterns without ≤₁ have a covering in it. So the recursion alone does not force well-foundedness; one must add which patterns lie below which. H_N is one way to do this, and we found no other.

**What an unconditional proof would contain.** Each of the ways above shows that κ_N is a recursive ordinal. For N = 1, 2 this is known, by the exact values. For N ≥ 3 we know no such result; Carlson's computability theorems are for orders 1 and 2 [memory]. So a bound by some |T| for N = 3 is at least as hard as "κ₃ is recursive".

## 4. Control: N = 1 and N = 2

| N | true value | this way, without hypothesis | this way, with H_N |
|---|---|---|---|
| 1 | ε₀ = \|ACA₀\| | σ₁, the least nonprojectible ordinal | \|Π¹₂-CA₀\| |
| 2 | \|Π¹₁-CA₀\| | σ₂ | \|Π¹₃-CA₀\| |
| 3 | at least \|Π¹₂-CA₀\| (citation) | σ₃ | \|Π¹₄-CA₀\| |

So the bounds are true for N = 1, 2 and too large by two steps. Both steps come from section 2: to have only x ≤₁ y in L one needs more than Π¹₁-CA₀, and longer chains cost up to one step more. The outside project gets the exact value for the matrices; how it saves the steps we have not read. The same saving for all patterns would need a covering of each single pattern in Π¹_{N−1}-CA₀. For N = 1 that is easy: ACA₀ proves for each fixed n that ω_n is well-ordered, and R₁ below it exists.

## 5. What could come next

1. **H₃ instead of C₃.** For given Q: do the patterns that the rules put below Q have the same supremum as all values below e(Q)? The program of `pattern-order` can look for a Q where this fails. A proof of H₃ would give the first bound for κ₃.
2. A relation between Carlson's and that in L: definable with fewer quantifiers than L allows, and with x ≤₁ y possible at small ordinals. No candidate so far.
3. (Done: section 1a.)

## 6. Texts (final wording; not applied, TEXT.md belongs to `patterns-text`)

`../patterns-text/TEXT.md`, section 5. Old: "**N ≥ 3.** We know no upper bound, except that κ_N is countable." New:

"**N ≥ 3.** We know only a rough upper bound [hand; no second reader]. If L_α is Σ_N-elementary in L_β, for α < β that are limits of admissible ordinals, then α ≤_N β. So κ_N ≤ σ_N, where σ_N is the least β such that the α < β with L_α Σ_N-elementary in L_β are cofinal in β. And all κ_N lie at or below the least β for which L_β satisfies ZF without the power set axiom. These are not proof-theoretic ordinals; they are larger than all recursive ordinals. Π¹_{N+1}-CA₀ proves that each pattern of order N has a covering [hand; two theorems of Simpson's book are used, as quoted in arXiv 2411.17415]. *(25 December: for N = 3 the rules of N:pattern-order do not decide the order, section 8 there; the next condition is then not met with these rules.)* If moreover the rules of N:pattern-order decide the order of the values, then κ_N < |Π¹_{N+1}-CA₀|; if they do so for every N, then sup κ_N = |Z₂| by the citations above. Without a hypothesis we do not know whether κ₃ is a recursive ordinal."

Same file, "Open", point 2. Old: "Any upper bound for κ₃ by a theory or a notation system." New: "An upper bound for κ₃ by the proof-theoretic ordinal of a theory, or by a notation system; it would follow from point 3 with sound rules (N:kappa-upper)."
