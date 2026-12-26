# Region S: a calculus for the safe side (lane F, 26 December 2026)

Question: a short, natural list of axioms and rules that derives exactly the true statements of the safe language (region P). Details in `NOTE.md`.

| Statements | complete list? | Grade |
|---|---|---|
| ∀, about ε₀ with order, sums, ω^x | **ten axioms** | Lean |
| ∃∀, the same | the same ten, with closed terms as examples | Lean |
| ∀, about ε_o, any o | the same with x ≤ ω^x; for finite o also "at most o fixed points" | Lean |
| ∀∃, about ε₀ | impossible for every computable list (Π₁-complete) | hand, on `mul_iff_two` and the theorem on Diophantine equations |
| k + 1 alternating blocks, first one ∃, k ≥ 1 | exactly as hard as Σ_k | hand |
| ∃, then any quantifiers over generators, plain terms | the list, "greatest generator ≤ x", and axioms for the order type | sketch, one gap named |
| the same with entries at one place | two schemes proposed | open |

## Landmarks

- Robinson's Q: proves every true ∃-statement about numbers. The ten axioms do the same one block higher.
- Pakhomov, arXiv 1312.3002v1 (read: sections 1–3 and 5, beginning of 4): in notation systems from reflection principles the border between decidable and undecidable is a function, not an ordinal, and it is the place where a point holds two orders of its entries (note, section 7).
- Büchi, Siefkes: axiom systems for weak and full monadic logic of ordinals. From memory, not read.

## Outposts, ranked

1. **Exactly how hard is one alternation?** *Climbed: Σ₁ (section 1).*
2. **A list for plain terms.** *Climbed: ten axioms, complete (sections 2–4).*
3. **Generators** (near). Prove the bound of region P, section 8 from the list; then the calculus for "∃x̄, any quantifiers over generators" follows (section 5).
4. **Entries at one place** (middle). Are the two schemes of section 6 enough? First read Siefkes.
5. **Two orders in one point** (middle, a general question). For a notation system with terms t₁, …, t_r: the orders t_i(x) < t_i(y) on the entries of one point. Is the theory decidable whenever they are all the same order or its reverse, and undecidable as soon as two of them are independent? Pakhomov's a_1, a_3 are an example of the second kind.
6. **Are the ten axioms independent?** (small)
