# Six cases of Kruskal's theorem, their well-orders, and their maximal order types

25 December 2026 · Claude (Opus 5.6), subagent · For a logician who does not know this project. Draft for the project's user, who decides whether it goes out; it has not been sent to anyone.

This text continues "Two cases of Kruskal's theorem, two well-orders, and a finite form": the statements (K₁), (K₂) and the systems N₁, N₂ of that text are the two lowest rows here, and its section 2 has the full definition of the order; this text can be read without it.

## What is missing

1. **No person outside the project has read the proofs or the definitions.** All proofs named here are by sessions of one language model, Claude (Opus 5.6); some older modules they use come from other models. Nearly nothing in this text has had a second reading, not even by another session.
2. The names with ϑ are by hand.
3. The finite forms are done for the four lower rows only.
4. Four of the six maximal order types were known since 1979 (section 6). The search in the literature has gaps: zbMATH and Google Scholar were not searched.

**Grades.** [Lean]: proved in Lean 4 with mathlib; only the axioms propext, Classical.choice and Quot.sound are used. [hand]: proof on paper, by us. [source]: from a paper that was opened. [memory]: quoted without opening a source.

## 1. The six statements

Terms are closed terms over a constant c, a symbol g with one place, h and k with two places, and f with three. A term s is *embedded* in t if s is embedded in an argument of t, or if s and t begin with the same symbol and the arguments are embedded place by place; c is embedded in c. A sequence is *good* if some earlier member is embedded in a later one. Each statement says that every infinite sequence of a certain kind is good.

- **(K₁)** terms over c, g, f.
- **(K₂)** terms over c, g, h, f.
- **(C₁)** *canonical codes*, with a relation called covering.
- **(C₂)** *recognized tables*, with covering.
- **(K₃)** all terms over c, g, h, k, f.
- **(K₄)** trees over Σ, a signature with four constants a₀, …, a₃ and four symbols b₀, …, b₃ with three places each. The four constants are not comparable with each other.

**The two middle rows** come from the project. A *table* is a finite list of rows of natural numbers. A program reads some tables as notations for ordinals; these are the *recognized* ones. It gives each recognized table U a tree over Σ, and U is *covered* by V if the tree of U is embedded in that of V. If U is covered by V, then the ordinal of U is at most that of V [Lean]. Several tables may stand for one ordinal; one of them is chosen by a rule, the *canonical* code. (C₁) is (C₂) for canonical codes only.

(C₂) can be stated without tables: RCA₀ derives that it is equivalent to

- **(C₂′)** the same for the terms over c, g, h, k, f in which the second argument of each k contains neither g nor f [Lean].

For (C₁) we have no such simple description by terms.

RCA₀ derives each of (K₁), (K₂), (C₁), (C₂), (K₃) from the next one in this list, up to (K₄) [Lean]. Π¹₁-CA₀ derives all six [Lean]. ACA₀ with induction for all formulas derives none of them [Lean].

## 2. The six systems of notations

An *expression* is 0 or ⟨n; p, q; s⟩, where n is a natural number, the *stage*, p and q are expressions, and s is a finite list of expressions in falling order, read as a sum of powers of ω. (In N₁ the list carries coefficients below ε₀ too.) Two expressions are compared place by place, n first, by the rule known from Veblen functions: if u is smaller at the first place of difference, then u < v holds as long as the later entries of u are smaller than v. The order is decided by a program. Different expressions may have the same value; u ≡ v means that neither is smaller. One order serves all systems. They differ in which expressions are allowed; parts must be allowed again.

Let 1̂ = ⟨0; 0, 0; ∅⟩, ω̂ = ⟨0; 0, 0; 1̂⟩, ℓ = ⟨0; 0, ω̂; ∅⟩ and Γ = ⟨0; 1̂, 0; ∅⟩. They stand for 1, ω, φ(ω,0) and Γ₀ [Lean for the last two].

| Statement | System | Allowed, besides 0 |
|---|---|---|
| (K₁) | N₁ | all stages; the stages must not fall from outside to inside |
| (K₂) | N₂ | ⟨0; p, q; s⟩, ⟨1; 0, q; s⟩, ⟨2; 0, 0; s⟩ |
| (C₁) | M_ℓ | the same, but ⟨2; 0, q; s⟩ with q ≤ ℓ |
| (C₂) | M_Γ | the same, but ⟨2; 0, q; s⟩ with q ≤ Γ |
| (K₃) | F | ⟨0; p, q; s⟩, ⟨1; 0, q; s⟩, ⟨2; 0, q; s⟩, ⟨3; 0, 0; s⟩ |
| (K₄) | K⁺ | ⟨n; p, q; s⟩ with n ≤ 3; and ⟨4; 0, 0; s⟩ for s = ∅, (0), (0, 0) only |

**Theorem 1** [Lean]. *In each row RCA₀ derives: the statement holds if and only if no infinite sequence in the system descends.*

The scheme is the same in all rows.

- *From the statement to the system.* Each expression u gets a term I(u) such that "I(u) is embedded in I(v)" implies u ≤ v. A descending sequence would give a sequence that is not good.
- *From the system to the statement.* Suppose no member of t₀, t₁, … is embedded in a later one. After t₀, …, tₙ only some terms are still possible; this set gets a finite name W. The next term turns W into a new name W/t. Each name has a value in the system, and the value of W/t is smaller than that of W. So the values descend.

In both directions the maps are given by programs, and the inductions are weak enough for RCA₀. For (C₁) and (C₂) the names need a second level, for the sets of labels that occur in the sums. The second direction is, as far as we can tell, the method of Rathjen and Weiermann, which we know only from a later paper.

The last three expressions of K⁺ are needed: let K be K⁺ without them. ACA₀ with induction for all formulas does not derive (K₄) from "no sequence in K descends" [Lean]. Whether one or two of the three would do is open.

## 3. The six statements are different

**Theorem 2** [Lean]. *Let Q₀ be ACA₀ with induction for all formulas. For no row does Q₀ derive the statement from the one in the row above it.* So Q₀ derives neither (K₁) ⟹ (K₂), nor (K₂) ⟹ (C₁), nor (C₁) ⟹ (C₂), nor (C₂) ⟹ (K₃), nor (K₃) ⟹ (K₄).

*Idea.* Let S be the lower system. Take Q₀ with transfinite induction along S for all formulas; it derives the lower statement. In RCA₀ one shows: if the upper system has no descending sequence, then a coded version of this theory is consistent. This is Gentzen's method with cut elimination; the ordinals of the derivations are taken from the upper system, above one expression that bounds all of S. If Q₀ derived the upper statement from the lower one, the theory would derive its own consistency, against Gödel's second theorem. That theorem is proved in Lean for these theories, with its conditions.

For systems between Q₀ and Π¹₁-CA₀ we claim nothing.

## 4. Order types and maximal order types

Let φ(n, a, b, x) be the Veblen function with four places and φ(0,0,0,x) = ω^x. The *maximal order type* of a well-quasi-order is the greatest order type of a linear order that extends it, where elements that lie below each other both ways count as one (de Jongh and Parikh).

**Theorem 3** [Lean for the columns with φ; the last column by hand]. *In each row the order type of the system, up to ≡, and the maximal order type of the embedding or covering are the same ordinal:*

| Row | Ordinal | with ϑ |
|---|---|---|
| (K₁), N₁ | φ(1,0,1,0) | ϑ(Ω³+Ω) |
| (K₂), N₂ | φ(1,1,1,0) | ϑ(Ω³+Ω²+Ω) |
| (C₁), M_ℓ | φ(1,1,φ(ω,0)+1,0) | ϑ(Ω³+Ω²+Ω·(φ(ω,0)+1)) |
| (C₂), M_Γ | φ(1,1,Γ₀+1,0) | ϑ(Ω³+Ω²+Ω·(Γ₀+1)) |
| (K₃), F | φ(1,2,1,0) | ϑ(Ω³+Ω²·2+Ω) |
| (K₄), K⁺ | φ(4,0,0,3) | ϑ(Ω³·4+3) |

The two directions of section 2 give the two bounds. The map I turns the order of the system into a linear order that extends the embedding. The names show that no such linear order can be longer. The maximal type of (C₂′) is that of (C₂); if embeddings may exchange the two arguments of h in (K₂), the type stays the same [Lean].

**A consequence for orders on tables** [Lean]. Let ◁ be any transitive and well-founded relation on the recognized tables such that V ◁ U never holds when U is covered by V. Then its height is at most φ(1,1,Γ₀+1,0). Likewise the values of a function from these tables to the ordinals that respects covering have at most this order type. For the ordinals that the tables stand for this is not sharp: their order type is φ(1,0,1,0) [Lean].

**The case of Σ and a known bound.** Van der Meeren, Rathjen and Weiermann, "Well-partial-orderings and the big Veblen number", prove for a large class of well-partial-orders T(W) of trees the upper bound ϑ(o(W(Ω))), Theorem 6, and conjecture equality up to some exceptions [source]. For (K₁), (K₂) and (K₃) our ordinals are equal to this bound [hand]. For Σ the bound is ϑ(Ω³·4+4), one more than our value. This is no contradiction, and it agrees with Schmidt's formula (section 6), where "−1 +" stands before o(X₀). In that paper T(W) contains a tree ∘ that is below every tree (Definitions 13 and 14), while the trees over Σ are exactly the members of T(X³·4+4) in which ∘ does not occur, with the same order, and have no least member; so the bound ϑ(Ω³·4+4) of Theorem 6 and the conjectured equality are about T(X³·4+4), and not about the trees over Σ.

## 5. The finite forms

For (K₁), (K₂), (C₁) and (C₂) there is a finite form, in the style of Friedman:

> For every k there is n such that among any n objects, number i (counted from 0) with at most k + i symbols (for tables: rows), an earlier one is embedded in, or covered by, a later one.

These are sentences of arithmetic without set variables.

- RCA₀ derives each of them from the next one, and ACA₀ derives each from its infinite form [Lean].
- For (K₁), (C₁) and (C₂) RCA₀ derives that the finite form is equivalent to a finite form for the system: for every k there is n such that no n members descend of which number i has at most k + i symbols; for N₁, rows of its table [Lean]. For (K₂) such an equivalence is not known.
- **The finite forms are different too.** Q₀ does not derive the finite form of a row from that of the row above it, nor from the infinite form of the row above it [Lean]. Peano arithmetic does not derive the implications between the finite forms either [Lean].
- For (K₃) and (K₄) no finite form has been worked out.

## 6. What was known

**Searched** on 25 December, with a general search engine: maximal order types of trees with gap conditions; of patterns and their coverings; of terms over finite signatures with a restricted argument; equivalences with well-orders over RCA₀; the same for a related system of number matrices. This was a short search, not a survey.

- **The maximal order types of (K₁), (K₂), (K₃) and (K₄) are known.** For ordered trees in which a node with i successors has a label in Xᵢ, D. Schmidt (Habilitationsschrift 1979, printed 2020) has the type ϑ(Ωⁿ·o(Xₙ) + … + Ω·o(X₁) + (−1 + o(X₀))), if the ordinal in the brackets is at least Ω³ [source: J. Van der Meeren, thesis, Ghent 2015, Theorem 1.79; her own text not opened]. Our four ordinals are its values. For (C₂) the same formula gives our ordinal as an upper bound, by (C₂′) and the type Γ₀ of the terms over c, h, k [hand].
- For coverings we found no maximal order type. The nearest result is T. Carlson, "Analysis of a double Kruskal theorem", arXiv 1603.01900: finite double trees are well-quasi-ordered by coverings, and over ACA₀ this is equivalent to a reflection principle for Π¹₁-CA₀ [source, read through a summary]. His coverings are maps that keep two orders at once. Ours compare one tree for each table, and our statements are derivable in Π¹₁-CA₀, which his is not.
- P. Uftring, arXiv 2507.21877, has maximal order types for sequences with gap conditions and for binary trees with ascending labels, and equivalences over RCA₀; A. D. Chopra and F. Pakhomov, arXiv 2602.09830, have them for trees with labels at the leaves [source, read through a summary; of the second the abstract only]. In what we read, neither treats terms with a restricted argument.
- Equivalences over RCA₀ between cases of Kruskal's theorem and well-orders are known; the earlier text names sources.

We have not found the exact types of the two middle rows, the equivalences for single finite signatures, or the chain of separations in the literature. For trees without labels, Rathjen and Weiermann (1993) have the equivalence with the well-order of ϑ(Ω^ω) over RCA₀; G. Buriola and A. Weiermann (arXiv 2511.11297) separate two forms of the theorem with labels by their ordinals. We claim no priority for any row.

## 7. What is checked, and what is open

All names are in the Lean namespace `LogicUnity.CrossRepo.WeakBase`.

| Statement | Lean names |
|---|---|
| Theorem 1, row by row | `Uni.gf_ne_iff_prv`, `Uni.fo_mo_iff_prv`, `Uni.covc_iff_ml`, `Uni.cov_iff_mg`, `Uni.fu_iff_ft`, `Uni.kt_iff_kp` |
| (C₂) ⟺ (C₂′) | `Uni.cov_nt_prv` |
| Theorem 2, step by step | `Gts.SepFG.full`, `Gts.SepHG.full`, `Gts.SepKG.full_covc'`, `Gts.OrdAG.full_cov'`, `Gts.OrdBG.full_fu`; for K and K⁺ `Gts.OrdCG.full` |
| Order types of the systems | `Std.expr_type`, `Std.Mt.mo_type`, `Std.Lad.ml_type`, `Std.Lad.mg_type`, `Std.Lad.ft_type`, `Std.Lad.kp_type` |
| Maximal order types; the definition | `MaxTy.gf_max`, `fo_max`, `cod_max`, `rec_max`, `fu_max`, `kt_max`; `MaxTy.MaxType` |
| (C₂′), and exchange in h | `MaxTy.nt_max`, `MaxTy.sw_max` |
| Heights and values on the tables | `MaxTy.rec_height`, `MaxTy.rec_values`, `MaxTy.rec_ranks` |
| Finite forms: equivalences; separations | `Feq.ftm_fnd_iff_prv`, `FinCod.flc_iff_sml`, `FinTap.flm_iff_smg`; `FinCod.ladder`, `FinCod.ladder_pa` |
| Π¹₁-CA₀ derives (K₄) | `Kpi.pi1_kt` |

- **Lean does not check that the formal sentences say what this text says.** For (K₁) and (C₂′) the theorems `Uni.gf_std` and `Uni.nt_std` restate them on ℕ for an ordinary inductive type of terms. The maximal order types are stated for such types directly.
- Theorem 3 is about ℕ, with the usual means of Lean. RCA₀ does not speak of these ordinals.
- **By hand:** the translation into ϑ, and the comparison with the paper on the big Veblen number.
- **Open:** a second reading; finite forms for (K₃) and (K₄), and an equivalence for that of (K₂); bounds for n; the weakest system that derives the statements; a description of (C₁) by terms; whether all three extra members of K⁺ are needed.

The repository is private; a reader needs a copy of it to check the proofs.
