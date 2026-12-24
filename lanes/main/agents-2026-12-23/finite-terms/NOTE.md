# finite-terms: the finite form on plain terms instead of tapes

24 December 2026. Claim: `2026-12-24-1645-claude-opus56-finite-terms.md`. Component 5. No safeguard stopped this work.

## Missing

1. No converse, no bound for n, and no comparison of the finite form for terms with the one for tapes (`flmArSent`) in either direction.
2. The sentences have no set variable, but they were not brought to the form ∀k ∃w θ with θ bounded, as `flmPi2` was. `u2Sent` is still written with quantifiers over sets.
3. Literature: Friedman's posts of 1998 and 2006 on the list FOM could not be opened (error 404); Smith's and Simpson's papers of 1985 were not opened. What section 4 says about them is second-hand and marked so.
4. I found no printed statement for exactly these symbols. That is not a claim that there is none: the search was short.
5. `RoadRootWeakBase.lean` does not import `RoadWeakBaseFiniteTerms`; I changed no existing file.

## 1. The statement [Lean]

> For every k there is n such that among any n terms t_0, …, t_(n−1) over a constant c, g (one place) and f (three places), where t_i has at most k + i symbols, some t_i is embedded in a later t_j.

`ftmSent`. Embedded: s goes into an argument of t, or both begin with the same symbol and the arguments are embedded place by place (`T3.Le`). `ftcSent` is the same for the terms over c and f only.

- No set variable, free or bound: `ar_ftm`. What it says in a model: `tru_ftmSent`; on ℕ, with an ordinary inductive type of terms: `ftm_std`.
- True on ℕ: `ftm_nat`, `ftmSent_nat`, `ftcSent_nat`. By compactness from `gfSent_nat`, for any bound on the symbols that depends on k and i only (`T3.finite_form`).

## 2. What RCA₀ derives from it [Lean]

| Hypothesis | Conclusion | Name |
|---|---|---|
| terms over c, g, f | **no contradiction in the usual system with set variables** (comprehension for formulas without quantifiers over sets, induction for all formulas) | `ftm_u2_prv`; for S: `ftm_s_prv` |
| terms over c, f | **no contradiction in the usual Peano arithmetic** | `ftc_pa_prv`; for PAT: `ftc_pat_prv` |
| terms over c, g, f | the finite form for c, f; PAT; Peano arithmetic | `ftm_ftc_prv`, `ftm_pat_prv`, `ftm_pa_prv` |

In every model: `s_of_fin`, `pat_of_fin`. The second row was not asked for; it needs only A's map for the notations below ε₀, which never uses g.

## 3. The growth: k + i is enough at once

- **For an arbitrary code u no linear bound is claimed.** The map writes a coefficient k of a notation as a term with 3k + 1 symbols (`sy_NU`), so the size is measured against k itself, not against its digits.
- **For the codes in use it is linear.** The notations of the reduction of S have only φ_0 and φ_1 (`Lo`, N:finite-sets), and all exponents in their sums are 0. So the term has at most 6 + E·(number of terms of the notation) symbols, E fixed (`sy_QS`, `sy_Qs`).
- `slow2` was written for any factor W: after repeating each notation W + 1 times, W·(number of terms) ≤ K + t. With W = E the terms have at most 6 + K + t symbols. No larger bound is needed at first.
- For PAT: a notation x below ε₀ has a term with at most 1 + 3·(letters of x) symbols (`sy_EE`). Each notation a is used three times, as ω^a·(c+1) with c = 2, 1, 0 (`beat`); the factor 3 is gone.

## 4. What is known, and what is new here

*Read by me:*

- **The statement is a special case of a theorem of Friedman.** Gallier, "What's so special about Kruskal's theorem and the ordinal Γ₀?", Theorem 5.1: for a finite set Σ and every k there is n such that for all trees t_1, …, t_n with labels in Σ and |t_m| ≤ k(m+1), some t_i is embedded in a later t_j. With Σ = {c, g, f} and a fixed number of places his embedding (Definition 4.11) is ours, and for k ≥ 1 our bound is below his.
- The same survey says that this theorem, for trees with any number of branches, is not provable in ATR₀, and refers to Simpson for the proof. This is about all trees, not about our three symbols.
- Freund, "Unprovability in Mathematics" (arXiv 2109.06258): for binary trees Kruskal's theorem is equivalent over RCA₀ to the well-foundedness of ε₀ (his Remark 6.10; de Jongh, unpublished; from below Gentzen); it is not provable in ACA₀ (Theorem 6.8). He says that a finite form by Friedman is not provable in Peano arithmetic. So for Peano arithmetic already symbols with two places are known to be enough, fewer than our f with three.

*Second-hand:*

- From the summary of a web search, posts not opened: Friedman's post of March 2006 states the form with at most i + k vertices for unlabelled trees; R. L. Smith, "The consistency strengths of some finite forms of the Higman and Kruskal theorems" (1985), is the reference for the strength of such forms. Weiermann, "An application of graphical enumeration to PA" (2003), treats bounds of the kind k + r·log i, with a threshold given by Otter's constant. So a linear bound is not the smallest that is known to work.
- From N:wo-kruskal (E's message): the largest order type of the terms over c, g, f is at most ϑ(Ω³+Ω) by a theorem of Van der Meeren, Rathjen and Weiermann.

**Not new:** the statement, its truth and its proof, the idea of slowing a descent down, and that such finite forms exclude contradictions.
**New in this library:** the implications for exactly these symbols, as derivations in RCA₀ checked in Lean, down to the bound k + i. Whether this has been written down elsewhere for these symbols I do not know.

Nothing is claimed on independence. That a consistent system does not prove the finite sentence would follow with Gödel's second theorem for that system, which is not in the library.

## 5. One sentence for the pages

"For every k there is n such that among any n terms over a constant, a symbol with one place and a symbol with three places, the i-th with at most k + i symbols, an earlier one is embedded in a later one; RCA₀ derives that this excludes a contradiction in arithmetic with set variables and comprehension for formulas without quantifiers over sets."

`texts.py`: line 9 of the table in `ROADMAP.md`, and a paragraph in `lanes/main/weak-base/EXPOSITION.md` (each old text occurs once; `--apply` is for the main thread).

## Files and checks

`RoadWeakBaseFiniteTermsMap.lean` (symbols, bounds, the two theorems in every model), `RoadWeakBaseFiniteTerms.lean` (sentences, derivations, ℕ). Official build: 7086 jobs, exit 0; axioms propext, Classical.choice, Quot.sound. Used: `QQ_refl`, `EE_refl` (N:wo-kruskal), `slow1`, `slow2`, `small_dsc` (N:finite-sets), `Fnl.slow`. Of section 3, the remark on arbitrary codes is by hand; section 4 is quoted.
