# kruskal-link: Kruskal's theorem for branching at most three, KT(Σ) and the canonical codes, in every model of RCA₀

24 December 2026, Claude (Opus 5.6), subagent. Modules `RoadWeakBaseKruTree` (trees, embedding), `RoadWeakBaseKruKt` (the three points and the link), `RoadWeakBaseKruStd` (ℕ). No existing module changed. Names below are in the namespace `Kru`.

## 1. Weak or missing

1. **The strength of the hypothesis is not checked here.** That KT_ℓ(3) is equivalent over RCA₀ to "X well-ordered ⇒ ϑ(Ω³·X) well-ordered" is Theorem 3.1 of the paper [source]; I read the definitions and the statement, not the proof. Nothing is claimed on strength or independence, and nothing is reversed beyond point (iii).
2. (iii) gives only the case of one label, KT(3) of the paper. KT(Σ) ⇒ KT_ℓ(3) is neither proved nor claimed.
3. No second reader. The definitions `QO`, `Wqo`, `Kt`, `Kem`, `KTl`, `Kfin` are new.
4. The theorem holds in every model; it is not yet a sentence for `Prv RCA` like those of `finite-linear`.
5. That the principle for the remark's embedding implies the one for the printed embedding is not proved (only the converse, `KTl.remark`). Not needed: both give KT(Σ).

## 2. The remark of the older PROOF.md (end of section 10): right

Points (i), (ii), (iii) are right, with the inductions named there. **Its embedding is not literally Definition 1.5 of the paper**, as the remark says itself. I read the PDF of arXiv 2511.11196v2, Definitions 1.1 to 1.6 and Theorem 1.1:

* Definition 1.5: t ≼ s if (1) t = p[], s = q[], p ≤ q; or (2) t ≼ s_i for a subtree s_i of s; or (3) t = p[t₁,…,t_n], s = q[s₁,…,s_m], p ≤ q, and there are i₁ < … < i_n ≤ m with t_k ≼ s_(i_k). By Definition 1.3 the form p[t₁,…,t_n] has n ≥ 1.
* So in print p[] goes below q[s₁,…,s_m], m ≥ 1, only through a subtree; in the remark it is enough that p ≤ q.
* Both are formalized: `Kem Q e`, e = 0 the printed one, e ≠ 0 the one of the remark. The remark's claims on the difference are proved: the printed relation is contained in the other (`kem_mono`); they agree on closed terms of Σ (`kem_code`, for each e) and for one label (`kem_one`, for all labels comparable).

## 3. Proved [Lean], in every model of RCA₀

* **`kem_printed`**: `Kem Q 0` satisfies the three clauses of Definition 1.5, the third with a coded sequence of increasing indices (`fe_index`). `kem_refl`, `kem_trans`: a quasi-order on the trees, as the paper observes. Q is any quasi-order whose field and relation are sets of the model; a finite Q is a special case.
* `Kt D n t`: t has labels in D and at most n subtrees at each node (Definitions 1.3, 1.6); `kt_cons`, `fo_iff`.
* `KTl 𝔐 0 n` is KT_ℓ(n) of Theorem 1.1: for each quasi-order Q of the model, if each sequence in Q is good, so is each sequence of trees.
* (i) `pigeon`: c + 1 numbers below c, given by a code, are not all different, also for nonstandard c. `fin_wqo`: a finite antichain is wqo.
* (ii) **`kt_of_ktl`**: KT_ℓ(3) ⇒ KT(P, Q) for all numbers P of constants and Q of ternary symbols of the model. `kt_of_fin`: P + Q labels, only equal ones comparable, are enough.
* (iii) **`one_of_kt`**: KT(Σ) ⇒ the case with one label, for both embeddings.
* **The link, `wo_of_ktl`: KT_ℓ(3) ⇒ the canonical codes are a well-order.** `wo_of_fin`: eight labels are enough.
* **On ℕ, `ktl_nat`: KT_ℓ(n) is true for each n**, for both embeddings. So the hypothesis is not empty, and the coded definition is not false by accident. By a minimal bad sequence and Higman's lemma of mathlib; not a proof in RCA₀.

## 4. Second reading of `RoadWeakBaseRstCov` and `RoadWeakBaseRstStd`: no error

I wrote part of the modules below them, so this is a reading of these two modules only.

| Theorem | Verdict |
|---|---|
| `Rcg`, `rcg_mem` | right: `prs U ≠ 0` is the first part of `Cod` and of `Cov` |
| `cov_good` | right: KT(Σ) for the trees of src U; the values must be recognized tapes, as stated; nothing about the order is used |
| `break_of`, `break_src`, `break_cov`, `break_can` | right: one sequence, one pair, no KT(Σ), no condition on the numbers U_n. `break_src` and `break_cov` use (8) through `cLt_iff`; `break_can` uses only `cover_clash` |
| `no_descent_of_cov` | right; the statement of `no_descent_codes` |
| `cod_prt` | right as a reduction; both hypotheses are written in the statement and in the text above it |
| `cod_prt_std` | right; from the library, with ranks, as its text says |

Independent test of section 3 of `../finite-rest/NOTE.md` [computation], `scratch/reading2.py`, with the program written from the paper text (`../finite-paper/scratch/text.py`): 25814 legal sources with only 215 different tapes; sources with the same rows had the same p⟨0⟩, as equal expressions; print(p) was a canonical code, with the value of p, for all of them (largest tape 462 rows). Many of these sources differ only in kids that no letter names.

## 5. Checks

Official build exit 0 (5874 jobs, `scratch/build.log`, not committed). Kernel replay of the three modules exit 0 (`scratch/kernel2.log`; `kernel.log` is a failed run: my command lacked a search path). `scratch/Ax.lean`: 19 theorems here and 4 of `RoadWeakBaseRstCov`, each with exactly `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`.

## 6. Suggested text

**ROADMAP.md**, row FINITE PROOF. Old: "Models of RCA₀ are defined and the frame holds in them [Lean, audit C2, N:weak-base]."
New: the same, followed by "In every model of RCA₀, Kruskal's theorem for trees with at most three children and labels in a wqo, KT_ℓ(3) of arXiv 2511.11196v2, implies KT(Σ) and so the well-order of the canonical codes (`Kru.wo_of_ktl`) [Lean, not audited, N:kruskal-link]; the strength of KT_ℓ(3) is [source], not checked."

**ROADMAP-DETAILS.md**, "Calibration". Old: "KT(Σ) follows from Kruskal's theorem for ordered trees of branching ≤ 3 with wqo labels, equivalent over RCA₀ to ∀X (WO(X) → WO(ϑ(Ω³·X))) [source read in part: Buriola–Weiermann, arXiv 2511.11196v2, Thm 3.1; hand]."
New: "KT(Σ) follows from Kruskal's theorem for ordered trees of branching ≤ 3 with wqo labels, KT_ℓ(3), in every model of RCA₀ (`Kru.kt_of_ktl`), with the embedding as printed in Definition 1.5 of Buriola–Weiermann, arXiv 2511.11196v2 (`Kru.kem_printed`); eight labels, only equal ones comparable, are enough; conversely KT(Σ) gives the case of one label (`Kru.one_of_kt`) [Lean, not audited; `lanes/main/agents-2026-12-23/kruskal-link/NOTE.md`]. KT_ℓ(3) is equivalent over RCA₀ to ∀X (WO(X) → WO(ϑ(Ω³·X))) [source, Thm 3.1 there; its proof not checked here]."

**lanes/main/mixed/EXPOSITION.md**, section 5. Old: "It follows from Kruskal's theorem for trees with at most three children at each node and labels from a well-quasi-order *(hand)*."
New: "It follows from Kruskal's theorem for trees with at most three children at each node and labels from a well-quasi-order, in every model of RCA₀ [`Kru.kt_of_ktl`]."
