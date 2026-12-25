# Independent reading of `laver-periods/TEXT.md` (target `laver-read`)

25 December 2026. Sections 2 and 3 were read against the sources before `laver-periods/NOTE.md` was opened. Sources: arXiv 2610.06106v1 (only version), 2501.06733v5 (newest), math/9209202v1.
Nothing was sent.

## 1. Quotations
Conjectures 1 and 2, Qi's Theorem 1.1 and Theorem 4.4 of Dougherty–Jech (DJ), with the remark on PRA, are quoted correctly. The paper prints "lim".

## 2. Marks

| Step | Mark | Remark |
|---|---|---|
| Section 2, step 1 (PA: limit gives U) | right | |
| step 2 (G provably total) | right | soundness of PA used here only |
| step 3 (F(n+1) = G(F(n)+1) − 1) | right | DJ 4.3 and corollary; the first-row periods are non-decreasing in m by projection; F = 0, 1, 2, 4 fits |
| step 4 | right | now applied to F + 1, so that "dominates" may also mean ≥ |
| version from published results only | right | |
| section 3, the algebra on ω | right with a gap, wording corrected | with composition DJ have a two-sorted algebra on P_∞. That its elements are determined by their functions is known for A_∞ only (DJ, section 10), so "a set of functions" was too much |
| Lemma A (Qi 2.5) | right | |
| Lemma B (Qi 2.27, 2.28) | right | the intermediate embedding of Qi 2.19 is covered |
| Lemma 3.1 of Qi | was: right with a gap; now proved | new Lemma C, by hand from tables up to A₁₃ (`scratch/small_values.py`) |
| κ₃¹⁰ < κ₄ | cited (Dougherty) | replaced by κ₃¹⁰ < κ₅, proved in Lemma C; F(n+4) in place of F(n+3) |
| slip in Qi 3.6 | right | step 1, harmless |
| slip in Qi 3.21 | right | limit step only: "≥" |
| slip in Qi 3.23 | **wrong in the text, corrected** | reading "≥" does not repair it: H_{ε₀[N−1]}(N−1) < H_{ε₀}(N−1) = H_{ε₀[N−1]}(N). Lemma 3.20 gives the missing step. `laver-periods/NOTE.md`, section 3, has the same remark |
| Theorem 2 as a whole | right, resting on Qi's proof as written | Lemmas 3.9, 3.13, 3.15 of Qi read, not derived again |

**Refuted:** that PA (or PA with all true Π⁰₁ sentences) proves lim τⁿ(1) = ∞. **Open:** whether the limit is true; whether lim sup = ∞ holds without a large cardinal (it follows from U); whether PA
proves lim sup = ∞.

## 3. The Dougherty–Jech sentence
Confirmed: section 9, proof of Theorem 9.1, in brackets: "The results in later sections of that paper use only the properties of an extended two-sorted embedding algebra, so the stronger lower bounds
obtained there also apply to any nontrivial embedding algebra or two-sorted embedding algebra." For section 2 of Dougherty's paper they say that it is "not hard to check". It is a remark, not a proof. The text now
quotes it and does not need it.

## 4. Published before?
Nothing found. arXiv: one version of the paper; the listing for "Laver tables" and "Laver algebras" shows no later paper; Qi v5 does not treat other sizes. The pages of both authors
list the paper ("submitted") and a talk, "On Laver algebras and their embeddings" (BIRS Oaxaca, 15 August 2025), without slides; no abstract or video was found. The README of laver-table-results does not mention the paper.
Not covered: Semantic Scholar refused (429), so there is no list of citing papers.

## 5. Changed and proposed
Changed in `TEXT.md`: title and summary as a question; the points of section 2 above; Proposition 2.4 in place of 2.3 for the power of two; "m ≥ 3" at 3·2^m, as in the note; "remarks" for "corrections".
Proposed, not done: (a) for sending, a short letter with the question, steps 1 to 4 and the version from published results, and sections 3 to 6 as an appendix; (b) in `laver-periods/NOTE.md` correct the remark on Theorem 3.23 and the
row on Lemma 3.1. Sections 4 to 6 were not checked beyond the three remarks of section 6, which are right, and the computation was not repeated.
