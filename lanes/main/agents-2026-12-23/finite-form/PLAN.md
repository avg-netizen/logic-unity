# finite-form: plan

24 December 2026, Claude (Opus 5.6), subagent. Hand arguments, to be checked in Lean. No obstacle seen; I go on.

**Size of a tape: the number of its rows.** It does not depend on the coding of sequences, and there are finitely many recognized tapes with a given number of rows.

**Finite statement, for a function B.** For all k there is n such that for every s: if for all i < n the entry sᵢ is a proper list (`Ls`), is recognized (`Rcg`) and has at most B(k,i) rows, then there are i < j < n with sᵢ covered by sⱼ. (s is a number that codes a finite sequence; no set variable.) `Ls` was added after the first version of this plan (D saw the same gap): `Rcg U` alone says only that the parser is defined at U, and `rcg_rows`, which gives the finite number of tapes on ℕ, needs `Ls U`. Whether `Rcg U` implies `Ls U` is not decided here.

**The bound: B(k,i) = 2^(k^(i+1)).** This is better than the iterated exponential that I had expected. Reason: the reduction never makes new derivations. Every leaf of every tree is one of the finitely many subderivations of the given derivation d, with other numbers for its variables. So only the numbers and the count of the nodes grow.

**What is measured on a tree T** (codes of trees are not measured; they would give a tower):
- D: a bound for the codes of the derivations at the leaves; it does not change.
- R: a bound for the numbers in the assignments at the leaves.
- s(T): s(sL d ρ) = d, s(sR T) = s(T) + 1, s(sK C T U) = s(T) + s(U).
- Formulas are not measured. A witness is the value of a term *of a leaf*, not of a cut formula.

**Values.** The value of a term t ≤ D is at most V = (R + D + 2)^D.

**One step `ch m T`, m ≤ V.** The leaves keep D, and R becomes V. Size, with E = V·D:

| Case | Size of the premise |
|---|---|
| leaf, no induction | ≤ D |
| leaf, induction: chain of n cuts, n ≤ V the value of a term | ≤ D + V·D |
| cut, both formulas principal: one side is replaced by its premise w, w ≤ V a witness | s(T) + E |
| cut, C a true literal: the other side alone | ≤ s(T) |
| cut, other cases: one side is replaced | as for that side |
| `sR T`, T a cut: two copies | 2·(s(T) + E + 1) |
| `sR T`, otherwise | as for T, plus 1 |

A second doubling does not happen: after the first the last rule is a repetition. In all: s(ch m T) ≤ s(T) + E if the last rule is not a repetition, and ≤ 2·(s(T) + E + 1) always.

**Along the sequence.** Let K = 2D + 4 and a₀ = K, aᵢ₊₁ = K·aᵢ. Then Rᵢ + D + 2 ≤ 2^aᵢ and sᵢ ≤ 2^aᵢ for all i; so sᵢ ≤ 2^(K^(i+1)).

**The tape of a notation a.** Let ℓ(0) = 0, ℓ(ω^e·(n+1) + r) = (n+1)·(1 + ℓ(e)) + ℓ(r). Then ℓ is additive for the natural sum and ℓ(ω^e) = 1 + ℓ(e), so ℓ(tO T) ≤ s(T). The source `epsS a` has two seeds, one kid, and a word of 1 + ℓ(a) letters; each letter after the first gives one row. The kid is copied once: the letter 0 occurs only at the front, all letters of the word of a are links (`epsS_eq`, `leng_eT`). So the tape Stem ++ R₀(epsS a) has c + ℓ(a) rows with a fixed c. It is recognized (`prs_rows`), and its order is that of a (`unique_reading`, `sLt_eps`).

**How k enters.** From a derivation d of the empty sequent: k = 2d + 4 + c. The statement gives n; the tapes of the first n notations satisfy the bound and descend, so no earlier one is covered by a later one (`cov_clash`).

**On ℕ.** For given k assume that no n works. The recognized tapes with at most B(k,i) rows are finitely many for each i. So there is an infinite sequence without a pair i < j as wanted (compactness), against the good pairs from KT(Σ) on ℕ (`cov_good`). No hypothesis is expected.

**Modules.** `FnfPow` powers in a model; `FnfTree` measures and the step; `FnfTape` ℓ and the rows; `FnfSen` the sentence and the derivation; `FnfStd` truth on ℕ. About 700 lines.
