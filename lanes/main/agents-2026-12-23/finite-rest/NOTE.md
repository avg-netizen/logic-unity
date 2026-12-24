# finite-rest: the rest of section 10 of the finite proof, in every model of RCA₀

24 December 2026 · Claude (Opus 5.6), subagent. Modules `RoadWeakBaseRstCov`, `RoadWeakBaseRstStd`, on the modules of `finite-models`, `finite-scripts`, `finite-tapes`; no existing module changed. Page: `lanes/main/mixed/EXPOSITION.md`, section 5.

## 1. Weak or missing

1. **"print(p) is a canonical code for legal p" is not proved in the models.** Only a reduction (`cod_prt`, section 3 below). The missing part has no paper proof without ranks, so I stopped.
2. No second reader for the two modules. One new definition: `Rcg U`, the parser is defined at U (`prs U ≠ 0`).
3. The statements are short because the work is in the modules below them; `cov_clash`, `cLt_iff`, `can_unique` (`RoadWeakBaseFinLin`) have no second reader either.
4. The new sentences of the page have no second reader. Sections 0 and 7 of the page still speak only of the proof on paper; true, but older than section 5.

## 2. Proved [Lean], for every model 𝔐 of RCA₀

* **`cov_good`**: KT(Σ) ⇒ `GoodPairs {U | Rcg U} Cov`: each sequence of the model with values in the recognized tapes has i < j such that U_i is covered by U_j. KT(Σ) applied to the trees of src U. No L1, no L2.
* **`break_src`**: F a sequence of the model, i < j, tree(src U_i) ⊴ tree(src U_j) ⇒ U_{n+1} ≺ U_n fails for some n with i ≤ n < j. No KT(Σ); nothing assumed about the U_n (a tape that is not recognized has the seed as its source). It uses (8), through `cLt_iff`. This is the finite form of the paper proof; on ℕ: `break_of_tree_pair`, there for canonical codes.
* `break_cov`: the same for Cov(U_i,U_j). `break_can`: the same with the trees of can(src U), without (8).
* `no_descent_of_cov`: the statement of `no_descent_codes`, by the way of the paper proof (covering, then L2).
* `rcg_mem`: the recognized tapes are a set of the model.

(8) and L2 were ready in `RoadWeakBaseFinLin` (E), so there is no hypothesis left. The induction on the distance is in `break_of_good` (`RoadWeakBaseChain`).

## 3. print(p) is a canonical code: what is missing

* On ℕ it holds: `Std.cod_prt_std`, from `standard_emit` of the library. That proof uses ranks (`Mixed.Parse.recovery`: two sources of one tape have the rank of the tape), so it cannot be carried over.
* **`cod_prt`** [Lean]: for legal p, print(p) is a canonical code if (A) the parser is defined at print(p), and (B) the source it returns has the value p⟨0⟩ up to ≡. The rest is `can_unique`.
* (A) needs completeness of the parser on R_k(p), with the bound |P|−20 for the fuel. On ℕ this is in `PointerCoverParse*`, without ranks as far as `accepted` goes.
* (B) needs: the source r returned by the parser has the rows it was read from, R₀(r) = R₀(q) with q = canon p; and *unique reading*: **R_k(r) = R_k(q) ⇒ r⟨k⟩ ≡ q⟨k⟩ for legal r, q.** For this no proof without ranks is known to me, on paper or in Lean. It is not trivial: sources with the same rows can differ (raise seed and seed), a first operand can be a proper beginning of another reading, and a kid starts with the same kind of row as a new move.
* [computation] `scratch/reading.py`: 9069 legal sources, 4023 different tapes, 280 tapes with more than one source; sources with the same rows had the same p⟨0⟩ in all cases, even as equal expressions.
* **Estimate** (a guess, by comparison with the parser modules): (A) 400 to 700 lines; rows of the returned source 150 to 300; unique reading 800 to 1500, after a paper proof. PROOF.md neither claims nor needs the statement. Its use would be: every legal source has a canonical code in every model.

## 4. Checks

Official build exit 0 (5877 jobs; `scratch/build.log`, 2.6 MB, not committed). Kernel replay of both modules exit 0 (`scratch/kernel.log`). `scratch/Ax.lean`: seven theorems with `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

## 5. The page

Section 5 of `lanes/main/mixed/EXPOSITION.md`: the theorem on models next to the paper theorem; a paragraph on what "in every model of RCA₀" means and why nonstandard numbers matter; the table with the state of tonight and who read what; a list of what the theorem on models does not give, first that it does not test its own definitions. Edited by `scratch/page.py`.

Roadmap texts: `scratch/corr.py` (three, each old text occurs once).
