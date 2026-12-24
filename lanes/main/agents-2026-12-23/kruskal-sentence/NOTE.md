# kruskal-sentence: KT_ℓ(3) as one sentence, and the chain KT_ℓ(3) ⇒ KT(Σ) ⇒ well-order derived in RCA₀

24 December 2026, Claude (Opus 5.6), subagent. Modules `RoadWeakBaseKrsSent` (276 lines), `RoadWeakBaseKrsMain` (62 lines) in `lean/LogicUnity/CrossRepo`; nothing existing was changed. KT_ℓ(3): Theorem 1.1 of G. Buriola and A. Weiermann, arXiv 2511.11196v2, for branching degree at most 3.

## Weak, missing

1. No second reader for the two modules. To read: the formula `ktlX` with its parts (`qoX`, `seqX`, `pairX`, `wqoX`, `treesX`, `embsX`, `concX`; 45 lines), and the statement of `ktl_main`.
2. The derivations exist by the completeness theorem (`prv_iff`); none is written down.
3. **`ktlX` does not contain Definition 1.5 literally.** The clauses `embsX` are for lists of trees ("the trees of the list x go, in order, into different trees of the list y"); G(i) embedded in G(j) is said as "[G(i)] goes into [G(j)]". That this is the
   printed relation is a theorem, not the form of the formula: `embs_fe` with `Kru.kem_printed`, stated again in `ktl_notions`. N:audit-kruskal has a statement (not a formula) with the printed clauses (`again_iff`).
4. The clauses for E determine E only on lists of trees with labels in D, not on other numbers. So there can be several E; each gives the same statement (`sat_concX`). T is determined on all numbers (`treesX_iff`).
5. `ktl_main` speaks about models in the lowest universe, as `rca_main` does.
6. Only three subtrees: `treesX` lists the four forms q[], q[a], q[a, b], q[a, b, c]. A sentence for another bound n needs another `treesX`.
7. Nothing is said on the strength of KT_ℓ(3) or KT(Σ), no converse, no independence. That stays [source].

## Proved [Lean]

| Name | Statement |
|---|---|
| `ktlX`, `ktlSent` | for all sets D, L: if L is reflexive and transitive on D and each sequence in D has i < j with q_i ≤ q_j, then for all sets T, E, G that satisfy "T are the trees", "E is the embedding", "G is a sequence in T" there are i < j with G(i) embedded in G(j). `ktlSent` is the translation to 0, 1, +, ·, <, ∈ |
| **`tru_ktlSent`** | in each model 𝔐 of RCA₀: `ktlSent` is true iff `Kru.KTl 𝔐 0 three` (e = 0: the printed embedding) |
| `oneSent`, `tru_oneSent` | the case D = {0} with equality, KT(3) of the paper: iff `Kru.Kfin 𝔐 0 three 1` |
| **`ktl_kt_prv`** | `Prv RCA (ktlSent ⟹ ktSent)` |
| **`ktl_cod_prv`** | `Prv RCA (ktlSent ⟹ codSent)` |
| `kt_one_prv` | `Prv RCA (ktSent ⟹ oneSent)` |
| `ktlSent_nat`, `oneSent_nat` | both are true in ℕ |
| `allSent_not` | RCA₀ refutes `allSent`, that is `ktlSent` without the hypothesis "Q is wqo" (labels: all numbers with equality; trees n[]). So the clauses can be satisfied, the conclusion can fail, and the hypothesis is used |
| **`ktl_main`** | ktlSent → ktSent, ktSent → codSent, ktSent → oneSent are derivable in RCA₀, and in each model the four sentences say what they should, written out with `QO`, `Kt`, `Kem`, `Tr`, `Emb`, `Cod`, `cLt` and sets of the model that are functions |
| `ktl_notions` | the clauses of `Kt` (four forms) and `Kem` (Definition 1.5) in every model |

Sizes [computation, `scratch/Read.lean`] (atomic formulas, connectives, quantifiers): `ktlX` 322, `oneX` 267, `allX` 270 (`ktX`: 252); translated: `ktlSent` 9362, `oneSent` 8892 (`ktSent`: 4057).

Checks: official build exit 0 (5899 jobs); kernel replay of both modules exit 0; `#print axioms` for the theorems above: only propext, Classical.choice, Quot.sound; no `sorry`, no `native_decide`.

## Second reading of `RoadWeakBaseMain`

**`rca_main` and `nat_main` say what the head of the file says.** Two small points about the head, none about a theorem:
- The head says of `nat_true`: "on ℕ the three sentences say what they should in terms of the library". The theorem has such an equivalence for `ktSent` and `codSent` only. For `linSent` it says only that it is true (the meaning on ℕ follows from `rca_main` and `nat_main`).
- The list "One needs: …" leaves out `sig4`. It is the number 1+1+1+1; with it `Tr sig4 sig4` are the trees with four constants and four ternary symbols.

**The four formulas** `dCod`, `dcLt`, `dRcg`, `dCov` [computation, `scratch/Read.lean`, on the constants of the statements]:
- None of them occurs in the statement of `rca_main`, `nat_main` or `nat_true`. B's remark is right.
- `dCod` and `dcLt` are inside the definitions of `linSent` and `codSent`, as they must be. If these sentences are not unfolded, none of the four is reached from any statement, also not through the definitions of `Tr`, `Emb`, `Cod`, `cLt`. So a reader who takes the
  meaning of the sentences from the third part of `rca_main` need not read them. The same holds for `ktl_main`.
- `dRcg`, `dCov` are not reached at all; they belong to `covSent`, which is not in the file.

Not read again: the definitions `Tr`, `Emb`, `Cod`, `cLt`, `RCA`, `Prv` (N:audit-method, N:audit-final).

## Suggested texts

**ROADMAP.md**, old (once):
> implies KT(Σ) and so the well-order of the canonical codes (`Kru.wo_of_ktl`) [Lean, second reader N:audit-kruskal; N:kruskal-link]

new:
> implies KT(Σ) and so the well-order of the canonical codes (`Kru.wo_of_ktl`) [Lean, second reader N:audit-kruskal; N:kruskal-link]; as sentences, both implications are derivable in RCA₀ (`ktl_main`, with the meanings written out) [Lean, not audited, N:kruskal-sentence]

**ROADMAP-DETAILS.md**, old (once):
> conversely KT(Σ) gives the case of one label (`Kru.one_of_kt`) [Lean, second reader `lanes/main/agents-2026-12-23/audit-kruskal/NOTE.md`; `lanes/main/agents-2026-12-23/kruskal-link/NOTE.md`].

new:
> conversely KT(Σ) gives the case of one label (`Kru.one_of_kt`) [Lean, second reader `lanes/main/agents-2026-12-23/audit-kruskal/NOTE.md`; `lanes/main/agents-2026-12-23/kruskal-link/NOTE.md`]. KT_ℓ(3) is also one sentence `ktlSent`, from a formula `ktlX` of 322 symbols written by hand; in every model of RCA₀ it says KT_ℓ(3) with the printed embedding (`tru_ktlSent`). RCA₀ derives ktlSent → ktSent → codSent and ktSent → oneSent, the case of one label (`ktl_main`); ktlSent is true in ℕ, and without the hypothesis that the labels are wqo RCA₀ refutes it (`allSent_not`) [Lean, not audited, `lanes/main/agents-2026-12-23/kruskal-sentence/NOTE.md`].

**`RoadWeakBaseMain`**: for the reading, "[Lean, second reader N:kruskal-sentence]" where `rca_main` is quoted.
