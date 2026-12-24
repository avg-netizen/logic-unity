# audit-kruskal: second reading of `RoadWeakBaseKruTree` and `RoadWeakBaseKruKt` (commit 65b0942)

24 December 2026, Claude (Opus 5.6), subagent. Not the author of these modules. Read: both modules, `RoadWeakBaseKruStd`, `kruskal-link/NOTE.md`, and pages 7 to 9 and 19 to 20 of the PDF of arXiv 2511.11196v2 (Definitions 1.1 to 1.6, Theorems 1.1 and 3.1), opened again for this reading.

**No error.** `KTl 𝔐 0 three` says KT_ℓ(3) of the paper, inside the model.

## Weak or missing

1. The reader is another session of the same model as the author.
2. Only definitions and statements were read against the paper; that the proofs are correct is what Lean checks. Theorem 3.1 of the paper (the strength of KT_ℓ(3)) was not checked; it is quoted rightly, for each n.
3. KT(Σ), `Cod` and `cLt` were not read again; they have second readers (`audit-method`, `audit-final`).
4. The paper defines a well-order by transfinite induction for all sets, `WO` here by "linear, and no sequence of the model descends". Over RCA₀ this is the same for sets of the model [standard, not proved here]. It matters only for the reading of `wo_of_ktl`.

## Independent control [Lean], `scratch/Again.lean`

Written from the page, without `Fe`, `Kem`, `QO`, `Wqo`:
- `Clauses`: the three clauses of Definition 1.5 for any relation R. `kem_clauses`: `Kem Q 0` satisfies them.
- **`unique`**: on trees with labels in Q and branching degree at most n, `Kem Q 0` is the **only** relation (given by a bounded formula with parameters) that satisfies them. So `kem_printed` does not only describe the relation, it determines it, also at nonstandard trees.
- **`again_iff`**: `KTl 𝔐 0 n` iff `Again 𝔐 n`: for all sets D, L of the model with L reflexive and transitive on D and every sequence in D good, and for each set E of the model that satisfies the three clauses on the trees, every sequence of trees is good for E.
- `link`: `Again 𝔐 three` implies KT(Σ) and the well-order of the canonical codes. `nat`: `Again` holds on ℕ for each n. Axioms: the three standard ones.

## Verdicts

| Item | Verdict |
|---|---|
| `QO` | Definition 1.1. L may contain pairs outside D × D; they are never used, since all labels lie in D |
| `Wqo` | Definition 1.2: every sequence of the model in Q is good, with i < j |
| `Kt`, `Fo` | Definitions 1.3 and 1.6: label in D, a list of at most n subtrees, each again such a tree. `fo_iff` shows that lists are lists (`Ls`) |
| `Fe`, `Kem` | Definition 1.5 for e = 0. In clause 3 the condition ts ≠ 0 of `kem_printed` is not printed, but follows from n ≥ 1 |
| "p[] in q[s₁,…]" | the paper's clause 3 has n ≥ 1, since Definition 1.3 writes a tree without subtrees as q[]. So the printed relation has this case only through a subtree; the note says this rightly. Printed and remark's relation are kept apart by e |
| `KTl` | Theorem 1.1, part 3, for e = 0; n may be nonstandard |
| `Kfin`, `anti` | c labels, only equal ones comparable; `anti 1` is the singleton of Definition 1.4, so `Kfin e three 1` is KT(3) |
| `three` | 1 + 1 + 1 |
| `kt_of_ktl` | right; for all numbers P, Q of the model and both embeddings |
| `one_of_kt` | right; one label only. The note claims nothing for more labels |
| `wo_of_ktl` | right; the hypothesis for one e is enough |
| `ktl_nat` | right; a proof about ℕ with all sets, as its text says |

## A remark on point 5 of `kruskal-link/NOTE.md`

"The principle for the remark's embedding implies the one for the printed one" is easy [hand]: replace each label q by (q, 0) at nodes without subtrees and by (q, 1) at the others, and let (p, i) ≤ (q, j) iff p ≤ q and i = j. This order is wqo in RCA₀ if Q is (in a sequence one of the two marks occurs infinitely often, and its places form a set of the model). For the marked trees the two embeddings agree. So `KTl 𝔐 e n` and `KTl 𝔐 0 n` are equivalent. Not needed for the link.

## Suggested text

In ROADMAP.md, ROADMAP-DETAILS.md: where `kruskal-link` is quoted with "[Lean, not audited, …]", write "[Lean, second reader N:audit-kruskal, …]". The definitions agree with the paper: "`KTl 𝔐 0 n` iff the statement written out from Definitions 1.1 to 1.6 (`again_iff`)".
