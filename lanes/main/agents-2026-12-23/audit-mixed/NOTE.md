# audit-mixed: second reading of the daggered statements of the page on Mixed

24 December 2026 · Claude (Opus 5.6), subagent. I wrote the page `lanes/main/mixed/EXPOSITION.md`; I wrote none of the modules read here (git log checked), except the parts of `RoadMixedPage` named below. All sessions are of one model.

## 1. Errors

**In the Lean definitions and theorems: none found.** In particular none in the rank-free chain.

**On the page (my own text), corrected:**

1. *Names.* "c for a tape that the rules reach from it" was wrong. By `Successor.Names`, c is a path to a tape whose rank is a successor x + 1, and the pair denotes x.
2. *Order of names.* `chain_name_order` and `chain_name_cofinal` are about the **first** name of a rank (`canonicalName`: least n, then least c), not about the name of `chain_name_domain/_exact/_equal` (`mixedName`). The page did not say so. That the pairs denote exactly the ordinals below H had no theorem named; it is `spectrum`.
3. *"For two different functions F and G the ranks are different ordinals"* is not a theorem and false as a general statement (the seed has rank C over every base). Now "can be different". `mixed_agree` also needs legal terms.
4. *`mixed_compare`* decides "rank U ≤ rank V" for two Mixed tapes. It gives no third answer and says nothing about other tables.
5. *F⁺* was explained for F = ε only, although H uses it for every base. The general statement is `large_mem`. "The large Veblen ordinal" is the library's definition `LV := sInf LVset`; `large_zero` does not compare it with another definition.
6. *`move_eq`*: values are counted from 0; places are counted without the argument.
7. *`sound`* is only one direction of "one can test whether". The page now cites `named`, an equivalence, for every embedding algebra and every j in it.
8. *KT(Σ)*: "embeds as a tree" did not say that the order of the arguments is kept. The definition is now written out.
9. *`break_of_tree_pair`* was called "a form for finite sequences". It is about two members i < j of an infinite sequence, and finds the break between them.

## 2. The rank-free chain (a)

- **What the proofs use** (`scratch/Walk.lean`, a new walk through all constants, proofs included). `covers_clash_free`, `before_trans_free`, `before_linear`, `wo_of_tree_wqo_free`, `break_of_tree_pair` do not reach `HasRankRaw`, `Jumps`, `Block`, `Mixed.rank`, `Four.val`, `Expr.val`, `coreBound`, `decode_spec`, `cmp_spec`; no constant of the project in them names `WellFounded` or `Acc`. Control: the older `wo_of_tree_wqo_uncond` does reach `HasRankRaw`, through `digit_scope`.
- **What is left of ordinals:** at most 42 project constants per theorem, all for notations below ε₀ (listed in `Walk.log`; two of them, `cmpCnfExpr_eq_cmpCnf` and `pureBound_cnfAdd`, are lemmas on the comparator that use only 0 ≤ e and 0 + e for a notation e). So "without ranks of tapes" is right, "without ordinals" would be wrong. The modules *import* rank theory; the proofs do not use it.
- **`Four.wqo`** uses 161 constants of the project in two modules, no ordinals. It is `gTree_wqo` with trivial gap condition; its statement is KT(Σ) of the paper.
- **Definitions against PROOF.md, section 2.** (i) I read the clauses and the restatement of `finite-proof-third` (`Third.lean`: each clause proved equal to the library), and it still compiles (`ThirdAgain.lean`). (ii) `sec2.py` is section 2 programmed in Python from the text (scripts, sums, comparator, trees, embedding, tidy, words, realization, tapes). On 130 legal sources it agrees with the library in all 16 900 comparisons, all 16 900 embeddings, and all 130 tapes and 130 canonical tapes (tapes by length and a checksum) [computation]. No covered source was larger than the covering one. The parser was run on 40 canonical tapes: all recognized, all canonical codes; it was not programmed again.
- `wo_of_tree_wqo_free` has two classes S, H of sequences as parameters; with S and H all sequences it is the plain statement.

## 3. The rest

| Statements | Result |
|---|---|
| (b) `mixed_compare`, `mixed_agree` | right; page changed (3, 4) |
| (c) `rank_raise`, `move_eq`, `large_range`, `large_zero` | right; page changed (5, 6). `move_eq` has `Exact` for q and the kᵢ as hypothesis, which holds for legal terms (`Mixed.exact`) |
| (d) `chain_name_domain`, `_exact`, `_equal`, `_order`, `_cofinal` | right; page changed (1, 2) |
| also: `core_is_segment`, `core_countable`, `hasRankRaw_unique`, `counter_not_mixed` | right as on the page |
| newly cited: `large_mem`, `spectrum`, `named` | read here |

**Module.** `lean/LogicUnity/CrossRepo/RoadMixedPage.lean`: official build, kernel replay with `leanchecker` exit 0, axioms at most propext, Classical.choice, Quot.sound. Six theorems and `counter_not_mixed` are copied from Astra's `R-roadmap-2/{Boundary,Exchange}.lean`, as its header says.

**Page.** Stars gone, two daggers left: `mixed_named`, `mixed_ranked` (I put them together, so I cannot be their second reader). `scratch/Names.lean` prints type and axioms of all 74 names, exit 0.

## 4. Not checked

- The proofs of (b), (c), (d), beyond the kernel and the axioms: statements and the definitions directly behind them only.
- For `core_is_segment`: that the recursive definition of the two relations R1, R2 is Carlson's ≤₁, ≤₂. I read the shape of the definition and did not compare it with the paper.
- `cmpName` and `ltName` were read, not run.
- PROOF.md, sections 5 on (the induction over RCA₀). Section 2 only was compared.
- Whether `large_zero`'s ordinal is the large Veblen ordinal of the literature.

## 5. Suggested texts

`scratch/corr.py`: two replacements in ROADMAP-DETAILS; each old text occurs once. No safeguard stop.
