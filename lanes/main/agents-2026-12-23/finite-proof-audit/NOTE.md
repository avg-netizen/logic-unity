# finite-proof-audit: the finite proof, arrow by arrow

23 December 2026 · Claude (Opus 5.6), subagent · Read: `CLOSE.md`, `UPPER.md`, `NOTE.md` in `agents-2026-12-22/finite-proof-comparator/`, the note `agents-2026-12-23/finite-proof-wired/`,
the committed modules. Grades: [Lean], [hand], [computation]. **[mine]** marks what was filled here; another reader has to audit it.
No derivation in RCA₀ exists, and nothing here is about independence or exact strength.

## 1. What was wrong or missing, first

1. **The words of `GeminiFiniteProofWired` are wrong in one point.** Its header and its note say that the proofs do not use `HasRankRaw` and the ranks of tapes. They do, through one lemma,
   `Normal.digit_scope` (used in (8b)): it takes the letters of a printed word from `powerWord_val`, a theorem on ranks, and with it the well-founded call order of raw tapes. No other entry exists
   [computation, `scratch/Walk2.lean`: without `digit_scope` no such constant is reached].
2. **"Well-order" had a gap on paper.** The chain gives "no descending sequence". For a well-order the order must also be linear, that is, two canonical codes that the comparison does not
   separate must be equal. The paper has only a test (219 codes), the library a proof through ranks. Filled: `before_tri` [Lean, mine].
3. **(C3) has no proof on paper**, only a test, and (b\*) and (6) use it for the exponents. Lean goes another way (`ordFour_mono`, `PureBound`), so (C3) is not needed.
4. **The notation identities** were proved only through ordinals. Filled by induction on notations: `RoadFiniteProofAudNota` [Lean, mine].
5. **The formula of (b\*) in Lean is not Π⁰₁ as written**: `ShapeSubterm.mul` has a premise "for every stage n", and the predicate is a hypothesis of the induction. By `valN_nil` [Lean, mine] the
   premise does not depend on n; with n = 0 the formula is Π⁰₁. The formula on paper is right.
6. **The totality of `canonical` (`tidy`, `realize`, `powerWord`) is not treated on paper**, only that of the parser and of `shape`. Filled in section 4 [hand, mine].

## 2. The Lean chain

`wo_of_tree_wqo_uncond (S) (H) (closed) (w)`: S is any set of sequences of tapes, H any set of sequences of trees that contains the trees of each sequence in S. If every sequence in H has a good pair,
then no sequence of canonical codes whose tapes form a member of S descends. The docstring ("WQO of closed terms ⇒ …") is the case where S and H are all sequences; in general both sides are relative to S
and H, and `closed` stands for Δ⁰₁-comprehension. Two warnings. (a) As a statement of Lean it has no content of its own: its conclusion is already a theorem (`qiWellOrder`), so only the
proof matters, and `wo_of_tree_wqo`, proved through ranks, is the same statement. (b) ℕ is the standard one, so it speaks at most about ω-models.

`break_of_tree_pair` [Lean, mine] is the finite content for one sequence: if the trees of a_i and a_j, i < j, embed, then the sequence fails to descend at some n in [i, j). No sets S, H occur.

**Ordinals and well-foundedness under the proof** (walk over all constants, proofs included):

| | project constants | that name Ordinal, Cardinal or `repr` | that name WellFounded or Acc |
|---|---|---|---|
| `wo_of_tree_wqo_uncond` | 2529 | 123 | 11 |
| `wo_of_tree_wqo_free` [mine] | 1137 | 42 | 0 |

- `digit_scope` can be proved without ranks, in one line: `term_scope h (allowed_powerWord f)`; both lemmas existed. The new chain is `RoadFiniteProofAudScope`.
- The 42 that stay are the laws of notations below ε₀ in `GeminiFiniteProof{L1,L2,S2}` and `pow` with its lemma. They cannot vanish while the statement uses mathlib's `NONote`: its normal forms and its order are *defined* through
  ordinals. `nf_iff`, `lt_iff`, `le_iff` identify them with the recursive normal forms and the comparison of notations, and `laws_add`, `laws_pow` give the laws from the syntactic ones.
- WellFounded remains inside the library: strong induction on ℕ, and the compiled definition of functions on ℕ. No induction on the order of the codes or of ε₀.
- Legality of the parse went through `decode_spec`, so through completeness of the parser. `source_legal_free` needs only soundness.

## 3. Verdicts

How "right" was reached: (A), (T), (M), (B1), (B2), the proof of (S2) from its lemmas, U1, U2 and the padding reduction were reconstructed by hand, case by case. For (5), (C0), (7), (8a), (S3), (S4), (BL), (REN) the paper
gives a sketch or only names the induction; there the verdict rests on the Lean proof of the same statement, not on a second paper proof. "Lean" = proved now without ranks of tapes. All inductions are over all codes, so they hold for nonstandard codes in each model of Σ⁰₁-induction, provided that the functions are total there (section 4).

| Step | Paper | Induction needed | Lean |
|---|---|---|---|
| U1, `shape` | right | none; one Δ⁰₁-comprehension | `source_wqo_of_tree_wqo` |
| U2, `covers` is the pullback along the parse | right | none; one Δ⁰₁-comprehension | `covers_iff_emb` |
| `Emb` is decided by `check` | right | Π⁰₁, on the tree | `Four.check_iff` |
| Legality of the parse | right; completeness is not needed | Π⁰₁, on the fuel; bases T_k with a number k | `source_legal_free` |
| (E0) recursion equations of the comparator | right | Π⁰₁, on the fuel | `cmpFuel_indep` |
| (E1), (E2) skew-symmetry, reflexivity | right | Π⁰₁, on the sum of weights | `cmpExpr_swap` |
| (A) scan lemma | right, steps 1 to 5 and every branch; no transitivity is used | Π⁰₁, on the sum of weights | `scan_aux` |
| (T), (M) transitivity | right; the strict forms from the others at the same weight | Π⁰₁, on the sum of three weights | `trans_aux` |
| **L1** | right | — | `before_trans_free` |
| (5) laws of `cnfAdd`, `cnfMulPow`, sorted sums | right as a claim; "list computations", not written out | Π⁰₁, on lists and scripts | `cnfAdd_mono`, `cnfMulPow_mono`, `scriptToCnf_sorted` |
| (6) | sketch, uses (C3); true by Lean | Π⁰₁, on the script | `exponent_below_rankfree` |
| (7) | sketch; true by Lean | Π⁰₁, on the source, all stages | `stage_step_rankfree` |
| (C0) value of a shape | right as a claim, tested | Π⁰₁, on source and script | `shape_correspondence` |
| (C3) | **gap**: test only | — | not proved; replaced by `ordFour_mono` |
| (b\*) | right, but uses (C3) | Π⁰₁, on the derivation of `Emb`, with `valN_nil` | `emb_valN_mono` |
| (8a) `tidy e ≡ e` | right | Π⁰₁, on the weight | `tidy_eq` |
| (8b): (R0), (S2) to (S4), (PW) | (S2) right from its lemmas; **small gap**: (BL), (REN) name only the induction, two facts under (S3) are only tested; closed by Lean | Π⁰₁, on word, script, notation, weight | `realize_toExpr_free`, `GeminiFiniteProofS2` |
| Identities of notations | **gap** on paper (through ordinals) | Π⁰₁, on the notation | `RoadFiniteProofAudNota` [mine] |
| **L2** | right with the two gaps closed | — | `covers_clash_free` |
| Reduction from L1, L2 to sequences | right | on j − i, a formula Δ⁰₁ in the sequence | `chain`, `break_of_good` |
| The order is linear | **gap**: test only | Π⁰₁, on the sum of weights | `before_linear` [mine] |
| Parser is total | right; the argument is incomplete, section 4 | — | no (Lean functions are total by definition) |
| Comparator is total | right, short | — | no |
| `canonical` is total | **gap**: not mentioned | section 4 | no |
| Size bounds of `CLOSE.md`, section 2 | (B1), (B2) and the arithmetic from them recomputed, right. The bound 3ℓ for the size of the parse and the running length of the parser were not rederived. None is needed for the chain | — | no |
| Padding reduction KT(Σ) ⇒ unlabelled trees | right | on the tree | no |
| Clauses of the cited theorem; dictionary for ϑ | not checked, source not read | | |

**The induction formulas, mechanically** (`scratch/Induct.lean`): the proofs of `wo_of_tree_wqo_free`, `before_linear` and three of the notation laws contain 108 inductions in theorems of the project. In 89 the formula is
"for all codes, a recursive predicate". 19 were flagged and read one by one: in 18 the inner quantifier runs over the letters, entries or places of a given finite object, so it is bounded; in `descend_sound` a variable for a
function T occurs, which only takes the values T_k. Limits: inductions inside lemmas of the library (lists, numbers) were not listed; the predicates `Emb`, `ShapeSubterm`, `ExpSubterm` were read by hand.

So for the steps with a Lean name what is left to argue is only: the functions are total, the predicates are decidable on codes, and Σ⁰₁-induction gives induction for Π⁰₁ formulas.

## 4. Totality on all codes [hand, mine]

A recursion on fuel that calls itself at other arguments is primitive recursive if all arguments that can occur lie in a finite set computed beforehand: one then computes, by recursion on the fuel, the whole table of
values on this set. No bound for the values is needed.
- *Comparator.* The arguments are pairs of parts of the two given expressions and of their sums. The fuel is the sum of the weights plus 1.
- *Parser.* The arguments are lists of at most |U| rows. They arise by `take`, `drop` and the maps `unjump`, `unshift`, which raise no entry (i ↦ i, 3 for i ≥ 3, or i − n) and keep the length of a row. So all entries are at most the largest entry of U; there are
  finitely many such lists. The bases are T_k, k at most the fuel. The reader that is passed as a function is the table for the smaller fuel. The continuation in `readStream` is unfolded by recursion on the number of rows.
- *`canonical`.* `tidy` is a recursion on the expression that calls the comparator; `realize` is a recursion on the expression that calls `powerWord`. The coefficients of a notation are written in binary, so the word can be
  exponentially long. If s is the number of terms of f, hereditarily, and c its largest coefficient, then |powerWord f| + 1 ≤ (c+1)^s, by induction on f: for ω^a·k + b the length plus 1 is at most
  k·(|pw a| + 1) + (|pw b| + 1), and x·k + y ≤ (k+1)·x·y for x, y ≥ 1.
- `standard`, `before`, `Recognized`, `covers` are then decidable, and QiCode is a set of numbers that exists by Δ⁰₁-comprehension.

## 5. The way to a proof in Lean about the weak base

Two ways. *A proof calculus for RCA₀*: syntax of second-order arithmetic, derivations, and a derivation for each of the 108 inductions and each primitive recursive function. The end is a finite object, but each step has to be
written inside the calculus. *Truth in all models of RCA₀*: a structure (M, 𝒮) with the axioms of an ordered semiring, Σ⁰₁-induction and Δ⁰₁-comprehension, M possibly nonstandard, and the theorem "if KT(Σ) holds in (M, 𝒮), then the
order of the codes has no descending sequence in 𝒮". By the completeness theorem this is the same as provability, and the proofs stay ordinary proofs of Lean with elements of M in place of numbers. The second way is the realistic
one. To be built: (1) formulas, the Σ⁰₁/Π⁰₁ classes and the models; (2) finite sequences and exponentiation in M, and definition by primitive recursion with a proof of totality, the largest piece; (3) terms, scripts, sources and
notations as elements of M, with an induction principle for Π⁰₁ properties, so that the present proofs can be repeated almost line by line; (4) the functions of section 4 in M. The present proofs cannot be used directly,
because they speak about inductive types of Lean, whose elements are all standard. Whether an existing library already has (1) and (2) was not looked up. Not started.

## 6. New modules

- `RoadFiniteProofAudScope`: `digit_scope_free`, `realize_toExpr_free`, `source_legal_free`, `covers_clash_free`, `wo_of_tree_wqo_free`, `break_of_tree_pair`. Four lemmas are copies from `GeminiFiniteProofS2` with the scope lemma exchanged.
- `RoadFiniteProofAudOrder`: `Red`, `red_unique` (equivalent reduced expressions are equal), `canonical_unique`, `before_linear`, `valN_nil`.
- `RoadFiniteProofAudNota`: order, addition, normal forms, powers of ω for `ONote`; 89 constants, none reaches an ordinal (`scratch/WalkNota.lean`); Parts 6 and 7 compare with mathlib.

Not done: no independent audit of the parts marked [mine]; the bounds named in section 3; no enumeration of the earlier rounds was run again; `GeminiFiniteProofL1` to `S2` were read in their statements and definitions and in the parts named here, not line by line.

## Proposed text for ROADMAP.md

> Audit of 23 December (`agents-2026-12-23/finite-proof-audit/NOTE.md`): no step of the paper proof is wrong; gaps were found: (C3), small lemmas of (8b), the notation identities, linearity of the order, totality of `canonical`. The Lean chain avoids (C3) and proves the next three; the last is closed by hand.
> The chain is in Lean without ranks of tapes (`RoadFiniteProofAudScope.wo_of_tree_wqo_free`), and the order is linear (`before_linear`). All 108 inductions of these proofs are for Π⁰₁ formulas [computation and hand]. Before the paper
> proof counts as complete, a second reader has to audit the parts filled by the auditor. A formal proof about RCA₀ stays open.
