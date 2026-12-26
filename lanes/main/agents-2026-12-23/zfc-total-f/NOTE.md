# zfc-total-f: Z₂ does not prove that Qi's f is total; statement (d) of zfc-one-tape is false

25 December 2026 · Claude (Opus 5.6), lane D.

**Result.**
1. **Theorem 2 of `zfc-lower` is now proved in Lean from end to end.** Z₂ with all true Π⁰₁ sentences (in the form `∀ z p(z)`, `p` bounded) does not prove that Qi's f is total, that is, no sentence ∀e ∀m ∃w Q(e,m,w) with a bounded Q that gives a value of f (`total_not_provable`; exact form in section 1). No lemma on f, on tapes or on matrices is taken from outside any more. Two theorems on formal proofs
   are, and we have now built them (section 2). The final theorem needs that outside code, so it is not part of our library; it is checked in the sandbox on the T14.
2. **Statement (d) of `zfc-one-tape` is false** (section 4). A weaker one, which would do the same work, is open. No lower bound for the rank of F was found.

*Added later on 25 December.* Credit that was missing here: Qi, arXiv 2501.06733v5, Theorem 3.23, shows in substance that Peano arithmetic does not prove that f is total (an explicit sequence of tapes; found by `total-f-text`). The step here is from there to Z₂. Point 1 of section 6 is done, with Kreisel's step: `zfc-theorem-one/NOTE.md`, which also has one table for both theorems.

## 1. The theorems

In the library (`lean/LogicUnity/CrossRepo/`, built, axioms propext, Classical.choice, Quot.sound, no hypotheses):

| Module | Main statements |
|---|---|
| `MatrixValue` | `callsEnd`: no good matrix has an infinite path of calls. `Value.total`: f has a value on every good matrix for every m > 0. `Value.le_prefix`, `Value.le_cover`: f is monotone in m, under prefixes and under covers |
| `QiControl` | `enc_lt`: one expansion of s with index i lowers f(enc s, k) to f(enc s′, k′), if i + k′ ≤ 2^k. `walk_le`: a path of L blocks of expansions from (s, n) has L ≤ f(enc s, n) |
| `QiUnprovable` | `no_certificate`: the search for bounds of f has no certificate by a matrix. `test_total_iff`: a computable test C with (∀a∃b C(a,b)) ⇔ f total |
| `BoundedForm` | `sg_of_partrec`: the graph of every partial recursive function is `∃ w, Q` with Q bounded (known; needed to name the sentence) |
| `QiForm` | `run_iff`: a machine with a stack computes f. `exists_form`: "f is total" as `∀e ∀m ∃w Q(e,m,w)`, Q bounded. `no_certificate_pair`: the search for w has no certificate, for any coding of the tapes |

Here enc(s) = σ(s ∅) ∅, and "good" is the condition of `ParentMatrix`; all standard matrices are good.

In `outside/` (checked in the sandbox, the same three axioms, no hypotheses):
- `QiTotal.lean`, **`total_not_provable`**: let Q be any bounded formula for which Q(e,m,w) implies, for the numbers, that f(T,m) has a value ≤ w whenever e is the code of the tape T and m > 0. Then the sentence ∀e ∀m ∃w Q(e,m,w) is not provable from Z₂ and all true sentences ∀z p(z), p bounded.
  This is the main statement: it holds for every coding of the tapes and every such Q.
- **`main`**, a corollary: there is such a Q whose sentence is true in ℕ if and only if f is total on the valid tapes. The sentence meant is the one of `QiForm.exists_form`: some number ≤ w is a value, and some number ≤ w a witness for a finished computation of f(T,m) with this value. The bare statement "there is an underivable sentence that is true if and only if f is total" says little, since some such sentence exists for trivial reasons.
- `OutsideBridge.lean`: the expansion of matrices as defined there is ours (`Same.expand`). `QiEnd.lean`: the certificate, and the step to true Π⁰₁ sentences.

The theorem does not say that f is total. That is known here only under stronger hypotheses. If f were not total, the sentence would be false and unprovable for that reason.

## 2. Every step and its state

| Step | State |
|---|---|
| f on tapes = f on matrices | our Lean, from before (`MatrixTapeValue.value_matrix`) |
| Control of paths of blocks (`zfc-lower` §4, point 1; there an outside lemma, not built) | **our Lean, new proof** (`walk_le`). f itself counts the steps, so the triples and the count D(H) of the old proof are not needed |
| Diagonal argument (§4, point 3; by hand before) | **our Lean** |
| "f is total" as a sentence of arithmetic (by hand before) | **our Lean** (`exists_form`), then rewritten in the outside syntax (`pred_of_bdd`) |
| True Π⁰₁ sentences (§4, point 4; by hand before) | **our Lean**, in the outside calculus (`finite_axioms`, `total_not_provable`) |
| Outside matrices = our matrices | **our Lean** (`OutsideBridge`) |
| From a proof in Z₂ of ∀a∃b C(a,b) to a proof of the minimum principle for the search, and from that to the certificate | outside Lean: hzyhhzy, `FiniteSearch.minimumProof` and `Z2Controlled.certificate_of_proof`. **Now built by us**; proofs not read |
| The calculus, Z₂, soundness, completeness, termination of BM4 | outside Lean: Goucher, z2_eq_bm4. **Built by us** |
| That these definitions are the usual Z₂ | read, `outside-z2/NOTE.md` section 3 |
| Every Π⁰₁ sentence has the form ∀z p(z), p bounded, up to equivalence in Z₂ | standard, by hand |

So nothing is left as a quotation only. What has to be read and believed are the definitions: `Z2`, `HilbertDerivation`, `total`, `TrueZ2`, `Computes`, `Valid`.

## 3. How the outside part was built

Sources: hzyhhzy, laver-table-results, `e293216d0d51591e1c216c9f0b91136f2c52d212`, folder `first-row-unprovability`; Goucher, z2_eq_bm4, `fd800eccc0d345f9d23dddbe86781d92c0de86b0`, with the changes that the first project makes to five of its files (`controlled_sources.py`). Cited, not copied. T14, `~/outside/work/P` and `work/R`, sandbox without network. Our scripts are in `outside/`.

- **Unchanged sources, Lean 4.33.0-rc1** (the project names 4.33.1): the 162 modules that the two theorems need compile, no failures.
- **Lean 4.32.0-rc1, the version of our library**, so that both can be used in one file: 173 modules (with the termination of BM4). Three files of Goucher's needed small changes in **proofs**; statements and definitions are unchanged: `FreshVariable` and `Completeness/Henkin` (`try rfl` after a `rw`), `HenkinWitnessSupport` (a `simp` finished by hand, a `simpa` replaced by `exact`). The kernel checks the changed proofs like all others.
- Their own target, the theorem on Laver tables, and their `check.py` were not run.
- Text search in the 173 files: no `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque` as code.
- Kernel replay from nothing, with everything imported, Mathlib and our library included (`leanchecker --fresh QiTotal`, Lean 4.32.0-rc1): exit 0, 25 min 43 s.

To repeat: `prepQ.py` writes the sources, `direct4.py` compiles them, `box32.sh` is the sandbox with our compiled library, `portions32.sh` runs a command in it.

## 4. Statement (d) is false [computation, two programs]

(d) said: for a fixed starting tape, long rows (2l+1 entries) that are longer than all its rows and have the same V₀ have the same last point of U ("top").

A counterexample with 7 rows, all indices 1: (0,1,2)(0,1,2,3)(1,3,4)(0,1,2,4,5)/2(0,1,2,3,5,6)/2(5,6,7)(4,7,8), other steps 1. After 45 calls (241 rows) the rows with V₀ = 203 have two tops: row 212 = (135,163,188,203,211,212,213)/3 has 188, rows 217 and 221 = (94,130,163,203,…)/3 have 163.
Found with `scratch/d.cpp` (30 cases in 3.1 million random starts with 4 to 10 rows) and confirmed with the project's `blp.py`.

*How it arises* [hand]: a copied row whose bottom is a point of U moves its bottom to the corresponding point of V. There may already be another family of rows, with another top.

**Smallest missing statement:** for a fixed starting tape, the number of different tops at one bottom is bounded over all reached tapes. This would still exclude the method of `zfc-one-tape`: the ports of one matrix column have different tops at one bottom, so a bound for the tops bounds the height of the columns that can be carried by long rows.
Evidence, weak: a hill climb for many tops (`climb.py`, six runs of 240 s and four of 2400 s; starts with up to 14 rows, runs cut off at 700 rows) never got above 3.

**Added 25 December, evening (N:integrate-dot-longport):** for right-clean starting tapes there is only one top at each bottom among the rows longer than the start [Lean, by Dot: `DotLongPortPayoff.grown_ports_unique`]. The starting tape above is not right-clean: its row 5 has 2 < 3, and Pa(3) = 1. For such tapes the bound stays open.

## 5. Weak points

- The proofs of the outside theorems were not read. We rely on the kernel, and on the reading of the definitions.
- `main` gives Q by an existence proof, from the computability of a machine. `total_not_provable` does not depend on that choice.
- The counterexample to (d) is a computation, not in Lean. It gives no information on ranks.

## 6. Where to go on

1. In the sandbox our library and the outside theorems are now in one environment. So Theorem 1 of `zfc-lower` (the ranks of the tapes R_K have the ordinal of Z₂ as supremum) could be stated there as one theorem: `rankWitness_type`, `OutsideBridge` and `z2_eq_bm4`. Only Kreisel's step to the usual ordinal would stay outside.
2. The bound for the number of tops (section 4). If it fails, the starting tape found is the next candidate for a single tape.
