# reader-1: second readings of `RoadWeakBaseGtzAri`, `gentzen-coded` and `kruskal-case`

24 December 2026, Claude (Opus 5.6), subagent. One note for the whole round; it grows with the next modules. Sections 1 to 6: first part; section 7: `kruskal-case`. Marks: [Lean], [hand], [computed], [recalled].

## 1. Errors, weak points, missing things, first

**No error found** in `RoadWeakBaseGtzAri` (9a594b6) and in the five modules `RoadWeakBaseGtzHil*` (a3ea168). No error found in the plans of `finite-form` (d2b3ce2) and `kruskal-case` (bec39cd).

Weak or missing:

1. **RCA₀ page, section 2, "Which induction RCA₀ needs"** says "Only induction over numbers, for statements "for all m and X, …"". This was right for the reduction. Since `gentzen-coded` the same section also claims `Hil.eps_pa_prv`, and that proof uses the other form, "there is e with …", together with Σ⁰₁ collection (`Hil.ex_ind`). RCA₀ has both, so nothing is wrong with the theorem. Text in section 5.
2. **For A and C: "recognized" needs the word "list".** `Rcg U` says only `prs U ≠ 0`. The theorems that lead back from a recognized U to its source, `rcg_rows` (U is Stem ++ R₀ of its source) and `ts_srcT`, also assume `Ls U` (U is a proper list). Without `Ls` neither the count "finitely many recognized tapes with a given number of rows" (`finite-form`) nor the step from N to the principle by way of `ts` (`kruskal-case`) follows from what is in the library. Put `Ls U` into the statement, as `tcov_good` does, or prove `Rcg U → Ls U` first. I did not decide whether that implication holds. *Later:* for `kruskal-case` this is settled without `Ls` (section 7); for `finite-form` it stays a point to look at.
3. The list of axioms of the usual system is still from memory. It agrees with what I remember of Kleene's postulates [recalled]; the book was not opened.
4. `pa_iff` is for ℕ only, and the converses are not proved. B's note says so.

## 2. `RoadWeakBaseGtzAri` [Lean, `scratch/AudAri.lean`]

* **`Ar` is the right test.** `Fml` has seven constructors; `Ar` is false at `mem` and at `allS`, and goes through the others. `ar_iff`: `Ar φ = true` if and only if φ comes from a formula of a type `Num` of my own that has no clause for sets. `Num` is stricter than the library's `Arith`, which allows t ∈ X. Terms contain no set variables.
* **`tru_patArSent` says what `tru_patSent` says**: the right side is literally the same, ¬∃ d, `Der d` ∧ `need d = 0`.
* **`pat_ar_prv` has no hypothesis**: unfolded, it is a derivation of `patSent ⟺ patArSent` from finitely many axioms of RCA₀. So it holds in the models of every universe.
* Extra: the truth of `patArSent` in a structure does not change if the sets of the structure are replaced by others (`pat_sets`).

## 3. `gentzen-coded`

**The rules** [Lean, `scratch/AudHil.lean`]. I wrote the thirteen axioms again from `UsualPa.PA`, as formulas on codes. `th_iff`, in every model of RCA₀: X has a coded derivation if and only if

* X is one of these axioms, or
* some A and A → X have one, or
* X is C → ∀xA(x), C and A(x) are formulas, a is not free in C and not in A(x), and C → A(a) has one.

These are the rules of `UsualPa.PA`, with the same two conditions on a as in `k9`. Unused data at an axiom node change nothing in what is derived. `pa_iff` was read: injectivity and surjectivity of the codes are proved, and each rule is matched with the rule of the same number.

**The induction** [read].

* `ex_ind`: the induction is on n, for "there is B such that for all x < n and all k ≤ C there is e < B with …". The part after "there is B" is bounded, so this is Σ⁰₁. Σ⁰₁ collection is used once, in the step from n to n + 1, to get one bound for all k ≤ C.
* Collection is not an axiom of the class `RCA0`. It is the theorem `bounding`, proved from the field `induction`, which is for Σ⁰₁ formulas with parameters. So RCA₀ as defined here has what is needed.
* `idn_fm`: the statement for a subformula x and a number q is bounded apart from "there is e". The new variable q + 1 is not in `opn q 1 F`, because the code of F is at most q (`oc_opn`). The bound C = A + A is kept, because q grows by one where the code falls by at least one. A may be nonstandard.
* `hder_dv`: the same induction without a parameter. The condition on a passes to the translation by `oc_tr`.

**The sentences** [Lean]. `tru_paSent`: no d with `HDer d` and `fml d` = ⊥. `pat_pa_prv`, `eps_pa_prv`, `nd_pa_prv` are derivations from finitely many axioms of RCA₀, without hypothesis. On ℕ, "⊥ has a coded derivation" is `UsualPa.PA ⊥`. `k18_prv` uses the same formula `dHDer` as `paSent`, so it does show that this formula is not empty.

**The texts entered** (ROADMAP, ROADMAP-DETAILS, RCA₀ page, 836e1c8): correct, apart from point 1 above.

## 4. The two plans [hand, unless marked]

**`finite-form`.** Checked against `ch`, `chL`, `chn`, `step_empty`:

* The leaves of each premise carry subderivations of the old leaves, so D stays. New numbers are values of terms, the numbers below them in an induction, or 0 and 1.
* The table of sizes is right. Only `sR T` with a cut as last rule of T doubles, and `sR T` is then a repetition, so no second doubling follows. K = 2D + 4 is enough for both recursions.
* The finiteness needed on ℕ is true for proper lists: P, Q, the kids that are used and the word all cost rows, and k raises cost at least 6k + 21 rows (`RR_long`, `tbl`).
* Not checked: that the word of `epsS a` has only one letter that copies the kid. The count c + ℓ(a) depends on it; if it fails, only the constant factor changes and the base k must be larger.

**`kruskal-case`.** Both claims on the maps γ and δ hold by a case distinction on the root. The argument that k with a free second place cannot be coded is right; it assumes that the smaller class has good pairs, as the plan says. [computed, `scratch/maps.py`, written from the Lean definitions without the author's functions] the formulas for the trees of γ hold for all 2,748 terms tried, which the author's test did not cover; 400,000 random pairs for each map, 3,733 and 6,190 of them embedded, none falsely. With c sent to the seed, f(c,c,c) is embedded in h(c,c), as the plan says.

## 5. Suggested texts (all entered in 8fac54f)

Each old text occurs exactly once in the committed file (`scratch/quotes.py`).

**ROADMAP.md.** Old:

> (`nd_pa_prv` [Lean, no second reader], N:gentzen-coded)

New:

> (`nd_pa_prv` [Lean], N:gentzen-coded, second reader N:reader-1)

**ROADMAP-DETAILS.md.** Old:

> `pat_ar_prv`, `ar_pat`, no second reader)

New:

> `pat_ar_prv`, `ar_pat`, second reader N:reader-1)

Old:

> `tru_paSent`; no second reader: `lanes/main/agents-2026-12-23/gentzen-coded/NOTE.md`)

New:

> `tru_paSent`; `lanes/main/agents-2026-12-23/gentzen-coded/NOTE.md`, second reader N:reader-1)

**lanes/main/weak-base/EXPOSITION.md.** Old:

> [`pat_ar_prv`, `ar_pat`; no second reader]

New:

> [`pat_ar_prv`, `ar_pat`]

Old:

> | The same for coded derivations, in every model of RCA₀ | `Hil.hder_der` | no | none |

New:

> | The same for coded derivations, in every model of RCA₀ | `Hil.hder_der` | no | `reader-1` |

Old:

> the usual system does not derive ⊥ | | yes, `Hil.eps_pa_prv` | none |

New:

> the usual system does not derive ⊥ | | yes, `Hil.eps_pa_prv` | `reader-1` |

Old:

> **Which induction RCA₀ needs.** Only induction over numbers,

New:

> **Which induction RCA₀ needs.** For the reduction only induction over numbers,

Old:

> that they do not descend is the hypothesis, and it is used once, at the end.

New:

> that they do not descend is the hypothesis, and it is used once, at the end. The translation of the usual system into PAT (next paragraph) uses the other form, for "there is a derivation e with …", and with it that finitely many such e have a common bound; RCA₀ proves this from the same induction [`Hil.ex_ind`, `bounding`].

## 6. Not checked

The authors' builds and kernel replays were not repeated; their logs were read (exit 0). The proofs that PAT derives the single axioms (`dv_1a` to `dv_17`) were read quickly; Lean checks them. `Der`, `need`, `epsSent` and `ndSent` were read in earlier rounds by others and are taken as they are. Nothing of `RoadWeakBaseFnf*` or `RoadWeakBaseKtc*` was committed when sections 1 to 6 were written.

Checks: `AudAri.lean`, `AudHil.lean`: no error, no warning, only `propext`, `Classical.choice`, `Quot.sound`.

## 7. `kruskal-case` (`RoadWeakBaseKtc{Tree,Up,Word,Low,Sen}`, c47dd62, bb64087)

**No error found.** Weak or missing, all in texts:

1. `ROADMAP.md`, "Free targets", still has target (7) under "Next"; it is done.
2. `lanes/main/mixed/EXPOSITION.md` says "No implication is reversed", and the RCA₀ page has a paragraph "No reverse direction". Both stay true for the well-order of the canonical tapes and for KT(Σ). But neither page says that for the covering of all recognized tapes an exact case is now known. Texts below.
3. C's note says that sources of terms are not canonical in general and that the canonical source has another tree. I did not check this with an example. No theorem uses it.

**The class** [Lean, `scratch/AudKtc.lean`]. `Cx A P` is defined by recursion for decidable A and P. For other A and P the definition says "true"; this case never occurs, because `Lab`, `Nt`, `Fu`, `Cf`, `Fou` are used only with the proofs `sig_…`. `nt_iff`, `lab_iff`, `fu_iff` are the clauses that the note states. All terms are trees of Σ (`fu_tr`), and the embedding is `Emb`, the one in `ktSent`. In ℕ I described the class in another way (`ok_iff`):

> **a term is in N if and only if neither k(c, g(c)) nor k(c, f(c,c,c)) is embedded in it.**

So N is given by two forbidden terms, and it is closed under embedded terms. This also shows why k(c, g(c)) is the right element for `no_map`.

**The principle.** `covSent` speaks about every sequence of U with `prs U ≠ 0`; covering is `Emb` of the trees of the two sources (unfolded in Lean). It is the `Cov` of `kt_cov_prv` and of `cov_good`, from which the well-order of the canonical codes was derived.

**From N to tapes** (`good_cov`) [read]. The map is `D` after `sh` after `srcT`. `srcT U` is legal for every U, so `Ls U` is not needed. `D_refl` goes through all six forms of a tree on each side. Three places need an argument: an exponent label contains no tree (`D_lab`); a living exponent contains a₁, so k(c,c) in a label makes no false embedding (`live_a1`); the first part of a move contains the seed, so f(c,c,c) makes none (`Emb (atom 2)` in `M`).

**From tapes to N** (`cov_good_nt`) [read; the maps also computed in section 4]. c goes to move 0 0 [0] [0] (`G_cc`), not to the seed. The tapes are Stem ++ R₀(G t), which are recognized and proper lists. `cov_rows` turns covering into the embedding of the trees `ts`, and `Y_refl` leads back to the terms. `rd_Bw` computes the tree of the word of a label for every label, also of nonstandard size.

**The sentences** [Lean]. `cov_nt_prv`, `fu_cov_prv`, `cov_cf_prv`, `nomap_prv` are derivations from finitely many axioms of RCA₀, without hypothesis. `nt_std` says the same in ordinary terms: `KTm` has the five symbols, `Le` has one clause for each symbol and one for each place, `Ok` is the condition on k.

**What `no_map` excludes.** It excludes one function of the model that sends each term (each tree of Σ in `no_map_tr`) to one term of N, such that an embedding of the values gives an embedding of the arguments, and only if the principle holds in the model. In ℕ the principle holds, so there no function at all does it. It does not exclude other proofs of `covSent ⟹ fuSent`, for example with several terms or a sequence for one term. The note, ROADMAP-DETAILS and LOG say "Open" for this implication, which is right.

**Canonical codes.** That only one direction is known is said in the note (point 2), in ROADMAP (row FINITE PROOF), in ROADMAP-DETAILS and in LOG. The heading of `KtcSen` names the one direction and does not say that the other is unknown; it claims nothing false.

Not checked: C's build and kernel replay were not repeated (note and log: exit 0). The long case distinctions in `Tu_refl`, `Y_refl` and `rd_Bw` were read in their statements only; Lean checks them.

Axioms of `ok_iff`, `cov_iff_nt`, `no_map`, `cov_nt_prv`, `fu_cov_prv`, `cov_cf_prv`, `nt_std`, `no_map_tr`, `nomap_prv`: only `propext`, `Classical.choice`, `Quot.sound`. `AudKtc.lean`: no error, no warning.

## 8. Suggested texts for `kruskal-case`

**ROADMAP.md.** Old:

> `cov_nt_prv` [Lean, no second reader yet; N:kruskal-case])

New:

> `cov_nt_prv` [Lean; N:kruskal-case, second reader N:reader-1])

Old:

> (7) the case of Kruskal's theorem that is equivalent to the covering principle over RCA₀ (requirement 4).

New:

> (7) done: the case of Kruskal's theorem that is equivalent to the covering principle for recognized tapes over RCA₀ (requirement 4; `cov_nt_prv`, N:kruskal-case, second reader N:reader-1); for the canonical codes alone nothing is known in the direction from tapes to terms.

**ROADMAP-DETAILS.md.** Old:

> and whether any case is needed for the canonical codes alone [Lean, no second reader yet; N:kruskal-case].

New:

> and whether any case is needed for the canonical codes alone. In ℕ the smaller class is given by two forbidden terms: neither k(c, g(c)) nor k(c, f(c,c,c)) is embedded [Lean; N:kruskal-case, second reader N:reader-1].

**lanes/main/mixed/EXPOSITION.md.** Old:

> No implication is reversed, and its strength is not known here.

New:

> For the well-order of the canonical tapes no implication is reversed, and the strength of KT(Σ) is not known here. For another statement, that in every sequence of recognized tapes an earlier one is covered by a later one, the exact case of Kruskal's theorem is known; it is one for a smaller class of terms [`cov_nt_prv` in `RoadWeakBaseKtcSen.lean`].

**lanes/main/weak-base/EXPOSITION.md.** Old:

> nor that KT(Σ) implies KT_ℓ(3).

New:

> nor that KT(Σ) implies KT_ℓ(3). For the covering of all recognized tapes, canonical or not, both directions are known: RCA₀ derives that it is equivalent to Kruskal's theorem for the terms over a constant c and symbols g, h, k, f with 1, 2, 2, 3 places in which the second place of k contains neither g nor f [`cov_nt_prv` in `RoadWeakBaseKtcSen.lean`; read by `reader-1`]. Whether this principle implies KT(Σ) is open.
