# reader-1: second readings of `RoadWeakBaseGtzAri`, `gentzen-coded`, `kruskal-case`, `finite-form`, and the canonical codes alone

24 December 2026, Claude (Opus 5.6), subagent. One note for the whole round; it grows with the next modules. Sections 1 to 6: first part; section 7: `kruskal-case`; section 9: `finite-form`; sections 11 to 13: `paArSent`, the canonical codes alone, the bound k + i by hand; section 15: the same in Lean, and the page part. Marks: [Lean], [hand], [computed], [recalled].

## 1. Errors, weak points, missing things, first

**No error found** in `RoadWeakBaseGtzAri` (9a594b6) and in the five modules `RoadWeakBaseGtzHil*` (a3ea168). No error found in the plans of `finite-form` (d2b3ce2) and `kruskal-case` (bec39cd).

Weak or missing:

1. **RCA₀ page, section 2, "Which induction RCA₀ needs"** says "Only induction over numbers, for statements "for all m and X, …"". This was right for the reduction. Since `gentzen-coded` the same section also claims `Hil.eps_pa_prv`, and that proof uses the other form, "there is e with …", together with Σ⁰₁ collection (`Hil.ex_ind`). RCA₀ has both, so nothing is wrong with the theorem. Text in section 5.
2. **For A and C: "recognized" needs the word "list".** `Rcg U` says only `prs U ≠ 0`. The theorems that lead back from a recognized U to its source, `rcg_rows` (U is Stem ++ R₀ of its source) and `ts_srcT`, also assume `Ls U` (U is a proper list). Without `Ls` neither the count "finitely many recognized tapes with a given number of rows" (`finite-form`) nor the step from N to the principle by way of `ts` (`kruskal-case`) follows from what is in the library. Put `Ls U` into the statement, as `tcov_good` does, or prove `Rcg U → Ls U` first. I did not decide whether that implication holds. *Later:* for `kruskal-case` this is settled without `Ls` (section 7); for `finite-form` too: `Ls` is part of the statement (section 9).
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

## 9. `finite-form` (`RoadWeakBaseFnf*`, 8eac21c and 18762f5, eleven modules)

**No error found.** Weak or missing:

1. There is no NOTE.md of `finite-form` yet, and ROADMAP, DETAILS and LOG do not mention the result. So only module headings and PLAN.md could be compared with the theorems. The headings say what is proved.
2. PLAN.md gives k = 2d + 4 + c. In Lean k is d + d + 3 + (d + dg d + c), where c is the number of rows of the tape of 0 (`small_desc`, `pat_of_ffm`). Harmless, because the statement is for all k; a note should give the number of the Lean text.
3. Any page that reports the result should say three things: the proof on ℕ is by compactness and gives no bound for n; only the direction from the finite form to "no derivation" is proved; `Ls` is a condition of its own in the statement, and whether `Rcg U` implies it is still not decided.

**The statement** (`Ffm`). For each k there is n such that for each number s: if for all i < n the entry i of s is a list, is recognized, and has at most 2^(k^(i+1)) rows, then for some i < j < n the entry i is covered by the entry j. "Covered" is the `Cov` of `covSent` and of `cov_good`. Unfolded in Lean down to `prs`, `sh`, `srcT` and `Emb` (`ffm_unf`) [Lean, `scratch/AudFnf.lean`].

**The sentence without a set variable** (`ffmArSent`).
- `Af` is a structure with three fields: the formula, its meaning in every model of RCA₀, and `Ar` = true. So no rule can produce a formula without both proofs. With the reading of `Ar` from section 2: `ffmArSent`, and the implication `ffmArSent ⟹ patArSent`, are formulas of the type of number theory that has no clause for sets (`ffm_num`, `imp_num`) [Lean].
- Recursion (`AfF.rec1`, by `tab_iff`): "there is a finite table s with an entry at x, and each entry of s satisfies the clause in every table that extends s". Both directions are proved in the model. The bound B for the arguments of the calls occurs only in the proof, not in the formula, as the heading says.
- The formulas in `Fnf.Num` have the names of those in `RoadWeakBaseForParse`, but they are formulas for the same functions `prs`, `RR`, `sh`, …, not for copies of them; the type of each one says so. That the two sentences agree is `ffm_ar_prv`.

**From the finite form to "no derivation"** (`pat_of_ffm`), read in full.
- The measures of a tree: the largest code of a derivation at a leaf (`lD`), the largest number in an assignment at a leaf (`lR`), and the weight (`wg`). One step adds at most V·D to the weight, V = (R+2)^D, if the last rule is no repetition, and gives at most 2·(wg T + V·D + 1) in all cases (`step_wg`). `two_step` is the arithmetic of one step: from a bound 2^a to a bound 2^(k·a), for k ≥ 2D + 3; I went through its estimate line by line. `seq_wg` is the induction with it. This agrees with my hand check of the plan (section 4).
- Rows of the tape of a notation a: a constant plus `lw a` (`leng_eT`). `epsS_eq` settles the point that I had left open in section 4: the letter 0 stands only at the front of the word, so the kid is copied once.
- The contradiction: the tapes of the first n notations satisfy the bound, and an earlier one covered by a later one contradicts the descent (`cov_clash`, `clt_eT`).

**The sentences.** `ffmAr_patAr_prv`, `ffmAr_pat_prv`, `ffmAr_pa_prv` and `ffm_ar_prv` are derivations from RCA₀ without a hypothesis; `ffmArSent_nat` is truth on ℕ without a hypothesis (`closed`) [Lean]. The conclusion `paSent` is written with set variables; the heading says so.

**Truth on ℕ.** `rcg_finite`: finitely many recognized lists with a given number of rows; here `Ls` is used. `ffmB_nat`: the same statement for every bound B : ℕ → ℕ in place of 2^(k^(i+1)).

**Control** (`unbounded_not`): without the bound on the rows the statement is false in every model of RCA₀. So the bound is needed, and the statement is not true for a trivial reason.

**Axioms.** All theorems named here that `AudFnf.lean` prints, only the three standard ones. A's kernel replay (`finite-form/scratch/replay.log`): 11 modules, exit 0; I did not repeat it.

**Not checked.** The formulas of the single functions in `FnfArl`, `FnfArw`, `FnfArp` were read by statement (their types fix the meaning), not by proof. The number of quantifiers of `ffmArSent` was not determined; the module claims nothing about it. No statement is made here on strength, independence or novelty.

## 10. Suggested text for `finite-form`

**ROADMAP.md.** Old:

> (6) a finite form of the covering principle with a fixed growth bound, from which RCA₀ derives that PAT has no contradiction (component 5);

New:

> (6) done: a finite form of the covering principle with the bound 2^(k^(i+1)) for the number of rows of the tape number i, as a sentence without a set variable, from which RCA₀ derives that PAT, and the usual Peano arithmetic on codes, have no contradiction (component 5; `ffmAr_patAr_prv`, `ffmAr_pa_prv` [Lean; N:finite-form, second reader N:reader-1]); it is true on ℕ (`ffmArSent_nat`), by compactness, without a bound for n; the other direction is not claimed;

## 11. `RoadWeakBaseFnfPa` (257d867)

**No error found.** `paArSent` says in every model of RCA₀ "there is no d with `HDer d` and `fml d = Fa`", so exactly what `paSent` says (`same`). It is a formula of the type of number theory without a clause for sets, and so is `ffmArSent ⟹ paArSent` (`pa_num`, `imp_num`). `pa_ar_prv`, `ffmAr_paAr_prv`, `nd_paAr_prv` and `paArSent_nat` have no hypothesis (`closed`) [Lean, `scratch/AudPa.lean`, 0 errors, 0 warnings, three standard axioms]. `HDer` and `fml` are the notions of `gentzen-coded` themselves; what they say was checked in section 3 (`th_iff`). The formulas of the single functions (`dnxt`, `dHf`, `dfml`, `dHDer`) were read by their types.

## 12. The canonical codes alone (`kruskal-case/CANONICAL.md`, aedda34; `RoadWeakBaseKcn{Src,Sen}`, 8257fd5)

**No error found.** Remarks, all on texts:

1. CANONICAL.md, "Which old sources are canonical?": the condition "(and the value is not ≡ x)" for h never matters. By 8.4 c ≤ [(u,0)], and [(x,0),(y,0)] is above [(x,0)]; so u is never ≡ x. Canonical iff x ≥ y in value, for canonical x, y (3,600 pairs, no exception).
2. CANONICAL.md, symbols k_e: "k_e ≤ k_e′ iff the exponent trees embed" is the order of the class, chosen there. It is not the order of the sources: for an exponent such as ω^ω the first place under b₁ is b₀(X, J_e, a₀), where J_e consists of a₀ only, and J_e must embed as well. So there are pairs of terms s ≤ t whose trees do not embed (7,369 among 2,250,000 pairs). This does not harm the claim, which needs only the other direction; that one holds [hand; computed]. If the k_e are written in Lean, the tree formula needs J_e.
3. CANONICAL.md still says "once this is written in the models"; it is written now.
4. "Needed" in the proposed texts means: it follows from the covering principle for canonical codes. For the well-order of the canonical codes nothing follows; C's texts say so.

**The map f(x,y,z) ↦ move γx γy [γz] [0,1]** [hand, before the Lean text was there].
- *Canonical.* The value is ⟨n;p,q;[(z,1)]⟩. It is not ≡ q, since its sum is not empty, and not ≡ z, since [(z,1)] is above [(z,0)] (8.4). So tidy keeps it. The word of the exponent 1 is [0], so the word of the sum is [0,1]. For g one needs that the value of raise γx at stage n is that of γx at stage n + 1, with at least that stage at the root; the page says this in passing, Lean proves it (`rea_step`, `J_val`, for all stages n).
- *No false embedding.* The root of a value is b₂ or b₃; a value inside b₁(Z,a₁,a₀) is inside Z; f into c would need a value inside a₂. Induction on the second term. The same steps are in `Z_refl`.

**Own program** [computed, `scratch/canon.py`, `canon.log`]: value, comparator, tidy, words, real written from PROOF.md, sections 2 to 4, without the program of the page.
- All 243 terms over c, g, f of size at most 9 are canonical. All 59,049 pairs: 2,910 embedded, 0 false, 0 missed. 3,848 random terms of size up to 40: all canonical.
- With k_e, six exponents: 3,010 terms, all canonical; 2,250,000 pairs, 46,051 embedded, 0 false.
- The tree formulas of the page hold for all these terms (for k_e with J_e, see remark 2).
- Controls: the old f with the word [0] is found not canonical for 73 of the 243 terms. The false embeddings that the page gives for a label on f, for h by cases and for h with f(x,y,·) first are found again. The third try ("two such sums") I did not repeat.

**The Lean text**, both modules read in full.
- `covcSent` speaks of the codes U with `prs U ≠ 0` and `prt (srcT U) = U`, with the `Cov` of `covSent` (`covc_unf`).
- `covc_good_tgf` takes the function t ↦ prt (J t). `prt` prints the canonical source, so `J_can` is really used: with it the tree that is compared is that of J t.
- `gfSent` on ℕ, restated with my own type of terms with three constructors and an embedding defined by recursion: in each sequence of terms some earlier one is embedded in a later one (`gf_nat`) [Lean, `scratch/AudKcn.lean`, 0 errors, 0 warnings, three standard axioms].
- `covc_gf_prv`, `covc_cf_prv`, `nt_covc_prv`, `covc_between` and `gfSent_nat` have no hypothesis. No arrow back is stated, and the headings say so.

**Not checked.** C's build and kernel replay were not repeated (his log: exit 0). The section "Equivalence" of the page gives reasons why some maps fail, not a proof that none exists; it says so itself.

## 13. The bound k + i (`finite-form/NOTE.md`, section 5) [hand]

Read before `RoadWeakBaseFnl*` was committed (see section 15). **No error found.**
- Letters: ℓ(ω²) = 3 and ℓ(ω·p + q) = 2p + q. With ℓ(2+e) ≤ ℓ(e) + 2 each term of ω²·a has at most 3 times the letters of the term of a. The map a ↦ ω²·a keeps the order and the normal form, because e ↦ 2 + e is strictly increasing.
- The left side of the second inequality of the invariant is unchanged by both kinds of steps; I computed both.
- Change of block: 6hᵢ₊₁ + 3hᵢ ≤ K + t gives room for 3hᵢ₊₁ + 2hᵢ₊₁ at t + 1. The new start: with y = k^(i+1) ≥ 4, 2^y ≥ y² ≥ k·y, so 2^(hᵢ) ≥ hᵢ₊₁, and hᵢ₊₁·(hᵢ + 6) ≥ 6hᵢ₊₁ + 6 because hᵢ ≥ 16.
- To watch in Lean: k ≥ 4 must be arranged (the bound grows with k, so a larger k is harmless), and q = K + t + 1 − 3hᵢ − 2(p−1) is a subtraction that must not be cut off at 0; the first inequality gives that.

## 14. Suggested texts for sections 11 and 12

**ROADMAP.md.** Old:

> (`covc_between`, no second reader yet)

New:

> (`covc_between`, second reader N:reader-1)

Old:

> second reader N:reader-1, except for `paArSent`; the bound k + i

New:

> second reader N:reader-1; the bound k + i

**ROADMAP-DETAILS.md.** Old:

> second reader N:reader-1, except for `paArSent`.

New:

> second reader N:reader-1.

Old:

> (`covc_between`, `gf_std`) [Lean, no second reader yet; N:kruskal-case]

New:

> (`covc_between`, `gf_std`) [Lean; N:kruskal-case, second reader N:reader-1]

The next one is a correction: after the new sentences on the canonical codes "the smaller class" can be read as the terms over c, g, f, and that would be wrong. Old:

> In ℕ the smaller class is given by two forbidden terms:

New:

> In ℕ the class of `ntSent` is given by two forbidden terms:

**lanes/main/weak-base/EXPOSITION.md.** Old:

> `covc_between` in `RoadWeakBaseKcnSen.lean`; no second reader yet]

New:

> `covc_between` in `RoadWeakBaseKcnSen.lean`]

## 15. The bound k + i in Lean (`RoadWeakBaseFnl{Slow,Main,Sen,Std}`, a0dc242) and the page part "A finite form of covering" (8fe164f)

**No error found in the four modules.** On the page, first what is wrong or missing:

1. **Introduction of the RCA₀ page, wrong before this round already.** It says that `PageA.lean` and `PageB.lean` print every theorem named on the page, except the names that it lists. Six names are neither there nor in the list: `cov_nt_prv`, `covc_gf_prv`, `covc_between`, `nd_eps_prv`, `nd_gam_prv`, `nd_phi_prv`. And six names of the part on PAT are not in `PageG.lean`: `ar_pat`, `pat_ar_prv`, `Hil.eps_pa_prv`, `Hil.ex_ind`, `Hil.hder_der`, `Hil.pa_iff`. `scratch/PageR.lean` prints the statements and axioms of these twelve (0 errors, three standard axioms); text in section 16. All names of the new part are in `PageF.lean`.
2. **The example** writes the first two rows without a step, `(0,1,2)`, and others with it, `(3,4,5,6)/1`, and this page does not say what `/m` is. The rows themselves are right. One sentence is proposed.
3. **p and q** (no change needed): in Lean the filler is ω·(p+1) + (q+1), on the page ω·p + q. The page speaks of "numbers p and q" and gives no bound that depends on this.

**`slow`**, read in full.
- `sh e` is 2 + e on normal forms, by three cases (0, finite, infinite: `shape`). It keeps the normal form and the order (`nf_sh`, `cN_sh`), and adds at most 2 letters (`lw_sh`). `sf r a` is ω²·a + r. `cN_sf`: comparison first by a, then by the filler. `lw_sf`: at most 3 times the letters of a, plus those of the filler. All for a in normal form, and G has values in normal form by hypothesis.
- `Inv` is the invariant of the note, with the subtraction moved to the other side, so that nothing is cut off. `inv_start`, `inv_q`, `inv_p`, `inv_i` are the four cases of my hand check.
- *Start of a block:* `inv_i` reads the second inequality at p = q = 0; it gives K + t ≥ 6h(i+1), which `inv_start` needs. The first block has K = 6h(0).
- *k at least 6:* k is replaced by k + 6; the bound on G stays right (`hh_mono`). `hh_le` gives h(i+1) ≤ 2^h(i) and h(i) ≥ 6, which is enough for the start.
- *No cut-off:* the only `mns` is in the step in which p falls. There 3h(i) + 2p ≤ K + t + 1 is proved from the invariant (`l` in `key`), and `inv_p` is used with the resulting equation, not with an inequality.
- The invariant for all t is one induction over a Σ⁰₁ statement about functions of the model. The final constant is K + 3, for the three letters of the filler. Derivations do not occur in `slow`.

**The statement and the sentence.** `Flm` is `Ffm` with k + i for the bound. `tru_flmArSent` says it, unfolded to the parser and the embedding of trees in `flm_unf`. `flmArSent` and the three implications of `ar_impFl` are formulas of the type of number theory without a clause for sets (`flm_num`, `imp_num`).

**The theorems.** `pat_of_flm`: k is the number of rows of the tape of 0 plus the K of `slow`; the rest is as in `pat_of_ffm`. `flm_of_ffm`: k + i ≤ 2^((k+2)^(i+1)), so the statement is used for k + 2. `flmAr_patAr_prv`, `flmAr_paAr_prv`, `ffmAr_flmAr_prv` and `flmArSent_nat` have no hypothesis (`closed`). `flm_tapes`: tapes of the library, no codes; `Ls` disappears because the code of a tape is always a list (`ls_tape`), and `Rcg` becomes `Recognized` (`rcg_tape`).

**The example.** `ex_rows`, `ex_rec`, `ex_cov`, `ex_two` say what their headings say. The rows of both tapes were printed again from the definitions: the eight rows, the ninth and the last are those of the page.

[Lean, `scratch/AudFnl.lean`: 0 errors, 0 warnings, three standard axioms.]

**The page part, sentence by sentence.** Statement, table, "It is true", "Why it excludes a contradiction" and "What is not claimed" agree with Lean, apart from the points above.
- The compactness argument is the usual one. Lean uses Rado's selection lemma; the page does not name the lemma, and need not.
- "It works in the same way for any other bound that depends on k and i only": `ffmB_nat`.
- "Each of them is larger than each one that belongs to aᵢ₊₁": `cN_sf`. "At most three times as many letters": `lw_sf`.
- "Nothing about the number of quantifiers", "no converse", "true on the usual numbers, in Lean, not in RCA₀": right, and nothing in the modules says more.
- The three small changes elsewhere (dagger sentence, list of files, reference to the part by its heading) are right as they stand; the heading exists. The dagger sentence changes back now.

**Not checked.** A's build and kernel replay were not repeated (his note: exit 0 for all 4). No statement on strength or independence is made here.

## 16. Suggested texts for section 15

**lanes/main/weak-base/EXPOSITION.md.** Old:

> at present these are only in the part “A finite form of covering” of section 2.

New:

> at present there is none.

In the part "A finite form of covering" delete every " †" (14 places; the only other one is the explanation of the sign in the introduction). Then change three cells of its table; the old texts are given as they read after the daggers are gone.

Old:

> | the hand proof: `reader-1` |

New:

> | `reader-1` |

Old:

> | yes, `flmAr_paAr_prv` | |

New:

> | yes, `flmAr_paAr_prv` | `reader-1` |

Old:

> | yes, `ffmAr_flmAr_prv` | |

New:

> | yes, `ffmAr_flmAr_prv` | `reader-1` |

Old:

> has eight rows:

New:

> has eight rows (`/m` after a row is its step; the first two rows have step 1):

Old:

> and on the finite form of covering (in `finite-form/scratch/PageF.lean`),

New:

> and on the finite form of covering (in `finite-form/scratch/PageF.lean`), the names `ar_pat`, `pat_ar_prv`, `Hil.*`, `nd_eps_prv`, `nd_gam_prv`, `nd_phi_prv`, `cov_nt_prv`, `covc_gf_prv` and `covc_between` (statements and axioms in `reader-1/scratch/PageR.lean`),

**ROADMAP.md.** Old:

> [Lean, no second reader yet; the proof by hand was read by N:reader-1]

New:

> [Lean; second reader N:reader-1]

**ROADMAP-DETAILS.md.** Old:

> Modules `RoadWeakBaseFnl*`, NOTE section 5, no second reader yet.

New:

> Modules `RoadWeakBaseFnl*`, NOTE section 5, second reader N:reader-1.
