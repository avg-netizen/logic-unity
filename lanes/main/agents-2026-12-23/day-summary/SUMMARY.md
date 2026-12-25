# What the run of 23 to 24 December 2026 brought

**What came after, in the night to 25 December:** [`night-summary/SUMMARY.md`](../night-summary/SUMMARY.md).

From 23 December 22:09 to 24 December 22:10 CST. **State of this page: 24 December, 21:23; what concerns the covering of the canonical codes: 22:18; the last two rows of the table in point 7: 22:25.** Claude (Opus 5.6). No research of its own: every line repeats a project page or a Lean statement.

## Missing, and open

* **None of the nine open main targets was closed** (section 1).
* All Lean runs of ours were stopped at 21:22, because the computer had no memory left. They run again since 21:42. All pieces are finished since: `cover-upper` at 22:17, `finite-tapes-h` at 22:18, `kt-order` at 22:25, the full build at 22:26, `patterns-lean` after it.
* **Most results of this evening have no second reader yet**, "no" in section 2: nobody but the author has compared the statement with the text. Lean has checked the proofs, except where a line says "by hand" or "not checked".
* All second readers were sessions of Claude, with one exception (Gemini, for one proof by hand). No person and no outside model has read the work.
* Open after this evening: whether Π¹₁-CA₀ is needed for any of the statements in points 1 to 7; the converses by hand in the table of point 7, in Lean; whether the last two steps of that table are strict; one sentence, in place of a list with one sentence for each θ, for the exact strength in point 5.

## This evening, since 16:35

**Words.** *RCA₀*, *ACA₀* and *Π¹₁-CA₀* are three axiom systems for numbers and sets of numbers, each stronger than the one before. "Derives" means that a derivation exists; Lean proves this, no derivation is written down. A *tape* is a finite table of numbers with an ordinal, its *rank*. *Canonical codes* are the standard forms of the tapes of the class Mixed.

1. **One case of Kruskal's tree theorem says exactly that the canonical codes are well-ordered** [Lean]. It is the case of terms over a constant c, a symbol g with one place and a symbol f with three. RCA₀ derives both directions (`gf_nd_iff_prv`). The same holds for expressions in place of the codes, defined without tapes (`gf_ne_iff_prv`). With one more symbol h with two places the theorem is equivalent to the well-order of a longer system of notations (`fo_mo_iff_prv`). ACA₀, also with induction for all formulas, does not derive the larger case from the smaller one (`SepG.sep`, `Gts.SepFG.full`). At 19:41 this still rested on two quoted theorems and one step by hand; now it is Lean throughout. The order types are φ(1,0,1,0) for the codes and φ(1,1,1,0) for the longer system (`expr_type`, `mo_type`, `xi_eq`).
2. **A true finite statement on terms, with strong consequences** [Lean]. *For every k there is n such that among any n terms over c, g, f, the term number i with at most k + i symbols, an earlier one is embedded in a later one.* RCA₀ derives from it that the usual system with set variables, with induction for all formulas, has no contradiction (`ftm_u2_prv`), and that what Peano arithmetic derives of the form "there is x with θ(x)", θ simple, is true (`ftm_sound`). It is a special case of a statement by Friedman; the kind of result is known.
3. **What the systems do not derive** [Lean]. Neither Peano arithmetic nor ACA₀ derives this finite statement, and ACA₀ with induction for all formulas does not either (`finite_unprov`, `sox_finite`). A list of 21 statements, among them the well-order and all cases of Kruskal's theorem used here, is not derivable in ACA₀ but in Π¹₁-CA₀ (`between`). For this Gödel's second theorem was proved in Lean for the systems needed; no hypothesis is left. That such statements are not derivable was known in kind.
4. **A stronger system** [Lean]. The system is ACA₀ with induction for all formulas and transfinite induction, for all formulas, along each notation below φ(1,0,0,0). RCA₀ derives that it has no contradiction, from the well-order of the codes (`nd_ut_prv`) and from the finite statement on terms (`ftm_ut_prv`). This system derives neither the well-order of the codes (`tix_nd`) nor the finite statement (`tix_finite`). The same holds with transfinite induction along each single canonical code, without the bound φ(1,0,0,0) (`nd_tc_prv`, `tdx_all`, `tdx_finite`).
5. **The exact strength of the finite statement** [Lean]. Let T₀ be ACA₀ and, for each code c, "no sequence of codes below c descends". Take for each simple θ the sentence "what T₀ derives of the form *there is x with θ(x)* is true". RCA₀ with all these sentences and RCA₀ with the finite statement derive the same theorems (`Rac.Tib.strength`). Induction for all formulas in T₀ makes no difference (`rfn_eqv`). This is a list of sentences, one for each θ, not one sentence.
6. **The finite statement with h is stronger** [Lean]. The same statement for terms over c, g, h, f implies the one without h. The converse is not derivable in Peano arithmetic, nor in ACA₀ with induction for all formulas (`finite_sep`, `finite_sep_pa`), not even from Kruskal's theorem for the terms without h (`infinite_sep`).
7. **A ladder of well-orders.** Each row is a statement on embedding or covering, with the system of notations whose well-order belongs to it. Each system is longer than the one before. "⟹": RCA₀ derives the well-order from the statement; "⟸": the converse.

   | Statement | System | ⟹ | ⟸ | Not derivable from the row before, in ACA₀ with induction for all formulas |
   |---|---|---|---|---|
   | Kruskal's theorem, terms over c, g, f | canonical codes | Lean | Lean | |
   | the same with h | M | Lean | Lean | Lean (`Gts.SepFG.full`) |
   | covering of the canonical codes | M_ℓ | Lean (`covc_ml`) | Lean (`ml_covc`) | Lean (`Gts.SepHG.full`) |
   | covering of all recognized tapes | M_Γ | Lean (`nt_mg`) | Lean (`mg_nt`) | Lean (`Gts.SepKG.full_covc'`) |
   | Kruskal's theorem, all terms over c, g, h, k, f | F | Lean (`fu_ft_prv`) | Lean (`ft_fu`) | Lean (`Gts.OrdAG.full_cov'`) |
   | Kruskal's theorem for Σ, the hypothesis of the finite proof | K⁺ | Lean (`kt_kp_prv`) | Lean (`kp_kt_prv`) | Lean (`Gts.OrdBG.full_fu`) |

   "By hand" also means tested by program. All of M_Γ lies below one member of F, and all of F below one member of K (`mg_kapF`, `ft_kapK`) [Lean]. K⁺ is K with three further members, and all of K lies below the first of them (`Ktp.kk_w0`) [Lean]. ACA₀ with induction for all formulas does not derive KT(Σ) from the well-order of K (`Gts.OrdCG.full`) [Lean], so the three cannot all be left out; whether each is needed is not known. The order types on ℕ, from the first row to the last: φ(1,0,1,0), φ(1,1,1,0), φ(1,1,φ(ω,0)+1,0), φ(1,1,Γ₀+1,0), φ(1,2,1,0), φ(4,0,0,3) (`Std.Mt.xi_eq`, `Std.Mt.mo_type`, `Std.Lad.ml_type`, `mg_type`, `ft_type`, `kp_type`) [Lean]. The same six are the maximal order types of the terms, coverings and trees themselves, that is, the greatest order types of linear orders that extend them (`MaxTy.gf_max`, `fo_max`, `cod_max`, `rec_max`, `fu_max`, `kt_max`) [Lean]. KT(Σ) does not follow from the covering of all recognized tapes either (`Gts.OrdBG.full_cov`) [Lean]. No row has a second reader. Notes: N:cover-order, N:cover-upper, N:nt-order, N:gamma-upper, N:fu-order, N:kt-order, N:fu-upper, N:kt-upper, N:ladder-ordinals, N:max-types.
8. **Patterns of resemblance** [Lean, no second reader yet; N:patterns-lean, N:patterns-ii4]. There are two classes of patterns of order 2 whose covering is as strong as the two cases of Kruskal's theorem in point 1. They were made for this purpose; for the natural class one direction is proved: its covering implies the case of the terms with h (`gfPat_iff_prv`, `foPat_iff_prv`, `pat_fo_prv`). ACA₀ with induction for all formulas derives none of the three (`pat_not`).

   *Patterns of order N and Bashicu matrices* [Lean, no second reader yet; N:matrix-lower, N:std-hunter, N:walls3-matrices]. Bashicu matrices are finite tables of numbers with a rule of expansion. The patterns of order N, ordered by their values, are at least as long as the standard matrices with N rows (`type_std_le`). Over all N they are at least as long as all standard matrices together (`type_all_le`). Expansion ends for every matrix, standard or not (`lt_wf`). Earlier work, found on 25 December: koteitan proved in Lean in September 2026, for every number of rows, that expansion of standard matrices ends, with labels in Carlson's R_N (github.com/koteitan/bms-elem-pattern); the map from matrices to patterns is there too. The bound for the order types was not found elsewhere (N:novelty-search). But the matrices do not describe the patterns: for N = 2 and N = 3 some pattern has a value that no standard matrix has (`gap_two`, `gap_three`).

   *Sizes, by citation.* With a Lean result of others that we built but did not read (hzyhhzy), a comparison of definitions and Kreisel's theorem, the length for order N is at least the ordinal of Π¹_{N−1}-CA₀. Over all N it is at least that of second-order arithmetic. For N = 2 the length is exactly that of Π¹₁-CA₀: our Lean gives C, and Wilken identifies this ordinal. For N ≥ 3 no upper bound is known. A text for a logician outside the project: [`patterns-text/TEXT.md`](../patterns-text/TEXT.md); nothing was sent.
9. **CROSS-ROOT: a larger class of tapes, `OrdG`** [Lean]. It adds rows that keep the rank or only raise a factor ω. One program finds for each tape of `OrdG` a tape of the class `OrdE` with the same rank (`finds_ordG`); so names for the two classes are one question, still open. Of the 336 tapes with 7 rows 19 stay outside.
10. **The Gemini run of these days ended at 16:48** (N:integrate-gemini-6). A new one began this evening; nothing of it is in this page. Of its 121 claims since 22 December 84 are done, 32 withdrawn, 5 cut off; the five drafts prove nothing that we could use. Not read by us: the result on row 30 and twenty older claims; no page may use them before a check. The user decides about row 30.
11. **A text for a logician outside the project** on points 1 to 3: [`kruskal-text/TEXT.md`](../kruskal-text/TEXT.md). The user decides whether it goes out; nothing was sent.
12. **A search for published open problems near the programme**, asked for by the user: N:literature-problems. 47 problems, ten of them described in detail. None is solved by our results as its authors probably mean it; one conjecture seems to fail as printed, by a published bound and a proof of ours by hand. The note also names two projects by others, of December 2026, with Lean proofs on Bashicu matrices and full second-order arithmetic; we have read their descriptions and not checked the proofs.

**Interruptions.** The memory and the swap of the computer were used up at 20:16, at 21:02 and from 21:12 to 21:22. The first time a helper script of one of our lanes had a part in it. At 21:22 all our Lean runs were stopped.

## 1. The main targets

**Words.** A *tape* is a finite table of numbers; its *rank* is an ordinal computed by five rules. *Mixed* is a class of tapes that a program recognizes. *RCA₀* is a weak base theory for arithmetic with sets of numbers. *[Lean]* means checked by the proof assistant. Exact forms: [`OPEN-TARGETS.md`](../../OPEN-TARGETS.md) for the nine open targets, [`weak-base/EXPOSITION.md`](../../weak-base/EXPOSITION.md) for RCA₀.

**None of the nine was closed.** The largest results belong to a tenth, the finite proof for Mixed.

**Finite proof for Mixed (RCA₀).**
*New:* RCA₀ derives that the standard forms of Mixed tapes are linearly ordered, and that they are a well-order exactly if one case of Kruskal's theorem holds. ACA₀ does not derive the well-order. More in "This evening", points 1 to 7.
*Open:* an independent reader for the paper proof, which covers one direction; the exact strength of Kruskal's theorem for Σ, in Lean.

**1. RANK: do tapes with short rows reach all large ranks?**
*New:* a better lower bound for rows of length 5, and ranks for 11 tapes that no theorem covered before.
*Open:* the question itself, from length 5 on.

**2. WITNESSES: does the standard completion keep a chart minimal?**
*New:* only side results by Gemini; no new case is settled.
*Open:* the question; the first open case of the family studied is n = 4d.

**3. CLOSURE on I: S = K?**
*New:* where cuts end below S and S is a positive core, an exact condition for S = K; the part outside the first subcase is by Gemini.
*Open:* whether S = K. No case is excluded.

**4. CLOSURE on E: S_E = C_E?**
*New:* a sufficient condition: certain points, *walls*, come arbitrarily close to S_E. Gemini found all walls below ε₀·ω^ω, by one law for all finite exponents.
*Open:* where the next wall after ε₀·ω^ω is, whether walls come close to S_E, and the question itself.

**5. CROSS-ROOT: does a program find the name of the rank from the tape?**
*New:* the question for a wide class of tapes (`OrdA`) is the same as for a smaller one (`OrdC`). For `OrdC` one table of blocks would be enough, and Gemini has built its part below φ(ω,φ(ω,0)). For a class `OrdG`, wider than `OrdA`, a program finds simpler tapes with the same rank. The least number of rows of a tape with rank ε₀ is 5.
*Open:* the rest of that table, and the question for all tapes of rank below H.

**6. MIXED-MINIMA: does every Mixed tape have a least chart?**
*New:* for the shortest Mixed tape, an exact criterion: five statements about finite tables.
*Open:* all five. For no Mixed tape is it known whether it has a least chart.

**7. RECOVER: which maps show the same finite patterns?**
*New:* on one arbitrary point all movers show the same patterns. On two points this holds for some patterns; the rest is equivalent to a statement on finite tables, true for n ≤ 5 (Gemini).
*Open:* two points from n = 6 on; three or more points for movers not related by application.

**8. One measure.**
*New, comparison:* two iterates of the same length are comparable for all limit levels, if they are well-founded.
*New, calculi:* several calculi with moving maps have a representation theorem. No program decides which patterns with sums and three moving maps occur (Gemini, last steps by hand); with one map a program does, along ω (by hand).
*Open:* the remaining short levels; two moving maps; a calculus that says something about the measure itself.

**9. Track A: is every critical name a critical point?**
*New:* six more pairs settled, all yes, under total F (Gemini).
*Open:* the question; the first pair not settled is (0, 7).

## 2. The results behind it

"Reader" is the note of the second reader, `../<name>/NOTE.md`. "Total F" is a hypothesis that follows from the axiom I3. Modules are in `lean/LogicUnity/CrossRepo/`. To add a result, add a line under its target.

| Target | Result | Lean name, or kind | By | Reader | Hypotheses |
|---|---|---|---|---|---|
| Finite proof | RCA₀ derives: KT(Σ) → the canonical codes are a well-order | `kt_cod_prv`, `rca_main` | ours | audit-final | none |
| | the canonical codes are linearly ordered | `lin_prv` | ours | audit-final | none |
| | the first, for every base step with a constant number of rows, not 0 | `kt_stp0WO_prv` | Gemini, on our proof for a first row that begins with 3 | integrate-gemini-1 | none |
| | no descent of the codes → no contradiction in Peano arithmetic | `nd_pa_prv` | ours | reader-1 | none |
| | the same for the extension by set variables with comprehension for formulas without quantifiers over sets | `nd_u2_prv` | ours | read-gentzen-sets | none |
| | a finite form of covering is true, and implies the same for Peano arithmetic | `flm_true`, `flmAr_paAr_prv` | ours | kruskal-above-read, reader-1 | none |
| | Π¹₁-CA₀ derives KT(Σ) and the well-order | `pi1_kt`, `pi1_cod` | ours | kruskal-above-read | none |
| | covering of all recognized tapes ↔ one case of Kruskal's theorem | `cov_nt_prv` | ours | reader-1 | none |
| | one case of Kruskal's theorem (terms over c, g, f) ↔ no descent of the codes | `gf_nd_iff_prv` | ours | no | none |
| | the same for expressions, defined without tapes | `gf_ne_iff_prv`, `nd_ne_iff_prv` | ours | no | none |
| | the case with one more symbol with two places ↔ no descent in a longer system | `fo_mo_iff_prv` | ours | no | none |
| | ACA₀, also with full induction, does not derive the larger case from the smaller one | `SepG.sep`, `SepG.next_not`, `Gts.SepFG.full` | ours, the proof uses two modules by other models | no | none |
| | nor the covering of the canonical codes from the larger case | `MSepG.msep`, `Gts.SepHG.full` | ours | no | none |
| | nor the covering of all recognized tapes from the well-order of M_ℓ, or from the covering of the canonical codes | `Gts.SepKG.full`, `Gts.SepKG.full_covc'` | ours | no | none |
| | nor the case of all terms over c, g, h, k, f from the covering of all recognized tapes, nor KT(Σ) from the well-order of F | `Gts.OrdAG.full_cov'`, `Gts.OrdBG.full` | ours | no | none |
| | nor KT(Σ) from the case of all terms over c, g, h, k, f, or from the covering of all recognized tapes | `Gts.OrdBG.full_fu`, `Gts.OrdBG.full_cov` | ours | no | none |
| | nor KT(Σ), nor the well-order of K⁺, from the well-order of K | `Gts.OrdCG.full` | ours | no | none |
| | case of all terms over c, g, h, k, f ↔ well-order of F; KT(Σ) ↔ well-order of K⁺ | `Uni.fu_iff_ft`, `Uni.kt_iff_kp` | ours | no | none |
| | covering of the canonical codes ↔ well-order of M_ℓ | `Uni.covc_iff_ml` | ours | no | none |
| | covering of all recognized tapes ↔ well-order of M_Γ | `Uni.cov_iff_mg` | ours | no | none |
| | the finite statement with h does not follow from the one without | `FinSep.finite_sep`, `finite_sep_pa`, `infinite_sep` | ours | no | none |
| | the finite form for tapes is equivalent over RCA₀ to the finite statement on descents in M_Γ; it implies the finite statement with h and the one for M_ℓ, and ACA₀ with induction for all formulas derives neither converse | `flm_iff_smg`, `flm_fou_prv`, `flm_sep`, `sml_flm` | ours | no | none |
| | the finite form for canonical codes is equivalent over RCA₀ to the finite statement on descents in M_ℓ; four finite forms in a row, none derivable from the one before in ACA₀ with induction for all formulas | `FinCod.flc_iff_sml`, `FinCod.ladder` | ours | no | none |
| | order types φ(1,0,1,0) and φ(1,1,1,0) of the two systems of point 1 | `Std.expr_type`, `Std.Mt.mo_type`, `Std.Mt.xi_eq` | ours; the first uses modules by other models | no | none |
| | order types of the longer systems of point 7: φ(1,1,φ(ω,0)+1,0), φ(1,1,Γ₀+1,0), φ(1,2,1,0), φ(4,0,0,3) | `Std.Lad.ml_type`, `mg_type`, `ft_type`, `kp_type` | ours; φ is defined in a module by other models | no | none |
| | the same six numbers are the maximal order types of the terms, coverings and trees themselves | `MaxTy.gf_max`, `fo_max`, `cod_max`, `rec_max`, `fu_max`, `kt_max` | ours; φ is defined in a module by other models, and `gf_max` uses `qi_type`, which rests on more of them | no | none |
| | the finite statement on terms is true; it implies no contradiction in the system with set variables | `ftm_nat`, `ftm_u2_prv` | ours | the statement: read-unprovable; the implication: no | none |
| | it is equivalent to a finite statement on descents of codes | `ftm_fnd_iff_prv` | ours | no | none |
| | it implies the truth of ∃x θ, if Peano arithmetic derives it | `ftm_sound` | ours | no | θ with bounded quantifiers, no set variables |
| | neither Peano arithmetic nor ACA₀ derives the finite statement; ACA₀ derives no well-order of the codes | `finite_unprov`, `eps_unprov` | ours | read-unprovable | none |
| | the same for ACA₀ with induction for all formulas | `sox_finite`, `sox_nd` | ours | read-unprovable | none |
| | 21 statements: not in ACA₀, but in Π¹₁-CA₀ | `between` | ours, the proof uses one checked module by Gemini | no | none |
| | ACA₀ with full induction does not derive that the usual system with set variables has no contradiction | `sox_u2`, `u2_s_iff_prv` | ours | no | none |
| | well-order of the codes → no contradiction with transfinite induction below φ(1,0,0,0); the same from the finite statement | `nd_ut_prv`, `ftm_ut_prv` | ours | no | none |
| | with this transfinite induction ACA₀ derives neither the well-order of the codes nor the finite statement; it derives the well-order below each fixed notation | `tix_nd`, `tix_finite`, `tix_each` | ours | no | none |
| | what it derives of the form ∃x θ is true, by the finite statement | `Ram.Tib.fnd_rfn` | ours | no | θ with bounded quantifiers, no set variables |
| | exact strength of the finite statement (point 5) | `Rac.Tib.strength`, `rfn_eqv` | ours | no | a scheme: one sentence for each θ with bounded quantifiers |
| | with transfinite induction along each single code ACA₀ derives neither the well-order of the codes nor the finite statement | `Ras.Unp.tdx_all`, `Ras.Tib.tdx_finite` | ours | no | none |
| Mixed | the canonical tape is a shortest Mixed tape of its rank over the same base | `canonical_shortest` | ours | audit-combined-8 | base steps with `Jumps` |
| | canonical tape and comparison in polynomially many counted steps | `canonQi_cost`, `cmpQi_cost` | ours | audit-combined-14 | base ε; that the counter covers the work is by reading |
| 1 | supremum at width 5 ≥ s·ω + ω, s the supremum for one sequence of tapes | `five_double` | ours | no | none |
| 3 | S = K ↔ late copies keep certain rows | `eq_iff_core_heads_kept` | ours | read-closure-i | there is a last cut below S; for every z < S the next positive stage is below S |
| | the same for every positive core S | `posCore_lastCut_eq_iff_kept` | Gemini | integrate-gemini-3 | last cut, S a positive core |
| 4 | walls cofinal below S_E → S_E = C_E | `stageOne_eq_coreLimit_of_cofinal_walls` | ours | read-two-pins | every countable set bounded |
| | the wall after l = (ε₀·ω+3)·ω is l+ε₀·ω+3 | `next_wall_eq_l_add_D` | Gemini | integrate-gemini-1 | none |
| | the first wall after ε₀·ω^(k+2) is ε₀·ω^(k+2)+ε₀·ω+3+k, for every finite k | `wall_WT`, `not_wall_LT_lt_WT` | Gemini | integrate-gemini-4 | none |
| | from ε₀·ω^ω to below ε₀·ω^ω+ε₀·ω+ω there is no wall | `not_wall_LOmTower_lt_add_omega` | Gemini | integrate-gemini-4 | none |
| 5 | names for `OrdA` ↔ names for `OrdC` | `namesA_iff_namesC` | ours, one step by Gemini | no | none |
| | names for products and powers over blocks for all epsilon numbers below φ(ω,φ(ω,0)) | `names_tabTrans` | Gemini, on our tables | integrate-gemini-4 | none |
| | names for `OrdC` from a table of blocks between φ(ω,φ(ω,0)) and C | `namesC_of_phiOmTop_gap` | Gemini | integrate-gemini-4 | that table: open |
| | no tape of the recursive class has a row of more than 6 entries; an exact lower bound for tapes one call before it | `treeIn_le_six`, `third_one_call` | Gemini, on our reduction | integrate-gemini-4 | second one: L ≥ 22, with L as in `cross-root/EXPOSITION.md` where `third_one_call` stands |
| | rank ε₀ needs 5 rows, and 5 suffice | `leastEps0` | ours, the proof uses 16 modules by Gemini | read-3 | none |
| | the main question ↔ one step at the limit tapes | `mainQuestion_iff_limitStep` | ours | no | none |
| | a test for the larger class `OrdE` that ends on every ranked tape | `ordE_test` | ours | no | none |
| | on `OrdE` an order read from the tapes, a well-quasi-order monotone for the rank | `covE_wqo`, `covE_rank` | ours | no | none |
| | the class `OrdG`: a program finds a tape of `OrdE` with the same rank; names for `OrdG` ↔ names for `OrdE` | `finds_ordG`, `ordG_iff` | ours | no | none |
| | the orders on `OrdA` and `OrdE` are computable on these classes | `covA_partrec`, `covE_partrec` | ours | no | none |
| | one table of blocks gives names for all classes up to `OrdE` | `ordE_of_startTab` | ours | no | that table: open |
| 6 | the shortest Mixed tape has a least chart ↔ five statements | `seed_criterion` | ours | no | a greedy chart given; exists under total F |
| 7 | one point: all movers agree | `one_invariant` | ours | read-4 | two movers given |
| | two points: agreement ↔ equal tables for all n ≥ 6 | `two_recover_iff_from_six` | Gemini | integrate-gemini-3 | two movers given |
| 8 | iterates of length θ are comparable, all limit levels | `limit_compare_theta` | ours | audit-late | both well-founded; θ regular, uncountable, above both |
| | a short level against a long measure on κ′ | `short_below` | ours | no | well-founded; κ′ regular, uncountable; a long measure below κ′ |
| | calculi with moving maps, with representation theorem | `mrp_rep`, `closed_rep` | ours | audit-movers, audit-rep | second one: maps β + ξ or ω·ξ |
| | points alone show nothing of the measure | `points_only` | ours | stage-3-final | relations defined from order and index maps |
| | sums with three moving maps: undecidable along ω | `compile3_iff_nat`, then by hand | Gemini | integrate-gemini-2 | quotes the theorem of Matiyasevich, Robinson, Davis, Putnam |
| | sums with one moving map: decidable along ω | by hand; a bound used in it `oneMover_shrink_bounded_seeds` | ours; the bound in Lean by Gemini | Gemini, compared in integrate-gemini-2; the bound: integrate-gemini-5 | quotes Presburger's theorem |
| 9 | (0,9), (0,10), (0,12), (2,12), (2,16), (2,n*) settled | `exactAt_root_0_9` and others, `GeminiTrackAExactTransfer` | Gemini | integrate-gemini-1 | total F |

## 3. What did not work or was ended

**Stopped by a safeguard** (rows of [`BLOCKED-OPUS56.md`](../../BLOCKED-OPUS56.md)). This says nothing about the mathematics.

| Row | Subject | Since then |
|---|---|---|
| 23 | RCA₀: must the first row of a base begin with 3? | done by Gemini: no |
| 24 | RECOVER, two points | partly done by Gemini |
| 25 | CROSS-ROOT: one rule for blocks at all levels | done by Gemini below φ(ω,φ(ω,0)) |
| 26 | CLOSURE on E: the first limit of walls | done by Gemini, and further up to ε₀·ω^ω |
| 27 | WITNESSES: the smallest case n = 4d | partly done by Gemini; the first case with content is open |
| 28 | Track A: transfer to further pairs | done by Gemini for this way |
| 29 | second reading of the proof on one moving map | done by Gemini |
| 30 | MIXED-MINIMA: carrying a small failure over to the shortest tape | Gemini reports it done; not read by us |
| 31 | RANK: the second tape of a family of width 5 | open |
| 32 | CROSS-ROOT: a program for the step at limit tapes | open |

After rows 31 and 32 the other trials on the same targets were ended by us; two on row 1 were taken up again at 16:22 with the user's permission and finished without a stop. No stop since then.

**Expectations that turned out wrong**
* Names cannot be found from the calls alone, for systems ranked by the same rules: a program must use the shape of the tape (`no_program` [Lean], no second reader). This says nothing against tapes.
* The proof of the settled question on I does not carry over to E (N:closure-e-transfer, no second reader).
* For closed sets with ω·ξ, the closure made with the maps that respect ω·ξ gives no calculus (`no_calculus` [Lean]).
* No proof was found that needs one of the calculi for one measure; the best candidate has a direct proof (`ramsey_ord` [Lean]).

**Computed, not proved**
* Width 5: of 2450 valid tapes with 5 rows, 145 have no rank by any theorem found.
* 42 of 336 tapes with 7 rows lie outside `OrdE`, by the proved test; 23 of them are in the larger class `OrdG` [Lean, no second reader], 19 have no answer.
* The rank of the beginning of a tape does not fix the rank after one more copy (5724 tapes, row 32).

## 4. Numbers

At 21:23, for all agents on this branch. `bash lanes/main/agents-2026-12-23/day-summary/counts.sh` prints them again; it counts up to 22:10 or to the time given.

| Number | Value | Command |
|---|---|---|
| commits | 1191 | `git rev-list --count 1d835ea..e858abb -- .` |
| new Lean files | 1067: 894 `Road*`, 47 `Gemini*`, 124 `Dot*`, 2 others | `git diff --diff-filter=A --no-renames --name-only 1d835ea e858abb -- lean` |
| stops by a safeguard | 10 (rows 23 to 32) | `counts.sh` |
| last full build | 16705 jobs, exit 0, at commit e6750b9 (22:26); 2063 own modules in one import, no name clash, no axiom besides propext, Classical.choice, Quot.sound; unchanged modules came from earlier builds; no kernel replay | `cat lanes/main/agents-2026-12-23/last-build/scratch/{build-tail.txt,All.log,scan.log}` |
| own modules that import together | 2063, with the three usual axioms only | `wc -l lanes/main/agents-2026-12-23/last-build/scratch/own.txt` |

New files are files filed in this time. Many `Dot*` and `Gemini*` files were written earlier and are not all checked; `PROVISIONAL-GEMINI.md` says which. Modules after e6750b9 (`patterns-lean`) are not in the full build.
