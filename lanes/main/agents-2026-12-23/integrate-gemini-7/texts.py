#!/usr/bin/env python3
"""Old and new page texts of integrate-gemini-7.
texts.py [key...]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [key...]   : prints old and new texts
texts.py --apply [key...]  : writes the pages. For the main thread only.
Without keys: all keys but those in HOLD. HOLD: texts on the two drafts whose claims are still open; only if these modules are moved into lean/."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
ST, EX = 'lanes/main/cross-root/STATE.md', 'lanes/main/cross-root/EXPOSITION.md'
PG, BL = 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md'
N = 'N:integrate-gemini-7'
C = f'**Checked 24 December, {N}: '
T = {}
HOLD = ['standins', 'eps2']

# ---------- PROVISIONAL-GEMINI ----------
last5 = "The indices in the header of the file are shifted by one against the theorems. S_E = C_E stays open |\n"
T['pg'] = [
(PG, last5, last5 +
 f"| 5, part | `GeminiClosureEOmegaPowOmega`, `GeminiClosureEOmegaAddKTower` (repeats the first one's result in its own namespace) | the first wall after ε₀·ω^ω is ε₀·ω^ω+ε₀·ω+ω+1; after ε₀·ω^(ω+k) it is ε₀·ω^(ω+k)+ε₀·ω+ω+1+k; after ε₀·ω^(ω·2) it is ε₀·ω^(ω·2)+ε₀·ω+ω·2+1; with the period of the walls each time. {C}holds as stated, without hypotheses, filed.** Known up to ε₀·ω^(ω·2+1). The laws for ω·m and beyond are conjectures of the memo. S_E = C_E stays open |\n"
 f"| 2, 8, 27 | `GeminiWitnessForwardFiveD` | the triple does not exist for d = 4 and any n < 32, so (F) holds there (`no_fork_d4_lt_32` without hypotheses, `every_d4_lt_32` under total F); if it exists for (d, 4d), it exists for no (2d, n) with n < 16d. {C}holds as stated, filed.** The first new settled case of (F) by Gemini. For d ≥ 8 the second statement gives nothing yet, since the triple for (4, 16) does not exist; the memo says so |\n"
 f"| 3, part | `GeminiRankWideSideFiveRows` | of the 23 tapes with five rows and width 6 that N:wide-side left, 5 have a rank below the supremum at width 5; 6 more have such a rank if they have one at all; the other 12 are reduced to 9 limit tapes. {C}holds as stated, filed.** \"Resolution of 11\" in the title of the memo is right for the question at hand (no rank above width 5 comes from them); that the 6 have a rank is not shown, and the memo says so. (W) stays open |\n"
 f"| 4, part | `GeminiClosureIBrokenSuitable` | a row of the kind that breaks the closure must be suitable; an exact form of S < K at a limit of cuts by rows that miss an answer; in class I rows that are not suitable and have one high point settle down. {C}holds as stated, filed.** It narrows the cases and excludes none; S = K stays open |\n"
 f"| 7 | `GeminiCrossRootOmegaNonIsolatedGeneral` | the general law fails: for D₃ = (0,1,2,3,4)(2,3,4,5), valid, stable, not isolated, of rank ω^ω, the ω-pointer does not have the rank ω^ω·ω. {C}holds as stated, without hypotheses, filed.** The question of row 7 is answered in the negative. Shown is a lower bound for every rank of the pointer; that it has one is not shown |\n"
 f"| 1, part | `GeminiCrossRootOrdECallOut` | a call leads out of `OrdE`: from `insU` (24 rows) to `insV` (25 rows). {C}holds as stated, without hypotheses, filed.** This is our own candidate and our own plan of proof (N:limit-entries); Gemini cut the kernel check into parts. It needs up to 12.3 GB, so it was checked by Lean alone, not in the official build |\n"
 f"| 13, 25 | `GeminiCrossRootEpsPhiOmegaPlusOne` | a computable table of blocks for all ε_a < φ(ω+1,0); `NamesC` from a table on [φ(ω+1,0), C). {C}holds as stated, filed.** `NamesC` stays open |\n"
 f"| 15 | `GeminiCrossRootThirdCallExact` | the exact bound for one call from L = 14 on, except L = 15; every such call has at most 2p−5 rows. {C}holds as stated, without further hypotheses, filed.** L = 15 only under a condition on the rows. One sentence of its memo is wrong (`Shape.Kd.S` is not the only source of such rows), corrected by the next module |\n"
 f"| 15 | `GeminiCrossRootThirdTwoCalls` | two calls lead from p rows to at most 4p−9 rows of the recursive class, and the factor 4 cannot be improved; so lengths alone do not give the bound for two calls; a tape with 10 rows shows that the shape of the rows alone does not settle L = 15. {C}holds as stated, filed.** `ThirdJoint`, `ThirdAll` and L = 15 stay open |\n"
 f"| 20, 28 | `GeminiTrackAInvObstructions`, `GeminiTrackAInvSeparation` | the word W 66, on which the bridge to (0, 7) rested, is not in `Inv 0`, nor is W 108; so both known bridges are closed; agreement in all tables up to κ₄ does not put a word into `Inv i`. {C}hold as stated, under total F (`Leveled`), filed.** The second memo still calls W 108 a \"positive bridge\"; by the first module its hypothesis is false. `Limit.Exact` and (0, 7) stay open |\n"
 f"| 12, part | `GeminiRecoverMultiPoints` | any finite number of points: two movers show the same patterns if no word sends one point to another, and for every pattern with one word; also for patterns whose points come from one point by words and lie below γ(5). {C}holds as stated, no hypotheses on the movers, filed.** All other patterns on three or more points stay open, and so does n ≥ 6 |\n"
 f"| 11, part | `GeminiMixedSeedPlaces` | places 7 to 10 of a least chart of the seed: upper bounds and conditions in terms of single words; a necessary condition for a least chart by four laws. {C}holds as stated, filed**; part of it under total F and for the greedy chart as given. Nothing is decided |\n"
 f"| 30 | `GeminiSeedTransport` | one word cannot carry a small failure over to 4 and 256. {C}holds as stated, filed; the memo says plainly that the row stays open.** The way through `Returns` has an open hypothesis (`no_least_of_returns`) |\n"),
(PG, "| 12 | `GeminiRecoverStageSix.lean` | RECOVER for unrelated movers, n = 6 (claim `1515-gemini-recover-stage-six`) | 3216 lines, does not compile (more than 100 errors, the first in line 1272: recursion depth) |\n",
     "| 12 | `GeminiRecoverStageSix.lean` | RECOVER for unrelated movers, n = 6 (claim `1515-gemini-recover-stage-six`) | 3216 lines, does not compile (more than 100 errors, the first in line 1272: recursion depth) |\n"
     f"| 1, part | `GeminiCrossRootJumpKnown.lean` | the next epsilon number on names without `NamesC`, and why one step does not lead from one kind of starting tape to the other (claim `2146-gemini-cross-root-jump-known`, given up, with a memo) | 598 lines, does not compile (a timeout and five errors by its own memo); only `am_program_uncond` and two small lemmas are done; a third point is by hand only. {N} |\n"
     f"| 32, part | `GeminiCrossRootOneCopy.lean` | two limit tapes with the same ranks for one and for two copies and different ranks (claim marked done) | does not compile, though its memo says \"Lean-checked\": names that do not exist, then errors in the proofs; the end theorem `refute_one_copy_section3` rests on `sorryAx`. So the conjecture of N:one-copy is **not refuted**. Sound in it are only a small example (`one_copy_section1_finite`), older laws in new words, and side lemmas. {N} |\n"
     f"| 18 | `GeminiCrossRootCovECovAAgree.lean` | `covE` and `covA` differ on two tapes in `OrdA` (claim still open, no memo) | does not compile (32 errors); the end theorem `covE_ne_covA_on_ordA` rests on `sorryAx`. Row 18 stays as it is. {N} |\n"
     f"\nCopies of all unfinished drafts, those of 23 December too, are in `agents-2026-12-23/integrate-gemini-7/not-filed/`.\n"),
]
T['pg-open'] = [
(PG, "## 3. Drafted texts that wait\n",
 f"**Two later files whose claims were still open at 22:56 on 24 December** (not in `lean/`; copies in `agents-2026-12-23/integrate-gemini-7/drafts/`; both build with the three standard axioms, statements compared, {N}): `GeminiCrossRootStandIns19` (14 of the 19 tapes with seven rows that had no answer have the rank of a tape in `OrdE`; memo without the list of axioms), `GeminiCrossRootEpsPhiOmegaTwo` (the table up to φ(ω+1,φ(ω,0)); its claim aims at φ(ω·2,0), which is not reached; no memo).\n\n## 3. Drafted texts that wait\n"),
]

# ---------- OPEN-TARGETS ----------
T['ot'] = [
(OT, "| raised, n = 4d, the triple exists | **first open case of this family**: the comparison at one height",
     f"| raised, d = 4, n < 32 | (F) holds: the triple does not exist (`every_d4_lt_32`, Gemini, checked {N}) |\n| raised, d ≥ 8, n = 4d, the triple exists | **first open case of this family, with d = 4 and n = 32**: the comparison at one height"),
(OT, "but there no tape of the family has a request, so nothing is to be shown; for d ≥ 4 open. For d = 4 the shortcut through the smaller triple 16 ↦ 256 ↦ 65536 is closed, for this one does not exist (`not_triple_16_256_65536`, same); the triple itself is not decided by this |",
     f"but there no tape of the family has a request, so nothing is to be shown; for d = 4 no; for d ≥ 8 open. If it exists for d and 4d, then for 2d there is none with n < 16d (`no_fork_below_eight_of_lower_fork`, Gemini, checked {N}) |"),
(OT, "| raised, 4d < n < 8d, the triple exists |", "| raised, d ≥ 8, 4d < n < 8d, the triple exists |"),
(OT, "From ε₀·ω^ω to below ε₀·ω^ω+ε₀·ω+ω there is no wall (`not_wall_LOmTower_lt_add_omega`; all Gemini, checked N:integrate-gemini-4). Where the next wall after ε₀·ω^ω is, or whether there is one below S_E, is open; that walls come close to S_E is not known.",
     f"From ε₀·ω^ω to below ε₀·ω^ω+ε₀·ω+ω there is no wall (`not_wall_LOmTower_lt_add_omega`; all Gemini, checked N:integrate-gemini-4). The next one is ε₀·ω^ω+ε₀·ω+ω+1; after ε₀·ω^(ω+k) it is ε₀·ω^(ω+k)+ε₀·ω+ω+1+k; after ε₀·ω^(ω·2) it is ε₀·ω^(ω·2)+ε₀·ω+ω·2+1, and after each of them the walls repeat as from 0 (`wall_WOmK`, `not_wall_LOmK_lt_WOmK`, `wall_WOm2`, `wall_DOm2_mul_add_iff`, Gemini, checked {N}). So walls come arbitrarily close to ε₀·ω^(ω·2+1). Further limits are open; that walls come close to S_E is not known."),
(OT, "| `OrdC` | **open** (`NamesC`). It would follow from one computable list of *blocks* (parts of tapes) for the ordinals e = ω^e from φ(ω,φ(ω,0)) on and below C, with a side condition (`namesC_of_phiOmTop_gap`, Gemini, checked N:integrate-gemini-4); the converse is not proved.",
     f"| `NamedC tabOmPlusOne`: the same with any epsilon number below φ(ω+1,0), the first fixed point of x ↦ φ(ω,x) | yes (`names_tabOmPlusOne`, Gemini, checked {N}) |\n| `OrdC` | **open** (`NamesC`). It would follow from one computable list of *blocks* (parts of tapes) for the ordinals e = ω^e from φ(ω+1,0) on and below C, with a side condition (`namesC_of_phiOmPlusOne_gap`, Gemini, checked {N}); the converse is not proved."),
(OT, "For `OrdB` and `OrdE` a test for membership ends on every valid tape with a rank (`ordB_test`, `ordE_test`). These two rows: our own, no second reader yet |",
     f"For `OrdB` and `OrdE` a test for membership ends on every valid tape with a rank (`ordB_test`, `ordE_test`). These two rows: our own, no second reader yet. Calls lead out of `OrdE`: one goes from a tape of it with 24 rows to one outside, with a rank below H (`call_leads_out`, Gemini, checked {N}) |"),
(OT, "| three or more points, for movers not related in this way | **open** |",
     f"| three or more points, for movers not related in this way | the same patterns if no word of the pattern sends one point to another (`fin_invariant_of_no_edge`), and for every pattern with one word (`fin_invariant_singleton`; both Gemini, checked {N}). In general **open**; the same patterns on three points would give the same on two (`two_recover_of_three_recover`) |"),
(OT, "for the two have the same answer (`exactAt_root_0_11_iff_0_7`, Gemini, checked N:integrate-gemini-1) |",
     f"for the two have the same answer (`exactAt_root_0_11_iff_0_7`, Gemini, checked N:integrate-gemini-1). The two words that would have given a yes are excluded (`W66_not_mem_inv_0`, `W108_not_mem_inv_0`, Gemini, checked {N}) |"),
]

# ---------- ROADMAP ----------
T['rm'] = [
(RM, "In the one family that is studied further, the first open case is n = 4d (OPEN-TARGETS, section 2).",
     f"In the one family that is studied further it holds for d = 4 and n < 32 (`every_d4_lt_32`, by Gemini, second reader {N}); the first open cases are d = 4, n = 32 and d = 8 with n = 4d (OPEN-TARGETS, section 2)."),
(RM, "and on `NamedC tabTrans`: products and powers over blocks for all epsilon numbers below φ(ω,φ(ω,0)) (`names_tabTrans`, by Gemini) [Lean, second readers N:read-names, N:integrate-gemini-4].",
     f"and on `NamedC tabOmPlusOne`: products and powers over blocks for all epsilon numbers below φ(ω+1,0) (`names_tabOmPlusOne`, by Gemini) [Lean, second readers N:read-names, {N}]."),
(RM, "a computable table of blocks from φ(ω,φ(ω,0)) on and below C would settle it (`namesC_of_phiOmTop_gap`, by Gemini, same reader).",
     "a computable table of blocks from φ(ω+1,0) on and below C would settle it (`namesC_of_phiOmPlusOne_gap`, by Gemini, same reader)."),
(RM, "On two points they agree for patterns with one word and for patterns in which no word sends one point to the other; the rest is equivalent to equal finite tables for all n, true for n ≤ 5 (`two_recover_iff_from_six`) [Lean, by Gemini, second reader N:integrate-gemini-3].",
     f"On finitely many points they agree for patterns with one word and for patterns in which no word sends one point to another (`fin_invariant_singleton`, `fin_invariant_of_no_edge`) [Lean, by Gemini, second reader {N}]; on two points the rest is equivalent to equal finite tables for all n, true for n ≤ 5 (`two_recover_iff_from_six`) [Lean, by Gemini, second reader N:integrate-gemini-3]."),
(RM, "they are known below ε₀·ω^ω (`GeminiClosureEWallTower`, second reader N:integrate-gemini-4) [Lean].",
     f"they are known below ε₀·ω^(ω·2+1) (`GeminiClosureEOmegaAddKTower`, by Gemini, second reader {N}) [Lean]."),
]

# ---------- ROADMAP-DETAILS ----------
T['rd'] = [
(RD, "The Gemini modules of 23 and 24 December reword and narrow this comparison and settle no further case (the last two read by N:integrate-gemini-3).",
     f"The Gemini modules of 23 and 24 December reword and narrow this comparison and settle no further case (the last two read by N:integrate-gemini-3), but for one: for d = 4 and every n < 32 the triple does not exist (`no_fork_d4_lt_32`, no hypothesis), so under total F every tape of the family with these parameters passes (`every_d4_lt_32`) [Lean, by Gemini, second reader {N}]. The reason: from a triple (2^(q+c), 2^(q+4d), z) with 0 < c ≤ d, d a power of two and 4d | q it follows that z ≥ 2^(q+20d−4c) (`two_step_scale_bound`). So if the triple exists for (d, 4d), it exists for no (2d, n) with n < 16d."),
(RD, "for all epsilon numbers below φ(ω,φ(ω,0)) (`names_tabTrans`, by Gemini, second reader N:integrate-gemini-4). Membership in",
     f"for all epsilon numbers below φ(ω,φ(ω,0)) (`names_tabTrans`, by Gemini, second reader N:integrate-gemini-4), and for `NamedC tabOmPlusOne`, the same below φ(ω+1,0) (`names_tabOmPlusOne`, by Gemini, second reader {N}). Membership in"),
(RD, "and calls lead out of it (`call_out`, `farQ_spec`) [Lean].",
     f"and calls lead out of it (`call_out`, `farQ_spec`) and out of `OrdE` (`call_leads_out`, by Gemini, second reader {N}) [Lean]."),
(RD, "for the epsilon numbers from φ(ω,φ(ω,0)) on and below C (`namesC_of_phiOmTop_gap`, by Gemini, second reader N:integrate-gemini-4; for those below φ(ω,φ(ω,0)) and from C to H there is one, `tabTrans_spec`, by Gemini, same reader)",
     f"for the epsilon numbers from φ(ω+1,0) on and below C (`namesC_of_phiOmPlusOne_gap`, by Gemini, second reader {N}; for those below φ(ω+1,0) and from C to H there is one, `tabOmPlusOne_spec`, by Gemini, same reader)"),
(RD, "but never on its critical names (`two_not_named_witness`).\n",
     "but never on its critical names (`two_not_named_witness`).\n\n"
     f"**Three or more points [Lean, by Gemini, second reader {N}]** (`GeminiRecoverMultiPoints`): any two movers, at any two limit ranks, show the same patterns on any finite set of points if W is finite and no word of W sends a point to a point that the pattern puts before or after it (`fin_invariant_of_no_edge`), and for every W with one word (`fin_invariant_singleton`). A pattern shown by points below γ(5) that all come from one point by words is shown by every other mover (`singleOrbit_invariant_below_gamma_five`). If two movers show the same patterns on three points, then on two (`two_recover_of_three_recover`). Everything else on three or more points is open.\n"),
]

# ---------- BLOCKED ----------
def row(n, old, new): return (BL, old, new)
T['bl'] = [
row(3, "partial results from 5 on, checked (N:check-rank-width); (W) open from width 5 |",
       f"partial results from 5 on, checked (N:check-rank-width); (W) open from width 5. Of the 23 tapes with five rows and width 6 left by N:wide-side, 11 give no rank above width 5, 12 are left, reduced to 9 limit tapes (`GeminiRankWideSideFiveRows`, checked and filed, {N}) |"),
row(4, "(N:integrate-gemini-3): the exact form of a failure also outside class I; no case excluded |",
       f"(N:integrate-gemini-3): the exact form of a failure also outside class I; no case excluded. `GeminiClosureIBrokenSuitable` ({N}): only suitable rows can break the closure; no case excluded |"),
row(5, "from ε₀·ω^ω to below ε₀·ω^ω+ε₀·ω+ω there is none (`GeminiClosureEWallTower`, checked and filed, N:integrate-gemini-4) |",
       f"from ε₀·ω^ω to below ε₀·ω^ω+ε₀·ω+ω there is none (`GeminiClosureEWallTower`, checked and filed, N:integrate-gemini-4). Now known up to ε₀·ω^(ω·2+1) (`GeminiClosureEOmegaAddKTower`, checked and filed, {N}); a law for all limits is open |"),
row(7, "(`GeminiCrossRootOmegaNonIsolated`, checked and filed, N:integrate-gemini-2). The general question is open |",
       f"(`GeminiCrossRootOmegaNonIsolated`, checked and filed, N:integrate-gemini-2). **In general the answer is no:** a body with two rows is a counterexample (`GeminiCrossRootOmegaNonIsolatedGeneral`, checked and filed, {N}). Open: for which bodies the law holds, and the rank of the pointer in the counterexample |"),
row(8, "checked (N:check-witness-forward, N:integrate-gemini-3); no new case settled; (F) open |",
       f"checked (N:check-witness-forward, N:integrate-gemini-3). One new case: d = 4, n < 32 (`GeminiWitnessForwardFiveD`, checked and filed, {N}); (F) open |"),
row(15, "`ThirdJoint` is reduced to tapes that lead to a tape that is not flat; `ThirdJoint` and `ThirdAll` are open.",
        f"`ThirdJoint` is reduced to tapes that lead to a tape that is not flat; `ThirdJoint` and `ThirdAll` are open. For one call the exact bound holds from L = 14 on, except L = 15 (`GeminiCrossRootThirdCallExact`); for two calls lengths alone do not give it (`GeminiCrossRootThirdTwoCalls`; both checked and filed, {N})."),
row(20, "settled for n ≤ 6, n = 8, and (i, 7) with i ≠ 0; what is left stands there, section 3 |",
        f"settled for n ≤ 6, n = 8, and (i, 7) with i ≠ 0; what is left stands there, section 3. The two words that would have settled (0, 7) with yes are excluded (`GeminiTrackAInvObstructions`, checked and filed, {N}) |"),
row(25, "Open: from there on and below C (`namesC_of_phiOmTop_gap`); the next goals named in the memo are φ(ω+1,0) and Γ₀ |",
        f"Then up to φ(ω+1,0) (`GeminiCrossRootEpsPhiOmegaPlusOne`: `phiOmPlusOneTab_spec`), checked and filed ({N}). Open: from there on and below C (`namesC_of_phiOmPlusOne_gap`) |"),
row(26, "Open: whether ε₀·ω^ω+ε₀·ω+ω is guarded, the next wall after ε₀·ω^ω, later limits of walls, and with them row 5 |",
        f"ε₀·ω^ω+ε₀·ω+ω is not guarded, the next point is the next wall, and so on up to ε₀·ω^(ω·2+1) (`GeminiClosureEOmegaPowOmega`, `…OmegaAddKTower`, {N}). Open: later limits of walls, and with them row 5 |"),
row(27, "for d = 4, the smallest case with content (q = 32, n = 16), it is open, only the shortcut through 16 ↦ 256 ↦ 65536 is refuted |",
        f"for d = 4, the smallest case with content (q = 32, n = 16), it does not exist, for no n < 32 (`GeminiWitnessForwardFiveD`, checked and filed, {N}), so (F) holds there. Open: d ≥ 8 |"),
row(30, "| open; nothing written. Where to start: N:seed-criterion",
        f"| open. Gemini: one word cannot carry a small failure over to 4 and 256 (`GeminiSeedTransport`, checked and filed, {N}); other ways are not excluded. Where to start: N:seed-criterion"),
]

# ---------- cross-root pages ----------
T['cr'] = [
(ST, "for `OrdE` this is open: all calls of a block that ends with a self-power or a closing row stay inside (`last_calls`, no second reader yet), and a candidate has 24 rows (`insT_spec`) [Lean].",
     f"out of `OrdE` too: one from a tape with 24 rows (`GeminiCrossRootOrdECallOut.call_leads_out`, by Gemini, second reader {N}), while all calls of a block that ends with a self-power or a closing row stay inside (`last_calls`, no second reader yet) [Lean]."),
(ST, "One computable table of starting tapes for the epsilon numbers in [φ(ω,φ(ω,0)), C) gives `NamesC` and names for `OrdE` (`ordE_of_startTab`, no second reader yet); outside this gap a table is known (`tabTrans_spec`, by Gemini, second reader N:integrate-gemini-4).",
     f"One computable table of starting tapes for the epsilon numbers in [φ(ω,φ(ω,0)), C) gives `NamesC` and names for `OrdE` (`ordE_of_startTab`, no second reader yet); outside this gap a table is known (`tabTrans_spec`, by Gemini, second reader N:integrate-gemini-4). For `NamesC` alone a table of blocks on [φ(ω+1,0), C) is enough (`namesC_of_phiOmPlusOne_gap`, by Gemini, second reader {N})."),
(ST, "`GeminiCrossRootOmegaNonIsolated.omegaPointer_crossing_word_spec` [Lean, by Gemini, second reader N:integrate-gemini-2];",
     f"`GeminiCrossRootOmegaNonIsolated.omegaPointer_crossing_word_spec` [Lean, by Gemini, second reader N:integrate-gemini-2]; not for all: `GeminiCrossRootOmegaNonIsolatedGeneral.not_forall_nonisolated_omegaPointer_mul_omega` [Lean, by Gemini, second reader {N}];"),
(EX, "In fact it has at most 2p−3 rows, since no tape of the class has a row of more than 6 entries [`treeIn_le_six`, `narrow_call_all`]; so for L ≥ 22 P has at least (L+16)/3 rows, as in the flat case [`third_one_call`; all three by Gemini, `GeminiCrossRootThirdCallSevenLean`, second reader N:integrate-gemini-4].",
     f"In fact it has at most 2p−5 rows [`treeIn_call_five`], since no tape of the class has a row of more than 6 entries [`treeIn_le_six`]; so for L ≥ 14, except L = 15, P has at least (L+16)/3 rows, as in the flat case [`third_one_call_ge_14_ne_15`; by Gemini, `GeminiCrossRootThirdCall{{SevenLean,Exact}}`, second readers N:integrate-gemini-4, {N}]. Two such calls lead to at most 4p−9 rows, and the factor 4 is needed [`treeIn_two_calls_four`, `treeIn_two_calls_not_factor_lt_four`, by Gemini, second reader {N}]."),
]

# ---------- HOLD ----------
T['standins'] = [
(OT, "the other 19 have no answer, 18 of them with a row (3,4,5,6,7)/2 |",
     f"of the other 19, 14 have the rank of a tape in `OrdE` (`same_rank_14`, Gemini, checked {N}), without one program for all of them; 5 have no answer |"),
(EX, "With 7 rows this leaves 19 of 336 tapes *(computation)*.",
     f"With 7 rows this leaves 19 of 336 tapes *(computation)*; 14 of them have the rank of a tape in `OrdE` [`same_rank_14`, by Gemini, second reader {N}], 5 have no answer."),
]
T['eps2'] = [  # after ot, rm, rd, bl
(OT, "| `NamedC tabOmPlusOne`: the same with any epsilon number below φ(ω+1,0), the first fixed point of x ↦ φ(ω,x) | yes (`names_tabOmPlusOne`,",
     "| `NamedC tabOmPlusOneTop`: the same with any epsilon number below φ(ω+1,φ(ω,0)); φ(ω+1,x) lists the fixed points of x ↦ φ(ω,x) | yes (`names_tabOmPlusOneTop`,"),
(OT, "from φ(ω+1,0) on and below C, with a side condition (`namesC_of_phiOmPlusOne_gap`,", "from φ(ω+1,φ(ω,0)) on and below C, with a side condition (`namesC_of_phiOmPlusOneTop_gap`,"),
]
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; sh = '--show' in a
    ks = [x for x in a if not x.startswith('--')] or [k for k in T if k not in HOLD]
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
            if sh: print(f'== {k} {f}\n- {o}\n+ {n}\n')
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
