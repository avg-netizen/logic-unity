#!/usr/bin/env python3
"""Old and new page texts of integrate-gemini-1.
texts.py          : checks for every item that each old text occurs exactly once (edits of one run applied one after another, nothing written)
texts.py 25 14    : the same for these items only (item = row of BLOCKED-OPUS56)
texts.py --apply 25 : writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
ST, EX = 'lanes/main/cross-root/STATE.md', 'lanes/main/cross-root/EXPOSITION.md'
PG, BL = 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md'
N = 'N:integrate-gemini-1'
T = {}
DONE = ['25']  # entered by the main thread
T['25'] = [
(OT, "| `NamedC tabW`: more products and powers | yes (`names_tabW`, checked N:eps-table-read) |\n",
     "| `NamedC tabW`: more products and powers | yes (`names_tabW`, checked N:eps-table-read) |\n"
     f"| `NamedC tabPhiOm`, which contains it: products and powers may also use blocks whose rank is any epsilon number below φ(ω,0) | yes (`names_tabPhiOm`, Gemini, checked {N}) |\n"),
(OT, "for the ordinals e = ω^e from ζ_ω on and below C, with a side condition (`namesC_of_zetaOm_gap`, checked N:eps-table-read); the converse is not proved. ζ_ω is the supremum of the first ω fixed points of a ↦ ε_a |",
     f"for the ordinals e = ω^e from φ(ω,0) on and below C, with a side condition (`namesC_of_phiOm_gap`, Gemini, checked {N}); the converse is not proved. φ(ω,0) is the supremum of ε₀, ζ₀, φ(3,0), …, the first fixed points of x ↦ ω^x, x ↦ ε_x, x ↦ ζ_x, … |"),
(RM, "The names now reach `NamedC tabW`: products and powers may also use blocks whose rank is any epsilon number below ζ_ω or from C to H (`tabW_spec`, `names_tabW`). `NamesC`, names for all of `OrdC`, would follow from a computable table of blocks, with the ε-jump in the cone, for the epsilon numbers from ζ_ω on and below C (`namesC_of_zetaOm_gap`) [Lean, partly after a draft by Gemini; N:eps-table, N:eps-low, N:eps-zeta, second reader N:eps-table-read].",
     f"The names now reach `NamedC tabPhiOm`: products and powers may also use blocks whose rank is any epsilon number below φ(ω,0) or from C to H (`tabPhiOm_spec`, `names_tabPhiOm`) [Lean, by Gemini, second reader {N}; it builds on our tables N:eps-table, N:eps-low, N:eps-zeta, second reader N:eps-table-read]. `NamesC`, names for all of `OrdC`, and with it `NamesA`, would follow from a computable table of blocks, with the ε-jump in the cone, for the epsilon numbers from φ(ω,0) on and below C (`namesC_of_phiOm_gap`, `namesA_of_phiOm_gap`)."),
(RD, "which on the way through a table needs a program that lists blocks for all epsilon numbers below H, and which is",
     f"which on the way through a table needs a program that lists blocks, with the ε-jump in the cone, for the epsilon numbers from φ(ω,0) on and below C (`namesC_of_phiOm_gap`, by Gemini, second reader {N}; `namesA_of_phiOm_gap`; for those below φ(ω,0) and from C to H there is one, `tabPhiOm_spec`, by Gemini, same reader), and which is"),
(ST, "the blocks exist (`eps_block_in_cone`), the program is missing for a part of those below C.",
     f"the blocks exist (`eps_block_in_cone`), the program is missing for those from φ(ω,0) on and below C (`tabPhiOm_spec`, by Gemini, second reader {N})."),
(ST, "- the remaining epsilon numbers below C in the table (from ζ_ω on, N:eps-zeta), so ω^x on all names;",
     f"- the remaining epsilon numbers below C in the table (from φ(ω,0) on, {N}), so ω^x on all names;"),
(EX, "The same holds below ζ_ω, the supremum of the first ω fixed points of a ↦ ε_a [`zetaTab_spec`, `zetaOmTab_spec`, second reader N:eps-table-read]. For the epsilon numbers from ζ_ω on and below C no such program is known in which the ε-jump of the block can be used as well; with one `NamesC` would hold [`namesC_of_zetaOm_gap`, second reader N:eps-table-read].",
     f"The same holds below φ(ω,0), the supremum of φ(1,0) = ε₀, φ(2,0) = ζ₀, φ(3,0), …, where φ(n+1,·) lists the fixed points of φ(n,·) [`phiOmTab_spec`, by Gemini, second reader {N}; below ζ_ω before that `zetaTab_spec`, `zetaOmTab_spec`]. For the epsilon numbers from φ(ω,0) on and below C no such program is known in which the ε-jump of the block can be used as well; with one `NamesC` and `NamesA` would hold [`namesC_of_phiOm_gap`, by Gemini, second reader {N}; `namesA_of_phiOm_gap`]."),
(PG, "\n## 2. Need a checker who is not one of ours",
     f"| `EpsLevel` (24 December) | a computable table of blocks for all ε_a < φ(ω,0); `NamesC` from a table on [φ(ω,0), C) | the central CROSS-ROOT row; blocked rows 13, 25 | **yes, holds as stated**, {N}; filed; `NamesC` stays open |\n"
     "\n## 2. Need a checker who is not one of ours"),
(BL, "open: the epsilon numbers from ζ_ω on and below C with the ε-jump in the cone; `NamesC` is reduced to a computable table for them (`namesC_of_zetaOm_gap`) |",
     f"up to φ(ω,0) also a computable table (`phiOmTab_spec`, Gemini, checked {N}); open: the epsilon numbers from φ(ω,0) on and below C with the ε-jump in the cone; `NamesC` and `NamesA` are reduced to a computable table for them (`namesC_of_phiOm_gap`, `namesA_of_phiOm_gap`) |"),
(BL, "the notice gave no category | open; nothing written. Where to start: the table below ζ_ω (`zetaTab_spec`, `zetaOmTab_spec`), the step from ζ_x to ζ_(x+1) (`zeta_step`), `NamesC` reduced to the epsilon numbers from ζ_ω on and below C (`namesC_of_zetaOm_gap`); `agents-2026-12-23/eps-zeta/NOTE.md`, last section |",
     f"the notice gave no category | done by Gemini for all finite levels, so for all epsilon numbers below φ(ω,0): index rule and step from level to level (`GeminiCrossRootEpsLevel`: `emitK_spec`, `phiOmTab_spec`), checked and filed ({N}). Open: from φ(ω,0) on and below C (`namesC_of_phiOm_gap`); Gemini works on it (`2026-12-24-1532-gemini-cross-root-eps-transfinite`) |"),
]
WB, MX, TA = 'lanes/main/weak-base/EXPOSITION.md', 'lanes/main/mixed/EXPOSITION.md', 'lanes/main/track-a/EXPOSITION.md'
PGA = "\n**Closure, rank, witnesses (rows 2 to 6 and 8)"
T['23'] = [
(RM, "also over every base step whose first row begins with 3 and whose number of rows is constant and not 0 (`kt_stpWO_prv`) [Lean, second reader N:audit-combined-20].",
     f"also over every base step whose number of rows is constant and not 0 (`kt_stp0WO_prv`) [Lean, by Gemini, second reader {N}; before that for a first row that begins with 3, `kt_stpWO_prv`, second reader N:audit-combined-20]."),
(RM, "base steps of Mixed tapes, whether the condition on the first row is needed, 23.",
     "base steps of Mixed tapes, whether the condition on the first row is needed, 23 (answered: no)."),
(RD, "- *Open:* whether the condition \"the first row begins with 3\" is needed. No counterexample among small tapes: over any base with a constant number m ≤ 20 of rows, without a condition on the rows, different readings give different tapes up to 46 + 2m rows after the stem [computed; N:base-three-search].",
     f"- *The condition \"the first row begins with 3\" is not needed.* Over every base step whose number of rows is constant and not 0 there is unique reading (`AnyStep.unique_reading`), the tapes are a set and a linear order (`tp_set`, `tp_Lin`), a well-order with KT(Σ) (`tp_WO`), order and covering do not depend on the step (`change`, `Cvb.cvr_change`), and all nine sentences with T as a set variable are derived in RCA₀, the well-order and the good pairs from KT(Σ) (`stp0Uni_prv`, `kt_stp0WO_prv`, `kt_stp0Good_prv` and six more). On ℕ: `emitTape B` for every B ≠ [] (`emit_can0`) [Lean, by Gemini, `GeminiWeakBaseAnyStepCover`, second reader {N}]. Not treated: a number of rows that changes with the place."),
(WB, "Two conditions: their number is the same for all j and not 0, and the first row begins with 3. Whether the second condition is needed is open. A search over all bases with a constant number m ≤ 20 of rows T(j), without this condition, found no tape that can be read in two ways, among the tapes with at most 46 + 2m rows after the three with which every tape begins *(computation, `base-three-search`)*.",
     f"Two conditions: their number is the same for all j and not 0, and the first row begins with 3. The second condition is not needed: everything that the table says about every base of the model holds without it, also as sentences [`AnyStep.unique_reading`, `AnyStep.tp_WO`, `AnyStep.Cvb.cvr_good`; `Uni.kt_stp0WO_prv`, `Uni.kt_stp0Good_prv` and seven more; by Gemini, read by `integrate-gemini-1`]. Whether the number of rows may change with j was not looked at."),
(MX, "The two conditions on a base are that the number of its rows is constant and not 0, and that its first row begins with 3; every base of the library has both.",
     f"The two conditions on a base are that the number of its rows is constant and not 0, and that its first row begins with 3; every base of the library has both. The second one is not needed [`AnyStep.unique_reading`, `Uni.kt_stp0WO_prv`, by Gemini, read by `integrate-gemini-1`]."),
(PG, PGA, f"| 23 | `GeminiWeakBaseAnyStepCover` (contains `GeminiWeakBaseAnyStep` word for word) | \"the first row begins with 3\" is not needed. **Checked 24 December, {N}: holds as stated, filed.** The memo leaves out that the well-order needs KT(Σ); the Lean statement has it as a hypothesis |\n" + PGA),
(BL, "| open; nothing done. The covering statements over every base step (second half of the same target) were not started, and were not stopped themselves |",
     f"| **done** by Gemini: the condition is not needed, for unique reading, order, covering and the nine sentences (`GeminiWeakBaseAnyStepCover`), checked and filed ({N}). A constant number of rows, not 0, is still assumed |"),
]
T['14'] = [
(EX, "A Lean program that decides it, for all tapes, is by Gemini [`GeminiCrossRootRestDecide3.decRestK`; statement read by N:rest-computable]; it could not be run in a test, and that it is computable in the sense of mathlib is not proved. One tape with 18 rows is in it [`innT_rest`]. Statement: `RestDecided`, for valid tapes with a rank.",
     f"It is computable in the sense of mathlib, for all tapes [`GeminiCrossRootRestDecided.restK_computable`, `restDecided`, by Gemini, second reader {N}]; so the statement `RestDecided` is proved. There is also a Lean program that decides it [`GeminiCrossRootRestDecide3.decRestK`, by Gemini; statement read by N:rest-computable]; it could not be run in a test. One tape with 18 rows is in the class [`innT_rest`]. No bound for the running time is known."),
(ST, "decided by a Lean program of Gemini (`decRestK`, statement read by N:rest-computable), not proved `Computable`.",
     f"decided, for all tapes, by a function that is `Computable` (`GeminiCrossRootRestDecided.restK_computable`, by Gemini, second reader {N}); so membership in `OrdR` has a partial recursive test that halts on valid tapes with a rank (`ordR_test`, same module)."),
(ST, "- names over unrelated bases;\n- `RestK`;\n", "- names over unrelated bases;\n"),
(RD, " limit rows over chain bases (`RestK`: compared; decided by a Lean program of Gemini, `decRestK`, statement read by N:rest-computable; `Computable` not proved);", ""),
(PG, "`RestDecided` asks for `Computable`: not proved; a draft that does not build is kept. It gives nothing for the names targets |",
     f"`RestDecided` asks for `Computable`: proved in `GeminiCrossRootRestDecided` (24 December), literally the open statement and for all tapes, **checked, holds, filed ({N})**. It gives nothing for the names targets |"),
(BL, "`RestDecided` asks for `Computable`: open, a draft of Gemini that does not build is kept; gives nothing for the names targets |",
     f"**done** by Gemini also as `Computable`: `RestDecided` is proved (`GeminiCrossRootRestDecided.restDecided`), checked and filed ({N}); gives nothing for the names targets |"),
]
T['26'] = [
(OT, "what is open is the step at a limit of walls (`wall_succ`, `gap_stuck`, our own, checked N:read-walls).",
     f"what is open is the step at a limit of walls (`wall_succ`, `gap_stuck`, our own, checked N:read-walls). For the first such limit, l = (ε₀·ω+3)·ω, it is known: l is no wall, the next wall is l+ε₀·ω+3, and after it the walls repeat as from 0 (`not_wall_l`, `next_wall_eq_l_add_D`, `wall_l_add_D_add`, Gemini, checked {N}); for limits of walls in general it is open."),
(PG, PGA, f"| 26 | `GeminiClosureEFirstLimit` | at the first limit of walls, l = (ε₀·ω+3)·ω: l is no wall and not guarded; the next guarded point is l+ε₀·ω+3, and it is a wall. **Checked 24 December, {N}: holds as stated, without hypotheses, filed.** It answers row 26, not S_E = C_E |\n" + PGA),
(BL, "| open; nothing written. Where to start: `RoadClosureEWalls` (`wall_or_moved`, `gap_stuck`), N:closure-e-walls, N:read-walls; at a limit l of walls, l is a wall exactly if it is guarded |",
     f"| **done** by Gemini for this one point: l is not guarded, the next guarded point is l+ε₀·ω+3, no row with a higher roof moves an entry up to it, so it is a wall (`GeminiClosureEFirstLimit`), checked and filed ({N}). Open: other limits of walls, and with them row 5 |"),
]
T['28'] = [
(OT, "If u₀(7) = u₁(7), the answer to the whole question is no; if they differ, only this pair is settled |",
     f"If u₀(7) = u₁(7), the answer to the whole question is no; if they differ, only this pair and (0, 11) are settled, for the two have the same answer (`exactAt_root_0_11_iff_0_7`, Gemini, checked {N}) |\n"
     f"| (0, 9), (0, 10), (0, 12), (2, 12), (2, 16), and (2, n*) for one n* with 16 < n* < κ₄ | yes (`GeminiTrackAExactTransfer`, Gemini, checked {N}) |"),
(OT, "κ₄ ≥ 256 | open, except pairs that may follow from settled ones by transfer |",
     f"κ₄ ≥ 256 | all others open. The transfer by words uᵢ·c gives no n from 13 on for i = 0 and none from 8 on for i = 1 (`no_rangeU_0_transfer_above_12`, `no_rangeU_1_transfer_above_7`, Gemini, checked {N}); other ways are not excluded, and for i = 2 there is no such statement |"),
(RD, "Below κ₄ ≥ 256 the pair (0, 7) and all pairs (i, n) with i ≤ 2 and n ≥ 9 are left, except those that the transfer lemmas may give;",
     f"By transfer it also holds at (0, 9), (0, 10), (0, 12), (2, 12), (2, 16) and at (2, n*) for one n* with 16 < n* < κ₄, and (0, 11) has the same answer as (0, 7) (`GeminiTrackAExactTransfer` [Lean, under total F], second reader {N}); the transfer by words uᵢ·c gives nothing more below κ₄ for i = 0 and nothing from 8 on for i = 1. Below κ₄ ≥ 256 the pair (0, 7) and all other pairs (i, n) with i ≤ 2 and n ≥ 9 are left;"),
(TA, "and for n = 7 at every i except 0 [`counterexample_lower_bound`].",
     f"and for n = 7 at every i except 0 [`counterexample_lower_bound`]; further for i = 0 at n = 9, 10, 12 and for i = 2 at n = 12, 16 and one more n below κ₄ [`GeminiTrackAExactTransfer`, by Gemini, under total F, second reader {N}]."),
(PG, PGA, f"| 28 | `GeminiTrackAExactTransfer` | (0, 9), (0, 10), (0, 12), (2, 12), (2, 16), (2, n*) settled; (0, 11) as (0, 7); limits of the transfer by uᵢ·c for i = 0, 1. **Checked 24 December, {N}: holds as stated, under total F (`Leveled`), filed.** `Limit.Exact` stays open |\n" + PGA),
(BL, "| open. State: programs and logs in `agents-2026-12-23/exact-transfer/scratch` (10e1161). By computation only, not checked by anyone: with Gemini's `care_uWord_app` the pairs (0,9), (0,10), (0,12), (2,12) from the point 3 and (2,16) from the point 2; for i = 1 none seen. No note, no Lean |",
     f"| **done** by Gemini for the transfer by words uᵢ·c with i = 0, 1 (`GeminiTrackAExactTransfer`, under total F), checked and filed ({N}): (0,9), (0,10), (0,12), and at i = 2 (2,12), (2,16) and one more pair; (0,11) has the answer of (0,7); nothing further by this way for i = 0, nothing at all from 8 on for i = 1. Open: how far it goes for i = 2; row 20 |"),
]
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; ks = [x for x in a if x != '--apply'] or [k for k in T if k not in DONE]
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
