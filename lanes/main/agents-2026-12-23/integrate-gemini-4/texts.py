#!/usr/bin/env python3
"""Old and new page texts of integrate-gemini-4.
texts.py          : checks for every item that each old text occurs exactly once (edits of one run applied one after another, nothing written)
texts.py 5 15    : the same for these items only (item = row of BLOCKED-OPUS56; 25 stands for 13 and 25 together)
texts.py --apply 5 : writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
ST, EX = 'lanes/main/cross-root/STATE.md', 'lanes/main/cross-root/EXPOSITION.md'
PG, BL, S3 = 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md', 'lanes/main/stage-3/EXPOSITION.md'
N = 'N:integrate-gemini-4'
PGA = "\n**Closure, rank, witnesses (rows 2 to 6 and 8)"
T = {}
DONE = []  # entered by the main thread
T['5'] = [
(OT, "Where the next wall is, and what happens at later limits, is open.",
     f"The next wall after l′ is l′+ε₀·ω+4. In general the first wall after ε₀·ω^(k+2), for a finite k, is W = ε₀·ω^(k+2)+ε₀·ω+3+k, and after W the walls repeat as from 0; so the step grows by one with each exponent, and walls come arbitrarily close to ε₀·ω^ω (`not_wall_LT_lt_WT`, `wall_WT`, `wall_DT_mul_add_iff`, `closedUnderD_LOmTower`). From ε₀·ω^ω to below ε₀·ω^ω+ε₀·ω+ω there is no wall (`not_wall_LOmTower_lt_add_omega`; all Gemini, checked {N}). Where the next wall after ε₀·ω^ω is, or whether there is one below S_E, is open; that walls come close to S_E is not known."),
(BL, "Walls are known below ε₀·ω³; there the step by ε₀·ω+3 breaks down (`GeminiClosureELimitWalls`, checked and filed, N:integrate-gemini-2) |",
     f"Walls are known below ε₀·ω^ω, with one law for all finite exponents; from ε₀·ω^ω to below ε₀·ω^ω+ε₀·ω+ω there is none (`GeminiClosureEWallTower`, checked and filed, {N}) |"),
(BL, "Open: the next wall after ε₀·ω³, later limits of walls, and with them row 5 |",
     f"Further to ε₀·ω^ω by `GeminiClosureEWallTower` ({N}). Open: whether ε₀·ω^ω+ε₀·ω+ω is guarded, the next wall after ε₀·ω^ω, later limits of walls, and with them row 5 |"),
(PG, "The place of the next wall is a conjecture in the memo; S_E = C_E stays open |",
     f"The conjecture of its memo on the place of the next wall is false (next row but one, `GeminiClosureEWallTower`); S_E = C_E stays open |".replace("next row but one, ", "")),
(PG, PGA, f"| 5, part | `GeminiClosureEWallTower` | the first wall after ε₀·ω^(k+2) is ε₀·ω^(k+2)+ε₀·ω+3+k, for every finite k, with the period of the walls at each level; walls are cofinal below ε₀·ω^ω; from there to below ε₀·ω^ω+ε₀·ω+ω nothing is guarded or a wall. **Checked 24 December, {N}: holds as stated, without hypotheses, filed.** The indices in the header of the file are shifted by one against the theorems. S_E = C_E stays open |\n" + PGA),
]
T['15'] = [
(PG, "**New, 24 December, provisional:** a proof by hand that no tape of the recursive class has a row of 7 entries, and with it the exact bound for one call from L = 22 on. Not read; the Lean draft does not compile and has only a first lemma (N:integrate-gemini-3) |",
     f"**New, 24 December, `GeminiCrossRootThirdCallSevenLean`:** no tape of the recursive class has a row of more than 6 entries, and with it the exact bound for one call from L = 22 on. Checked {N}: holds as stated, without further hypotheses, filed. The earlier proof by hand and its draft are superseded |"),
(BL, "for the exact constant one statement on rows of 7 entries is missing; Gemini has a proof of it by hand, not read (N:integrate-gemini-3) |",
     f"the missing statement on rows of 7 entries is proved by Gemini, and with it L+16 from L = 22 on (`treeIn_le_six`, `third_one_call`, checked and filed, {N}). Open: the exact constant for smaller L from 14 on, and two or more calls |"),
(EX, "at any rank [`class_call`]. For p ≤ 7 the call",
     f"at any rank [`class_call`]. In fact it has at most 2p−3 rows, since no tape of the class has a row of more than 6 entries [`treeIn_le_six`, `narrow_call_all`]; so for L ≥ 22 P has at least (L+16)/3 rows, as in the flat case [`third_one_call`; all three by Gemini, `GeminiCrossRootThirdCallSevenLean`, second reader {N}]. For p ≤ 7 the call"),
('lanes/main/cross-root/README.md', "up to three rows less than in `calls_third`; second reader N:read-third-call). Nothing on other tapes;",
     f"up to three rows less than in `calls_third`; second reader N:read-third-call); from L = 22 on at least (L+16)/3: `GeminiCrossRootThirdCallSevenLean` (`third_one_call`, by Gemini, second reader {N}). Nothing on other tapes;"),
]
T['25'] = [
(OT, "| `OrdC` | **open** (`NamesC`).",
     f"| `NamedC tabTrans`: the same with any epsilon number below φ(ω,φ(ω,0)); φ(ω,x) lists the common fixed points of all φ(n,·), n finite | yes (`names_tabTrans`, Gemini, checked {N}) |\n| `OrdC` | **open** (`NamesC`)."),
(OT, "from φ(ω,0) on and below C, with a side condition (`namesC_of_phiOm_gap`, Gemini, checked N:integrate-gemini-1);",
     f"from φ(ω,φ(ω,0)) on and below C, with a side condition (`namesC_of_phiOmTop_gap`, Gemini, checked {N});"),
(RM, "for the epsilon numbers from φ(ω,0) on and below C (`namesC_of_phiOm_gap`, `namesA_of_phiOm_gap`).",
     f"for the epsilon numbers from φ(ω,φ(ω,0)) on and below C (`namesC_of_phiOmTop_gap`; below that there is one, `tabTrans_spec`, `names_tabTrans`; by Gemini, second reader {N}; for `NamesA` by `namesA_iff_namesC`)."),
(RD, "for the epsilon numbers from φ(ω,0) on and below C (`namesC_of_phiOm_gap`, by Gemini, second reader N:integrate-gemini-1; `namesA_of_phiOm_gap`; for those below φ(ω,0) and from C to H there is one, `tabPhiOm_spec`, by Gemini, same reader)",
     f"for the epsilon numbers from φ(ω,φ(ω,0)) on and below C (`namesC_of_phiOmTop_gap`, by Gemini, second reader {N}; for those below φ(ω,φ(ω,0)) and from C to H there is one, `tabTrans_spec`, by Gemini, same reader)"),
(EX, "For the epsilon numbers from φ(ω,0) on and below C no such program is known in which the ε-jump of the block can be used as well; with one `NamesC` and `NamesA` would hold [`namesC_of_phiOm_gap`, by Gemini, second reader N:integrate-gemini-1; `namesA_of_phiOm_gap`].",
     f"It holds further below φ(ω,φ(ω,0)), where φ(ω,·) lists the common fixed points of all φ(n,·) with n finite [`phiOmTopTab_spec`, by Gemini, second reader {N}]. For the epsilon numbers from φ(ω,φ(ω,0)) on and below C no such program is known in which the ε-jump of the block can be used as well; with one `NamesC` and `NamesA` would hold [`namesC_of_phiOmTop_gap`, by Gemini, same reader; `namesA_iff_namesC`]."),
(ST, "the program is missing for those from φ(ω,0) on and below C (`tabPhiOm_spec`, by Gemini, second reader N:integrate-gemini-1).",
     f"the program is missing for those from φ(ω,φ(ω,0)) on and below C (`tabTrans_spec`, by Gemini, second reader {N})."),
(ST, "in the table (from φ(ω,0) on, N:integrate-gemini-1)", f"in the table (from φ(ω,φ(ω,0)) on, {N})"),
(BL, "open: the epsilon numbers from φ(ω,0) on and below C with the ε-jump in the cone; `NamesC` and `NamesA` are reduced to a computable table for them (`namesC_of_phiOm_gap`, `namesA_of_phiOm_gap`) |",
     f"up to φ(ω,φ(ω,0)) also a computable table (`phiOmTopTab_spec`, Gemini, checked {N}); open: the epsilon numbers from φ(ω,φ(ω,0)) on and below C with the ε-jump in the cone; `NamesC` is reduced to a computable table for them (`namesC_of_phiOmTop_gap`), and with it `NamesA` (`namesA_iff_namesC`) |"),
(BL, "Open: from φ(ω,0) on and below C (`namesC_of_phiOm_gap`); Gemini works on it (`2026-12-24-1532-gemini-cross-root-eps-transfinite`) |",
     f"Then by Gemini also up to φ(ω,φ(ω,0)), with an index rule for φ(ω,·) (`GeminiCrossRootEpsTransfinite`: `emitOm_spec`, `phiOmTopTab_spec`), checked and filed ({N}). Open: from there on and below C (`namesC_of_phiOmTop_gap`); the next goals named in the memo are φ(ω+1,0) and Γ₀ |"),
(PG, "| **yes, holds as stated**, N:integrate-gemini-1; filed; `NamesC` stays open |",
     f"| **yes, holds as stated**, N:integrate-gemini-1; filed; `NamesC` stays open |\n| `EpsTransfinite` (24 December) | the same for all ε_a < φ(ω,φ(ω,0)); `NamesC` from a table on [φ(ω,φ(ω,0)), C) | blocked rows 13, 25 | **yes, holds as stated**, {N}; filed. The claim file aims at Γ₀; this is not reached. `NamesC` stays open |"),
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
