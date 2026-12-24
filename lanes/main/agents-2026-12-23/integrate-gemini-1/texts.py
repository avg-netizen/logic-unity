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
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; ks = [x for x in a if x != '--apply'] or list(T)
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
