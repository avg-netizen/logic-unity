#!/usr/bin/env python3
"""Old and new page texts of walls3-law.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
N = 'N:walls3-law'
T = {}
T['targets'] = [
(OT, "settled with all others by `walls3`; no explicit law for them (`converse_three_iff_phi` had reduced the question to them, N:integrate-dot-walls3) |",
     f"settled with all others by `walls3` (`converse_three_iff_phi` had reduced the question to them, N:integrate-dot-walls3); an explicit law holds for them too, except at the strongly critical numbers φ_i(0) = i (`RoadWalls3Law.law_phi` [Lean, {N}]) |"),
(OT, "Not settled by this: an explicit law for the walls of all levels (conjecture: N:integrate-dot-walls3, section 3), a description of R₃ up to its core, and any program that compares patterns of order 3.",
     f"**The law for the walls of order 3** [Lean, no hypotheses, {N}]. Let i = φ_ζ(x) be the number of a wall w(i), with 0 < ζ < i and x < i, and L the least point that is ≤₁ w(i). Then w(i) = L·ω^ζ + L·ζ + w(e) + w(d), where e and d are the last exponents in the Cantor normal forms of ζ and x, 0 for ζ = 0 or x = 0 (`law_phi`). Between two strongly critical numbers g < g′ the point L is w(g)·i for every epsilon number i (`kappa_between`), so the walls there are explicit, given w(g) (`law_between`). Below Γ₀ nothing is open (`law_explicit`).\n\nNot settled by this: the walls whose numbers are strongly critical, above C (only w(i) ≥ L·ω^i, `critical_lower`); a description of R₃ up to its core; and any program that compares patterns of order 3."),
]
T['roadmap'] = [(RM,
 "Explicit laws for the walls exist below the first place above E in the range of φ_(ω·2), the Veblen function of index ω·2 (N:integrate-dot-walls3); that all walls are values does not depend on them.",
 f"One explicit law gives every wall w(i) of order 3 whose number i is not strongly critical (φ_i(0) ≠ i) from the least point ≤₁ w(i) and from walls with smaller numbers (`RoadWalls3Law.law_phi`, `cases_all` [Lean, {N}]); between two strongly critical numbers g < g′ this point is explicit too, given w(g) (`kappa_between`). At strongly critical numbers above C there is only a lower bound. That all walls are values does not depend on this.")]
T['details'] = [
(RD, "- *Next statement.* One law for all φ_ζ with ζ < i; a conjecture stands in N:integrate-dot-walls3, section 3. It would move the first open case to the numbers i with φ_i(0) = i. It does not settle the question: the numbers of walls go on at least to κ₃.",
     f"- *One law for all levels, order 3* [Lean, no hypotheses, {N}]. If i = φ_ζ(x) with 0 < ζ < i and x < i, then w(i) = L·ω^ζ + L·ζ + w(e) + w(d), with e and d the last exponents in the Cantor normal forms of ζ and x, 0 for ζ = 0 or x = 0 (`law_phi`). Every i is 0, a sum γ + ω^α with α < i, of this form, or strongly critical, φ_i(0) = i (`cases_all`). The proper ≤₂-successors of Q = L·ω^ζ are the points Q + L·ξ, 0 < ξ ≤ ζ (`targets`). If no strongly critical number lies in (g, i) and i is an epsilon number, then L = w(ω^g)·i (`kappa_between`). So the walls are fixed by those with strongly critical numbers. Below Γ₀ all is explicit, with L = i for epsilon numbers i (`law_explicit`); for i < C the same law holds for the values of order 2 (`law_two`); w(C) = T, so from C to the next strongly critical number L = T·i. Open: the walls with strongly critical numbers above C; proved is w(i) ≥ L·ω^i (`critical_lower`)."),
(RD, "- *Size.* This is a small part: E is the next epsilon number after C, and the walls go on at least to κ₃. The laws hold for all orders from 2 on, up to the range of φ_(ω·2). A proof that does not climb from level to level is missing.",
     "- *Size.* This is a small part: E is the next epsilon number after C, and the walls go on at least to κ₃. Dot's laws hold for all orders from 2 on, up to the range of φ_(ω·2), if all earlier walls are values; the law for all levels is proved for order 3."),
(RD, "`HardWallConverseN 3` stays open. Below T·E·ω the pure order R₃ is described:",
     "`HardWallConverseN 3` is proved (`walls3`, N:walls3-cover-row). Below T·E·ω the pure order R₃ is described:"),
(RD, " The converse is left exactly for the walls whose place in the list is above E and in the range of φ_(ω·2), the Veblen function of index ω·2 (`converse_three_iff_phi` [Lean, from Dot's laws, statements compared, N:integrate-dot-walls3]).", ""),
]
LOGTEXT = f"""**walls3-law** (25 December 2026, Claude, Opus 5.6; lane A) [Lean, no hypotheses; `RoadWalls3LawBase`, `…LawReach`, `RoadWalls3Law`, `…LawBelow`, `…LawGap`]. Lane F's conjecture on the walls of pure order 3 is proved for every wall whose number i has a Veblen level below i: for i = φ_ζ(x), 0 < ζ < i, x < i, and L the least point ≤₁ w(i): w(i) = L·ω^ζ + L·ζ + w(e) + w(d), with e and d the last exponents of ζ and x (`law_phi`). It replaces the ladder of Dot's laws for order 3 (levels up to ω + r). Between two strongly critical numbers g < g′, L = w(g)·i for epsilon numbers i (`kappa_between`), so the walls are fixed by those with strongly critical numbers; below Γ₀ all is explicit; below C the law holds for order 2 as well. The upper bound needs no induction on the top point: the least image of a finite set is a value, thus a wall w(j), and for j < i it could be shifted down. No law: the walls with strongly critical numbers (φ_i(0) = i); there only w(i) ≥ L·ω^i. No bound for κ₃ follows. Orders n ≥ 4 were not touched."""
if __name__ == '__main__':
    a = sys.argv[1:]; ap, sh = '--apply' in a, '--show' in a; ks = [x for x in a if not x.startswith('--')] or list(T)
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
            if sh: print(f'--- {k} {f}\n- {o}\n+ {n}\n')
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
