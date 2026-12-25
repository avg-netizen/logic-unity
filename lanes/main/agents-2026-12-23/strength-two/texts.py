#!/usr/bin/env python3
"""Old and new page texts of strength-two.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
TX, RD = 'lanes/main/agents-2026-12-23/patterns-text/TEXT.md', 'ROADMAP-DETAILS.md'
N = 'N:strength-two'
T = {}
T['details'] = [
(RD, "With steps 2 to 4 the two-row matrices have the same order type, although some value is missed (`gap_two`).",
     f"The standard two-row matrices have the same order type (`RoadTwo.type_two` [Lean, {N}]; known, P進大好きbot 2018, Naruyoko 2022), although some value is missed (`gap_two`)."),
(RD, "for N = 3 the case k = 1 is κ₂ + 1 (`num_seed`), the cases k ≥ 2 are open.",
     f"for N = 3 the case k = 1 is κ₂ + 1 (`num_seed`) and holds (`RoadTwo.first_case_true` [Lean, {N}]), the cases k ≥ 2 are open."),
]
T['text'] = [
(TX, "For N = 2 the types are equal by citation (section 5).", "For N = 2 the types are equal [Lean] (section 5)."),
(TX, "With steps 2 to 4, κ₂ is also the order type of the standard matrices with two rows, although these miss some values (section 4).",
     "κ₂ is also the order type of the standard matrices with two rows [Lean], although these miss some values (section 4). That these matrices have the "
     "type of Buchholz's terms below D₀D_ω0 was known (P進大好きbot 2018, Naruyoko 2022, formalized by koteitan); our proof goes another way, by a "
     "translation for each bound on the subscripts."),
(TX, "| κ₂ = 1^∞ | `HeightChainUpper.answer` | Lean, older modules |",
     "| κ₂ = 1^∞ | `HeightChainUpper.answer` | Lean, older modules |\n"
     "| Type for two rows = κ₂ | `RoadTwo.type_two` | Lean |\n"
     "| κ₂ + 1 is less than the type for three rows | `RoadTwo.first_case_true` | Lean |"),
]
LOGTEXT = f"""**strength-two** (25 December 2026, Claude, Opus 5.6; lane C) [Lean, no hypotheses, no second reader yet]. The standard two-row matrices have type κ₂ = 1^∞ (`RoadTwo.type_two`, `type_two_oneInf`); before, one half was cited. The theorem is known (P進大好きbot 2018, Naruyoko 2022, koteitan/pss-proof); their proofs were not opened. Way: for each n, Buchholz's terms with subscripts at most n go to matrices, D_v b as a path with labels v, …, n followed by b. This keeps the order (`cmp`), normal terms give lists with a property `OK` (`ok_encT`), and such a list below a standard matrix is standard (`std_of_ok`). So κ₂ + 1 < τ₃ (`first_case_true`): the criterion of strength-three holds for N = 3, k = 1 without a citation; k ≥ 2 stays open. Core(R₁⁺) has this type iff Core(R₁⁺) ≤ κ₂ (`core_iff`); that half stays cited (Carlson 2001, Wilken 2007). [{N}]"""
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
