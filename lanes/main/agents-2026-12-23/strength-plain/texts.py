#!/usr/bin/env python3
"""Old and new page texts of strength-plain.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
N = 'N:strength-plain'
TX = 'lanes/main/agents-2026-12-23/additive-text/TEXT.md'
PL = "`RoadStrengthPlain`"
U = (f"The bound can be read from plain definitions: {PL} (Bashicu's matrices after Hunter, chains, 1^∞; it imports only `RoadOrderThreePlain` and mathlib; 10 statements, proved together as `Strength.strength` [Lean, {N}]). "
     "There it holds for the order type of the core of Carlson 2009 and of the smaller core by coverings, for all n ≥ 1; for Wilken's form for n = 2, 3; if all finite sets are admitted, for the supremum. "
     "`canonicalCore n true` is the core of Carlson 2009 for every n (`Strength.core_eq`)")
T = {}
T['roadmap'] = [
(RM, "(`type_std_le_of_core_below` [Lean], N:additive-text)). Over all N", f"(`type_std_le_of_core_below` [Lean], N:additive-text), and it is stated from plain definitions in {PL} [Lean, {N}]). Over all N"),
]
T['details'] = [
(RD, "(`type_std_le_of_core_below` [Lean], N:additive-text)). Over all N", f"(`type_std_le_of_core_below` [Lean], N:additive-text)). {U}. Over all N"),
]
T['text'] = [
(TX, "The Lean theorems use only the axioms propext, Classical.choice and Quot.sound.",
     "**To check the statement of Theorem 1, two files are enough:** `RoadStrengthPlain` (matrices, chains, 1^∞, all statements) and sections 1 and 3 of `RoadOrderThreePlain` (the relations, isominimal sets, the core). "
     "They use mathlib only. `Strength.strength` in `RoadStrengthPlainProof` proves all statements there, among them `Bound` (Theorem 1) and `TwoRows` (the matrices with two rows have type 1^∞).\n\n"
     "The Lean theorems use only the axioms propext, Classical.choice and Quot.sound."),
(TX, "is at least as large as the order type of the matrices [Lean].",
     "is at least as large as the order type of the matrices [Lean]. For the definition with closed sets, which is the one above, the order type of the core itself is at least that of the matrices [Lean]."),
]
LOGTEXT = f"""**strength-plain** (25 December 2026, Claude, Opus 5.6) [Lean, `RoadStrengthPlain`, `RoadStrengthPlainMat`, `RoadStrengthPlainProof`]. The lower bound for the core of Rₙ with addition, stated from plain definitions: Hunter's Definition 1.1 for the matrices, Carlson 2009 for the core, Wilken 2021 for 1^∞. Ten statements, one theorem `Strength.strength`, no hypotheses. New are two points: the values of the matrices lie also in the core by coverings, so the bound holds for the order type of this smaller set for every n ≥ 1 (`addVal_mem_cov`); and the core of Carlson 2009 is `canonicalCore n true` for every n (`core_eq`). For Wilken's form of the core the bound is proved for n = 2 and 3; for the core among all finite sets, closed or not, only for the supremum. The differences from the printed definitions are listed in the note."""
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
