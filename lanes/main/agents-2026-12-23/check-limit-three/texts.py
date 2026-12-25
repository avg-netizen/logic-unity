#!/usr/bin/env python3
"""Old and new page texts of check-limit-three (row 35).
texts.py : checks that each old text occurs exactly once (nothing written); --show prints them; --apply writes the pages, for the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
N = 'N:check-limit-three'
RM, RD = 'ROADMAP.md', 'ROADMAP-DETAILS.md'
BL, PG = 'lanes/main/BLOCKED-OPUS56.md', 'lanes/main/PROVISIONAL-GEMINI.md'
PO = 'lanes/main/agents-2026-12-23/pattern-order/NOTE.md'
LAW = "a limit of ≤₃-successors of a point that has a ≤₂-successor need not be a ≤₃-successor of that point"
M = "`rowThree_limit_with_rowThree_succ_false_all` [Lean, by Gemini, second reader " + N + "]"
old = "for N = 3 the same rules leave some pairs undecided whatever the number of points (section 8 there) [hand], so a further rule or another method is needed to make the comparison of values computable."
new = old + f" The first candidate for such a rule is no law: {LAW} ({M}). The comparison itself stays open."
T = [
(RM, old, new), (RD, old, new),
(BL, "| open in both directions, nothing was done before the stop. The question and the pair of patterns that needs it are written down in `agents-2026-12-23/pattern-order/NOTE.md`, section 8 (before the stop). For another model, by the user's decision of 25 December |",
 f"| the question is **answered, no**, by Gemini, for the pure patterns and for those with addition (`GeminiPatOrdLimitThreeAdditive`, checked and filed, {N}). **Still open:** the comparison of patterns of order 3 by rules, and the pair (A, P) of `agents-2026-12-23/pattern-order/NOTE.md`, section 8 (e(A) < e(P) or e(A) = e(P)). Nothing was done by us before the stop; what is left is for another model, by the user's decision of 25 December |"),
(PG, "The way through `Returns` has an open hypothesis (`no_least_of_returns`) |\n",
 "The way through `Returns` has an open hypothesis (`no_least_of_returns`) |\n"
 f"| 35, part | `GeminiPatOrdLimitThreeAdditive` | {LAW}; pure and with addition, for all rows m ≥ 3 in place of 3 and 1 ≤ k ≤ m in place of 2, with a countable example. **Checked 25 December, {N}: holds as stated, without further hypotheses, filed.** Its memo goes further in one sentence: that no sound rule of this kind exists. Shown is only that the law fails at the points themselves. The pair (A, P) and the comparison for order 3 stay open |\n"),
(PO, "Yes gives a new sound rule. No would need a rule that produces P from A. This says nothing on row 33.",
 "Yes gives a new sound rule. No would need a rule that produces P from A. This says nothing on row 33.\n\n"
 f"**Answer (25 December, {N}): no.** There are a < β < γ with β a limit of ≤₃-successors of a, β ≤₃ γ (so β ≤₂ γ), and not a ≤₃ β, in the pure structure and in the one with addition\n({M}). So the relation p₀ ≤₃ p₁ may not be added at the same points as a law. The pair (A, P) is not decided by this: the example is not shown to be the least covering of P,\nand equality is possible, not proved."),
]
if __name__ == '__main__':
    S, bad = {}, 0
    for f, o, n in T:
        s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
        if c != 1: bad += 1; print('BAD', f, c, repr(o[:90]))
        else: S[f] = s.replace(o, n)
        if '--show' in sys.argv: print(f'== {f}\n- {o}\n+ {n}\n')
    print('texts', len(T), 'bad', bad)
    if '--apply' in sys.argv and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
