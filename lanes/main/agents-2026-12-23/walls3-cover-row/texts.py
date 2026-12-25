#!/usr/bin/env python3
"""Old and new page texts of walls3-cover-row.
texts.py [key...] : check that each old text occurs exactly once; --show prints them; --apply writes the pages (main thread only)."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
BL, PO = 'lanes/main/BLOCKED-OPUS56.md', 'lanes/main/agents-2026-12-23/pattern-order/NOTE.md'
FR, DW = 'lanes/main/agents-2026-12-23/first-roof/NOTE.md', 'lanes/main/agents-2026-12-23/integrate-dot-walls3/NOTE.md'
N = 'N:walls3-cover-row'
def line(f, pre):
    "the whole line that begins with pre"
    l = [x for x in (R/f).read_text().split('\n') if x.startswith(pre)]
    return l[0] if len(l) == 1 else f'<<{len(l)} lines begin with {pre}>>'
T = {}
S = "`HardWallConverseN 3` holds: every hard wall of order 3 below the core is the value of a pattern (`RoadWalls3CoverExact.walls3` [Lean, no hypotheses], " + N + ")"
T['ot'] = [
(OT, line(OT, '| 10. WALLS3 |'), "| 10. WALLS3 | settled 25 December: every hard wall of order 3 is the value of a pattern. Order n ≥ 4 open | – |"),
(OT, "Every value is a hard wall. Is every hard wall below the core a value? Lean: `HardWallConverseN 3`. For orders 1 and 2 the answer is yes (`hardWallConverseN_one`, `hardWallConverseN_two`). Reopened by the user on 25 December.",
 f"Every value is a hard wall. Is every hard wall below the core a value? Lean: `HardWallConverseN 3`. For orders 1 and 2 the answer is yes (`hardWallConverseN_one`, `hardWallConverseN_two`). Reopened by the user on 25 December.\n\n**Answer: yes** (`RoadWalls3CoverExact.walls3`, without hypotheses, {N}). The reason is a statement on finite sets of ordinals: a covering of such a set that cannot be made smaller at any point adds no relation (`minimal_exact`). It uses no description of R₃ and no numbering of the walls. The table shows what was known before; its laws stay correct and describe the walls explicitly. Open is the same question for orders n ≥ 4 (`HardWallConverseN n`), {N}, section 4."),
(OT, "| walls whose number is above E and in the range of φ_(ω·2) | **open; this is the whole question** (`converse_three_iff_phi`, N:integrate-dot-walls3) |",
 f"| walls whose number is above E and in the range of φ_(ω·2) | settled with all others by `walls3`; no explicit law for them (`converse_three_iff_phi` had reduced the question to them, N:integrate-dot-walls3) |"),
(OT, line(OT, 'One more level is of little use.'),
 f"Not settled by this: an explicit law for the walls of all levels (conjecture: N:integrate-dot-walls3, section 3), a description of R₃ up to its core, and any program that compares patterns of order 3."),
(OT, "**Read first.** N:integrate-dot-walls3, sections 2 to 4;", f"**Read first.** {N}, section 2, the proof; N:integrate-dot-walls3, sections 2 to 4;"),
]
T['rm'] = [
(RM, "WALLS3 is reopened (user, 2026-12-25).", f"WALLS3 is settled (2026-12-25): {S}."),
(RM, "`HardWallConverseN 3` stays open. Below T·E·ω", "For orders n ≥ 4 the same question is open. Below T·E·ω"),
(RM, "The converse is left exactly for the walls whose place in the list is above E and in the range of φ_(ω·2), the Veblen function of index ω·2 (`converse_three_iff_phi` [Lean, from Dot's laws, statements compared, N:integrate-dot-walls3]); what is known of the first one: OPEN-TARGETS, section 10.",
 "Explicit laws for the walls exist below the first place above E in the range of φ_(ω·2), the Veblen function of index ω·2 (N:integrate-dot-walls3); that all walls are values does not depend on them."),
(RM, "a moving consumer; WALLS3 is reopened (2026-12-25) |", "a moving consumer; WALLS3 is settled (2026-12-25) |"),
(RM, "WALLS3 parked (2026-12-18), reopened (2026-12-25);", f"WALLS3 parked (2026-12-18), reopened and settled (2026-12-25, {N});"),
(RM, "(WALLS3: a description of pure R₃ on `[T·ω^ω, coreBoundN 3)`; there is one now below T·E·ω, not up to `coreBoundN 3`, N:integrate-dot-2-walls)", "(a description of pure R₃ is known below T·E·ω, not up to `coreBoundN 3`, N:integrate-dot-2-walls; WALLS3 did not need it)"),
]
T['rd'] = [
(RD, "WALLS3 is reopened (user, 2026-12-25).", f"WALLS3 is settled (2026-12-25): {S}."),
(RD, "*WALLS3, state of 25 December.* A hard wall", f"*WALLS3, settled 25 December.* {S}. The proof: below every covering of a finite set of ordinals there is a minimal one, and in pure R₃ a minimal covering adds no relation (`minimal_exact`). If it added a ≤₃ b, one statement with three blocks of quantifiers would be carried along this new relation and give a smaller covering. No description of R₃ is used. For n ≥ 4 the question is open ({N}, section 4). What follows is the state before, on the explicit form of the walls; its theorems stay correct. A hard wall"),
(RD, "- *What is left.* For every n ≥ 2 a least hard wall", "- *What the laws had left.* For every n ≥ 2 a least hard wall"),
(RD, "So `HardWallConverseN 3` holds if and only if the walls whose numbers are above E and in this range are values (`converse_three_iff_phi`).",
 "So `HardWallConverseN 3` was reduced to the walls whose numbers are above E and in this range (`converse_three_iff_phi`); for n = 3 all this is now covered by `walls3`, for n ≥ 4 it is what is known."),
(RD, "*Gate:* a moving consumer, or WALLS3, reopened 2026-12-25", "*Gate:* a moving consumer (WALLS3 is settled, 2026-12-25)"),
(RD, "WALLS3 parked (2026-12-18), reopened (2026-12-25);", f"WALLS3 parked (2026-12-18), reopened and settled (2026-12-25, {N});"),
(RD, "(WALLS3: a description of pure R₃ on `[T·ω^ω, coreBoundN 3)`; there is one now below T·E·ω, not up to `coreBoundN 3`, N:integrate-dot-2-walls)", "(a description of pure R₃ is known below T·E·ω, not up to `coreBoundN 3`, N:integrate-dot-2-walls; WALLS3 did not need it)"),
(RD, "[Lean, by Gemini, statements compared, N:integrate-gemini-9; one step by hand, sections 6.2 and 9 there])", f"[Lean, by Gemini, statements compared, N:integrate-gemini-9]; for derivations by D, W, R, T, T⁺ in any order: `RoadPatOrdNotCN.not_CN` [Lean, {N}])"),
]
T['bl'] = [
(BL, "**C_N is false for every N ≥ 3** (`GeminiPatOrdRefuteAllCN`, checked and filed, N:integrate-gemini-9)", f"**C_N is false for every N ≥ 3** (`GeminiPatOrdRefuteAllCN`, checked and filed, N:integrate-gemini-9; with derivations in any order `RoadPatOrdNotCN.not_CN`, {N})"),
]
T['po'] = [
(PO, line(PO, '- **By hand:** the Lean theorems speak of stages'), f"- **Derivations in any order:** the theorems above speak of stages by R and T⁺ and one covering at the end. That D and W can be done last (6.2(a)) is now in Lean, with the rules as in section 1 and closure under the laws (`RoadPatOrdNotCN.derives_iff_covered`), and with it the full statement that C_N is false for N ≥ 3 (`not_CN`; {N})."),
(PO, "## 5. What this gives for `HardWallConverseN 3`\n\nNothing directly.", f"## 5. What this gives for `HardWallConverseN 3`\n\n(`HardWallConverseN 3` is proved since 25 December, without these rules: {N}.) Nothing directly."),
]
T['fr'] = [
(FR, line(FR, '1. **`HardWallConverseN 3` is open.**'), f"1. `HardWallConverseN 3` was open when this was written; it is proved since the afternoon of 25 December by another way ({N}). For n ≥ 4 the law of section 3 is still of use."),
]
# the keys above are applied (main thread, 25 December); only the new ones are checked by default
DONE = set(T)
P = "for every n ≥ 3 the rows one to three are exact (`minimal_exact_three`), and the first new relation of any row k needs a crossing: a < b < y with a ≤ₖ₋₁ b, b ≤ₛ y but not ≤ₛ₊₁, a ≤ₛ₊₂ y, 1 ≤ s ≤ k − 2 (`RoadRowCrossing.crossing_row`) [Lean]"
T['n4ot'] = [(OT, "Open is the same question for orders n ≥ 4 (`HardWallConverseN n`), N:walls3-cover-row, section 4.", f"Open is the same question for orders n ≥ 4 (`HardWallConverseN n`): {P}; missing is that such a crossing does not occur for k ≥ 4 ({N}, section 4).")]
T['n4rd'] = [(RD, "For n ≥ 4 the question is open (N:walls3-cover-row, section 4).", f"For n ≥ 4 the question is open; {P}; missing is that such a crossing does not occur for k ≥ 4 ({N}, section 4).")]
T['n4rm'] = [(RM, "For orders n ≥ 4 the same question is open.", f"For orders n ≥ 4 the same question is open; the rows one to three are exact there too (`minimal_exact_three` [Lean], {N}).")]
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; sh = '--show' in a
    ks = [x for x in a if not x.startswith('--')] or [k for k in T if k not in DONE]
    W, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = W.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:140]))
            else: W[f] = s.replace(o, n)
            if sh: print(f'== {k} {f}\n- {o}\n+ {n}\n')
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in W.items(): (R/f).write_text(s)
        print('written', *W)
