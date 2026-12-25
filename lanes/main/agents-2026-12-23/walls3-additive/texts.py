#!/usr/bin/env python3
"""Old and new page texts of walls3-additive.
texts.py [key...] : check that each old text occurs exactly once; --show prints them; --apply writes the pages (main thread only)."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
N = 'N:walls3-additive'
def line(f, pre):
    "the whole line that begins with pre"
    l = [x for x in (R/f).read_text().split('\n') if x.startswith(pre)]
    return l[0] if len(l) == 1 else f'<<{len(l)} lines begin with {pre}>>'
T = {}
A = ("In R₃ with addition a minimal covering of a finite set closed under summands adds no relation either (`RoadWallsAddThree.minimal_exact_add`), so below every covering "
     "there is an isomorphic copy inside the core (`RoadWallsAddCore.exists_copy`)")
B = ("the values are the hard walls that lie in the core (`value_iff`), and all hard walls below the supremum of the core are values exactly if the core has no gap "
     "(`walls_are_values_iff`): with a hard wall κ also κ + x is one for x < κ, and it is no value if x is a gap (`gap_wall`)")
T['ot'] = [(OT, "Open for order 3: whether minimal coverings are unique, whether the core is an initial segment, and a program that compares values.",
 "Open for order 3: whether minimal coverings are unique, whether the core is an initial segment, and a program that compares values.\n\n"
 f"**With addition** [Lean, {N}]. {A}. For the walls the answer is different: {B}. Whether the core of R₃ with addition has a gap is open; Carlson expects gaps in general for the elementary definition [source: Carlson 2009, section 16].")]
T['rd'] = [(RD, "- *Below L·ω* [Lean, by Dot, statements compared, N:integrate-dot-2-walls]:",
 f"- *With addition* [Lean, {N}]. {A}. For any number of rows with addition {B}. Open: whether the core of R₃ with addition has a gap, and whether minimal copies are unique there.\n- *Below L·ω* [Lean, by Dot, statements compared, N:integrate-dot-2-walls]:"),
 (RD, "*Target:* Order-three pairs with both values outside the proved interval; additive base",
 f"*Target:* Order-three pairs with both values outside the proved interval; additive base (minimal coverings are exact there too, `minimal_exact_add` [Lean, {N}]; uniqueness and gaps of the core open)")]
T['rm'] = [(RM, "| **HIGHER ROWS**: order-three pairs outside the proved interval; additive base | Open. |",
 f"| **HIGHER ROWS**: order-three pairs outside the proved interval; additive base | Open. With addition minimal coverings of order 3 are exact (`minimal_exact_add` [Lean]); the hard walls are the values exactly if the core has no gap ({N}). |")]
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; sh = '--show' in a
    ks = [x for x in a if not x.startswith('--')] or list(T)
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
