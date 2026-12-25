#!/usr/bin/env python3
"""Old and new page texts of walls3-consequences.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
N = 'N:walls3-consequences'
A = "`WallEval.total` [Lean, by Dot, statements compared, N:integrate-dot-2-walls])."
T = {}
T['targets'] = [
(OT, "A finite pattern with these relations has a *value*, the least possible largest point of a copy. The *core* is the supremum of the values.",
     "A finite pattern with these relations has a *value*, the least possible largest point of an increasing map into the ordinals that keeps the relations (others may appear). The *core* is here the supremum of the values."),
(OT, "**Notation.** T is the target of the first proper ≤₃-pair,",
     f"**What follows for order 3** [Lean, {N}]. The hard walls are exactly the values, also without the bound by the core (`hardWall_iff_three`); the core bound is the least ordinal that is ≤₁ every ordinal above it (`core_isLeast_three`); every finite set of ordinals has an isomorphic copy inside the core (`exists_copy_three`). Open for order 3: whether minimal coverings are unique, whether the core is an initial segment, and a program that compares values.\n\n**Notation.** T is the target of the first proper ≤₃-pair,"),
]
T['roadmap'] = [(RM, A, A + f" The core bound of R₃ is the least ordinal that is ≤₁ every ordinal above it, and every finite set of ordinals has an isomorphic copy inside the core (`core_isLeast_three`, `exists_copy_three` [Lean, {N}]); open are the uniqueness of minimal copies and whether the core is an initial segment.")]
T['details'] = [
(RD, "- *Below L·ω* [Lean, by Dot, statements compared, N:integrate-dot-2-walls]:",
     f"- *Consequences for order 3* [Lean, {N}]: the hard walls are exactly the values, without a bound (`hardWall_iff_three`). The core bound is the least ordinal that is ≤₁ every ordinal above it (`core_isLeast_three`), and it is the supremum of the core in Wilken's sense, which is the same for coverings and for isomorphic copies (`core_three`). Every finite set of ordinals has an isomorphic copy inside the core, below any given covering (`exists_copy_three`). The wall number i is the value number i (`lhB_eq`), so the laws below give values. Their order type κ₃ is an epsilon number (`answer_three_epsilon`). All this follows for any order n in which minimal coverings add no relation (`Exact`). Open for order 3: uniqueness of minimal coverings, which is equivalent to Carlson's theorem on isominimal copies (`isoCopy_iff_unique_three`); whether the core is an initial segment.\n- *Below L·ω* [Lean, by Dot, statements compared, N:integrate-dot-2-walls]:"),
(RD, "L the least point that is ≤₁ w(i), and all earlier walls values.",
     f"L the least point that is ≤₁ w(i), and all earlier walls values (for order 3 this condition always holds: `epsilon_law`, `finite_law`, `omega_law`, `post_law` [Lean, {N}])."),
]
LOGTEXT = f"""**walls3-consequences** (25 December 2026, Claude, Opus 5.6; component 3) [Lean, `RoadWalls3Values`]. The statement of WALLS3 was read down to plain definitions: it says what the text says; the word "copy" in the text meant a covering. From `minimal_exact`: in pure R₃ the hard walls are exactly the values of the patterns, without a bound; the core bound is the least ordinal that is ≤₁ every ordinal above it, and the supremum of the core in Wilken's sense; every finite set of ordinals has an isomorphic copy inside the core; Dot's laws for the walls hold without a condition on earlier walls; the order type κ₃ of the values is an epsilon number. The same list follows for every order in which minimal coverings add no relation. Open for order 3: uniqueness of minimal coverings (equivalent to Carlson's theorem on isominimal copies), whether the core is an initial segment, and a program that compares values. The law for all Veblen levels was ended unproved (N:walls3-all-levels): its geometry is in Lean, its formula agrees with Wilken's in order 2 on 600 test pairs."""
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
