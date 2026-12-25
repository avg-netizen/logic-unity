#!/usr/bin/env python3
"""New texts for the pages (m-type, 24 December 2026). texts.py: checks that each old text occurs exactly once, writes nothing.
texts.py --show: prints old and new. texts.py --apply [KEY...]: writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
KT, EX, RM = 'lanes/main/agents-2026-12-23/kruskal-text/TEXT.md', 'lanes/main/weak-base/EXPOSITION.md', 'ROADMAP.md'
I = [
('missing', KT, "3. The names φ(1,0,1,0) and φ(1,1,1,0) are not in Lean. The first is a rewriting by hand of a theorem in Lean. The second is only read off the form of the notations.",
 "3. That φ(1,0,1,0) is the ordinal ϑ(Ω³+Ω) of the literature is shown by hand only."),
('sizes', KT, "is the least ξ with φ(1,0,0,ξ) = ξ [Lean, for the order given by the clauses above], that is φ(1,0,1,0) = ϑ(Ω³+Ω) [hand].",
 "is the least ξ with φ(1,0,0,ξ) = ξ [Lean, for the order given by the clauses above], that is φ(1,0,1,0) [Lean] = ϑ(Ω³+Ω) [hand]."),
('n2', KT, "From its form N₂ should have the type φ(1,1,1,0) [not proved].",
 "The order type of N₂, with ≡ as equality, is φ(1,1,1,0), the least ξ with φ(1,1,0,ξ) = ξ [Lean, for the expressions coded as numbers, with the order that (K₂) ⟺ \"no descent in N₂\" uses]. No second session has read this."),
('row', KT, "| Order type of the tables | `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration.qi_type` | none found in our notes |",
 "| Order type of the tables | `LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration.qi_type` | none found in our notes |\n| Order type of N₂, with ≡ as equality; the names φ(1,0,1,0) and φ(1,1,1,0) | `Std.Mt.mo_type`, `Std.Mt.mo_rank`; `Std.Mt.xi_eq`, `Std.Mt.mu_fix` | no |"),
('older', KT, "and `Std.expr_type`, which uses it, on at least thirty.",
 "and `Std.expr_type`, which uses it, on at least thirty. The row on the type of N₂ is not in this count; the function φ with several places, which it uses, is defined in such a module (`Lanes.AstraA6.FiniteVeblenCoordinates`)."),
('hand', KT, "**By hand:** the name φ(1,0,1,0); that Walsh's", "**By hand:** φ(1,0,1,0) = ϑ(Ω³+Ω); that Walsh's"),
('build', KT, "LogicUnity.CrossRepo.RoadWeakBaseExprCodType LogicUnity", "LogicUnity.CrossRepo.RoadWeakBaseExprCodType LogicUnity.CrossRepo.RoadWeakBaseMTypeRank LogicUnity"),
('expo', EX, "also with exchange in h | the system M | no", "also with exchange in h | the system M; its order type on ℕ is φ(1,1,1,0) [`Std.Mt.mo_type`; no second reader yet; N:m-type] | no"),
('roadmap', RM, "(`fo_mo_iff_prv`, `sw_mo_iff_prv`) [Lean, no second reader yet; N:swap-order]",
 "(`fo_mo_iff_prv`, `sw_mo_iff_prv`) [Lean, no second reader yet; N:swap-order]; on ℕ the order type of M is φ(1,1,1,0) (`Std.Mt.mo_type`) [Lean, no second reader yet; N:m-type]"),
]
fl = ('--apply', '--show'); keys = [a for a in sys.argv[1:] if a not in fl]; bad = 0; P = {}
for k, f, o, n in I:
    if keys and k not in keys: continue
    s = P.get(f) or (R / f).read_text(); c = s.count(o)
    print('ok ' if c == 1 else 'BAD', k, f, c); bad += c != 1
    if '--show' in sys.argv: print('OLD:', o, '\nNEW:', n, '\n')
    P[f] = s.replace(o, n) if c == 1 else s
if '--apply' in sys.argv and not bad:
    for f, s in P.items(): (R / f).write_text(s)
sys.exit(bad > 0)
