#!/usr/bin/env python3
"""New texts for the pages (finite-sets, 24 December 2026). texts.py: checks that each old text occurs exactly once, writes nothing.
texts.py --apply [KEY...]: writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
EX, RM, RD = 'lanes/main/weak-base/EXPOSITION.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
I = [
('target', RM, "| 9. The finite form at the strength of the system with set variables | open, claimed 24 December (`finite-sets`; N:next-needs-3, target 2) |",
 "| 9. The finite form and the system with set variables | done: over RCA₀ the finite form with k + i rows excludes a contradiction in that system too (`flmAr_u2_prv`; N:finite-sets) |"),
('details', RD, "The form with 2^(k^(i+1)) implies the one with k + i (`ffmAr_flmAr_prv`); the converse is not claimed.",
 "The form with 2^(k^(i+1)) implies the one with k + i (`ffmAr_flmAr_prv`); the converse is not claimed. RCA₀ also derives that `flmArSent` implies `sSent` and `u2Sent`: the finite form with k + i rows excludes a contradiction in the usual system with variables for sets, comprehension for formulas without quantifiers over sets and induction for all formulas (`flmAr_s_prv`, `flmAr_u2_prv`); the reductions there have weights of at most 2^(k^(i+1)) too (`seq_wg`). `u2Sent` is not brought to a form without set variables [Lean; `RoadWeakBaseFiniteSets*`, N:finite-sets]."),
('table', EX, "| The finite form with the larger bound 2^(k^(i+1)) in place of k + i implies the one with k + i | `flm_of_ffm` |",
 "| **The finite form implies that the usual system with variables for sets, and comprehension for formulas without quantifiers over sets, does not derive ⊥** | | yes, `Gts.Fns.flmAr_u2_prv` | |\n| The finite form with the larger bound 2^(k^(i+1)) in place of k + i implies the one with k + i | `flm_of_ffm` |"),
('table', EX, "In these sentences no variable for a set occurs, neither in the finite form nor in the conclusion: they are statements about numbers [`ar_flm`, `ar_impFl`; what the finite form says in a model: `tru_flmArSent`].",
 "The row on the system with sets is in `RoadWeakBaseFiniteSets*.lean`. In the finite form no variable for a set occurs, and in the other rows none in the conclusion either: they are statements about numbers [`ar_flm`, `ar_impFl`; what the finite form says in a model: `tru_flmArSent`]. The conclusion about the system with sets is also about numbers only, but it is written here with variables for sets, and no other form of it was made."),
('why', EX, "But a covered tape is not after the one that covers it, and these tapes descend. All this is done inside a model of RCA₀, also for nonstandard k and n.",
 "But a covered tape is not after the one that covers it, and these tapes descend. All this is done inside a model of RCA₀, also for nonstandard k and n.\n\n*With variables for sets* the same bound is enough, though the notations are larger. A formula put in for a set variable can make the formulas in a derivation larger, but at a leaf of a tree this happens only inside a part of the given derivation; so the exponent in the bound for the values does not change with i. The new step replaces a part of the tree by two parts and adds as many nodes as the rank of the new cut formula. This rank is at most the weight of the tree plus such a value, if the ranks of the cut formulas are counted in the weight. So again the tree at the place i has a weight of at most 2^(k^(i+1)) [`Gts.Fns.seq_wg`], and the tape of its notation has at most a fixed number of rows for each unit of weight [`Gts.Fns.leng_fT`, `Gts.Fns.lo_tO`]."),
]
ap = '--apply' in sys.argv; keys = [a for a in sys.argv[1:] if a != '--apply']; bad = 0; P = {}
for k, f, o, n in I:
    if keys and k not in keys: continue
    s = P.get(f) or (R / f).read_text(); c = s.count(o)
    print('ok ' if c == 1 else 'BAD', k, f, c); bad += c != 1
    P[f] = s.replace(o, n) if c == 1 else s
if ap and not bad:
    for f, s in P.items(): (R / f).write_text(s)
sys.exit(bad > 0)
