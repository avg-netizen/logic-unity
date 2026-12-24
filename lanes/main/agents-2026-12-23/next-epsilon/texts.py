"""Old and new texts of N:next-epsilon for three pages. Without arguments: checks against HEAD that each old text occurs exactly once. `--show` prints the new texts. Nothing is written."""
import subprocess, sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
EX = 'lanes/main/weak-base/EXPOSITION.md'
BULLET = """- **Covering says more than the well-order.** Let W be "no sequence of canonical tapes descends" and C "in every sequence of canonical tapes an earlier one is covered by a later one". RCA₀ derives C ⟹ W. Even ACA₀ does not derive W ⟹ C. This rests on two quoted theorems; the steps, each with its grade:
  1. Two orders of notations. N₀: nested Cantor normal forms, built from 0, one ε-number for each canonical tape, in the order of the tapes, and sums of powers of ω. N: the same with one more ε-number K above these. RCA₀ derives that N is linearly ordered; N₀ is the part of N below K [Lean: `next_lin_prv`, `NxE.n0_iff`].
  2. RCA₀ derives: if C, then no sequence in N descends [Lean: `covc_next_prv`]; and if no sequence in N₀ descends, then W [Lean: `nzer_nd_prv`]. So if ACA₀ derived W ⟹ C, then ACA₀ with "N₀ is a well-order" would derive "N is a well-order" [Lean: `next_of_arrow`, `sep_of`].
  3. ACA₀ with "N is a well-order" proves that ACA₀ with "N₀ is a well-order" is consistent *(source: J. Walsh, "Reflection ranks via infinitary derivations", arXiv 2107.03521, Theorem 3.1)*. That the theorem applies to these two orders is shown by hand.
  4. ACA₀ with "N₀ is a well-order" is consistent, since it holds in the usual numbers [Lean: `nzer_consistent`]. So by Gödel's second theorem *(standard)* it does not prove its own consistency, and with 3 it does not derive "N is a well-order".

  The same holds with Kruskal's theorem for the terms over c, g, f in place of W, and with KT(Σ) in place of C, since KT(Σ) implies C. Theorems of this point: `RoadWeakBaseNextEpsNot.lean`, `RoadWeakBaseNextEpsMap.lean`, `RoadWeakBaseNextEpsSen.lean`; no second reader yet.
"""
E = [
 (EX, "The exact case for them is open. For the well-order of the canonical tapes alone", "The exact case for them is open; it is larger than the case for the well-order (next point). For the well-order of the canonical tapes alone"),
 (EX, "- **No independence** and no consistency strength: it is not claimed that KT(Σ) is needed for the well-order of the canonical tapes, that the smaller case, which is needed, is weaker over RCA₀, or that RCA₀ alone does not prove it.",
  BULLET + "- **No independence** beyond the last point, and no consistency strength: it is not claimed that RCA₀ alone does not prove the well-order of the canonical tapes."),
 ('ROADMAP.md', "[hand, with a theorem of Walsh and Gödel's second theorem; no second reader; N:kruskal-sizes]", "[Lean, from one hypothesis: `sep_of`; the hypothesis by a theorem of Walsh and Gödel's second theorem, quoted; no second reader yet; N:next-epsilon]"),
 ('ROADMAP-DETAILS.md', "No converse is known. The exact case is open:", "ACA₀ does not derive the converse gfSent ⟹ swSent, nor from gfSent the covering, if ACA₀ with \"N₀ is a well-order\" does not derive \"N is a well-order\" (`sep_of`) [Lean]; this follows from a theorem of Walsh and Gödel's second theorem [quoted; that it applies: by hand; no second reader yet; N:next-epsilon]. The converses swSent ⟹ covcSent and covcSent ⟹ ntSent are open. The exact case is open:"),
]
bad = 0
for f, o, n in E:
    c = subprocess.run(['git', 'show', 'HEAD:' + f], cwd=R, capture_output=True, text=True).stdout.count(o)
    bad += c != 1
    print(f, 'old text occurs', c, 'times;', len(o.split()), '->', len(n.split()), 'words')
    if '--show' in sys.argv: print('OLD', o, '\nNEW', n, '\n')
sys.exit(bad)
