# texts.py [--apply]: page texts of wo-kruskal-back. Without --apply only a check that each old text occurs exactly once; --apply is for the main thread.
import sys
from pathlib import Path
R = Path(__file__).resolve().parents[4]
E = 'lanes/main/weak-base/EXPOSITION.md'
T = [
('ROADMAP.md', "| half done: `gfSent` is enough (`gf_nd_prv`, `wo_between` [Lean, no second reader yet]; N:wo-kruskal); whether it is needed is open (`wo-kruskal-back`) |",
 "| done: exactly `gfSent`; RCA₀ derives gfSent ⟺ ndSent (`gf_nd_iff_prv`) [Lean, no second reader yet; N:wo-kruskal, N:wo-kruskal-back] |"),
('ROADMAP.md', "which case of Kruskal's theorem the canonical codes need (free targets 7, 8);",
 "which case of Kruskal's theorem the covering of the canonical codes needs (free target 7; for their well-order it is `gfSent`, `gf_nd_iff_prv`);"),
('ROADMAP-DETAILS.md', "(`gf_nd_prv`; all arrows: `wo_between`) [Lean, no second reader yet; N:wo-kruskal]; whether it is needed is open.",
 "(`gf_nd_prv`; all arrows: `wo_between`) [Lean, no second reader yet; N:wo-kruskal]. It is also needed: RCA₀ derives ndSent ⟹ gfSent (`nd_gf_prv`), so gfSent ⟺ ndSent and gfSent ⟺ codSent (`gf_nd_iff_prv`, `gf_cod_iff_prv`) [Lean, no second reader yet; N:wo-kruskal-back]. The map: a finite sequence of terms without an embedded pair goes to a name for the set of terms that are still allowed, and the name to an expression that gets smaller with each further term."),
(E, "whether they are needed is open.",
 "they are also needed: RCA₀ derives that, if no sequence of canonical tapes descends, then Kruskal's theorem holds for these terms [`nd_gf_prv` in `RoadWeakBaseWoBackSen.lean`; no second reader yet]. So the two statements are equivalent over RCA₀ [`gf_nd_iff_prv` in `RoadWeakBaseWoBackIff.lean`]."),
(E, "it is not claimed that KT(Σ) or the smaller case is needed for the well-order of the canonical tapes, that the smaller case is weaker over RCA₀, or that RCA₀ alone does not prove it.",
 "it is not claimed that KT(Σ) is needed for the well-order of the canonical tapes, that the smaller case, which is needed, is weaker over RCA₀, or that RCA₀ alone does not prove it."),
(E, "| yes, `Uni.gf_cod_prv`, `Uni.kt_gf_prv` | no second reader yet |\n",
 "| yes, `Uni.gf_cod_prv`, `Uni.kt_gf_prv` | no second reader yet |\n| **Conversely, if no sequence of canonical tapes descends, Kruskal's theorem holds for the terms over c, g, f; so the two are equivalent** | `Wob.nd_good_tgf`, `Uni.gf_nd_model` | yes, `Uni.nd_gf_prv`, `Uni.gf_nd_iff_prv` | no second reader yet |\n"),
(E, "A smaller case is enough: that for one constant and symbols with one and three places.",
 "A smaller case is enough: that for one constant and symbols with one and three places; and RCA₀ proves that this case is equivalent to the well-order."),
]
bad = 0
for f, a, b in T:
    s = (R/f).read_text(); n = s.count(a); bad += n != 1
    print(n, f, a[:60].strip())
if '--apply' in sys.argv and not bad:
    for f, a, b in T:
        p = R/f; p.write_text(p.read_text().replace(a, b))
sys.exit(bad)
