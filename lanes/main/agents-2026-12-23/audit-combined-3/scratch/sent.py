import re
R='/home/other/storage/projects/palace2/projects/logic-unity/'
ro=open(R+'ROADMAP.md').read(); ex=open(R+'lanes/main/stage-3/EXPOSITION.md').read()
road=[
"if all ordinals below κ are definable in L_d[W] from one finite tuple, d a limit, then L_{d+2}[W] has a map from ω onto κ, and no W' ⊇ W is normal on κ at any e ≥ d + 2 (`no_extension`)",
"Two levels with definable elements, well-founded iterates and the same κ are equal if in both the maps into the iterates keep all formulas (`Unif`; `ptw_kap_unique`) [Lean, not audited; `lanes/main/agents-2026-12-23/small-levels-2/NOTE.md`].",
"`Unif` does not follow from definable elements and well-founded iterates (`no_unif_level`), and levels generated over all ordinals below κ are not unique for κ (`levels_two`, same assumption) [Lean, not audited; `lanes/main/agents-2026-12-23/small-levels-3/NOTE.md`].",
"as soon as a power occurs in a pattern, all its copies in all worlds are images of one copy under embeddings, so they are renamings of seeds (`pcl_rigid`); other copies exist only for sets whose letters are all closed (`pcl_free`).",
"[Lean, not audited; `lanes/main/agents-2026-12-23/closed-products/NOTE.md`]",
"addition and multiplication on the marks are definable in every iterate, also along the empty order (`arith`), so the full theory is undecidable [hand].",
"[Lean, not audited; `lanes/main/agents-2026-12-23/shift-elementary/NOTE.md`]",
]
page=[
"Among countable levels with these properties (names from finitely many parameters are allowed) and with maps into the iterates that preserve all formulas, κ determines the level [`countable_unique`†]. The hypothesis on the maps is needed in the proof and does not hold for all levels with definable elements [`no_unif_level`†].",
"**Closed sets with products** say little more than names: as soon as a pattern contains a power, all its copies, in all worlds, are the images of one copy under shifts [`pcl_rigid`†]. Without a power this can fail: in {0, 1, ω} one may exchange ω for a seed, and no shift does that [`pcl_free`†].",
]
for n,t,l in (('ROADMAP',ro,road),('PAGE',ex,page)):
    for s in l: print(n,t.count(s),s[:70])
