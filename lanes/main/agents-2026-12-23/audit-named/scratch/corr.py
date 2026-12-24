R='/home/other/storage/projects/palace2/projects/logic-unity/'
C=[
("ROADMAP.md","| Order with one named map S of the indices (`nmv`): S acts on",
 "| `mrp` with first point 0 and one named map S of the indices (`nmv`): S acts on"),
("ROADMAP.md","`nmv_passes_iff` [Lean, statements read by the main thread, not audited] |",
 "`nmv_passes_iff` [Lean, second reader N:audit-named]. Without the condition that copies start at 0 the level of 1 + ξ has a pattern with three points and no least copy, so it fails |"),
("ROADMAP.md","Here the map adds conditions on the copies unless it is the identity (`info_iff`) |",
 "Here the map adds conditions on the copies unless it is the identity (`info_iff`). All names have values below ω^(ω+ω), and all worlds from there on have the same patterns |"),
("ROADMAP-DETAILS.md","The pattern may say S x = y for one increasing map S of the indices, the same for all worlds; copies must start at 0.",
 "The patterns are those of `mrp`; they may also say S x = y for one map S of the indices, the same for all worlds, and copies must start at 0. This condition is needed: without it the level of 1 + ξ has no least copy for \"two equal steps, the middle point fixed\" (copies 0, ω, ω·2 and ω, ω+1, ω+2). With it, S = β + … is an embedding of its own level only for β = 0."),
("ROADMAP-DETAILS.md","this can fail (`spike_not_least`).",
 "this can fail (`spike_not_least`), but not for a map with S 0 < ω^ω that takes each step by a power of ω to such a step, with one increasing map of the exponents."),
("ROADMAP-DETAILS.md","The named map adds conditions on the copies unless it is the identity (`info_iff`). The copies are the finite sets that contain 0 and are closed under stops, and the empty set (`fam_exact`).",
 "The named map adds conditions on the copies of some pattern unless it is the identity (`info_iff`). Which sets are copies does not depend on S: the finite sets that contain 0 and are closed under stops, and the empty set (`fam_exact`). What the level knows of the ordinals is small: a point is a finite list of exponents, S acts on the finite ones by h, and the infinite ones are all alike. All names have values below ω^(ω+ω), and all worlds from there on have the same patterns."),
("ROADMAP-DETAILS.md","Open: β ≥ ω^ω, a condition for arbitrary maps, families that do not fit together, what restriction preserves, iteration, strength [Lean, statements read by the main thread, not audited; `lanes/main/agents-2026-12-23/named-mover/NOTE.md`].",
 "Open: β ≥ ω^ω, a condition for arbitrary maps, families that do not fit together, what restriction preserves, iteration, strength [Lean, second reader, whose own additions (need for the condition on 0, maps that keep steps, bound ω^(ω+ω)) are Lean in scratch only: `lanes/main/agents-2026-12-23/audit-named/NOTE.md`; `lanes/main/agents-2026-12-23/named-mover/NOTE.md`]."),
]
if __name__=="__main__":
    for f,o,n in C: print(f, open(R+f).read().count(o), '|' in n[2:-2])
