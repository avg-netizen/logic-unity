# old and new texts of audit-combined-12; checks that each old text occurs exactly once
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[('ROADMAP-DETAILS.md','[Lean, `RoadWeakBaseReb*`, not audited, `lanes/main/agents-2026-12-23/restriction-beta/NOTE.md`]','[Lean, `RoadWeakBaseReb*`, second reader `lanes/main/agents-2026-12-23/audit-combined-12/NOTE.md`, `lanes/main/agents-2026-12-23/restriction-beta/NOTE.md`]'),
('ROADMAP.md','(`reb_prv`) [Lean, not audited, N:restriction-beta]','(`reb_prv`), with a list that may depend on the well-order and on β [Lean, second reader N:audit-combined-12, N:restriction-beta]')]
for f,a,b in T: print(f,open(R+f).read().count(a))
