import sys
C=[
('ROADMAP.md',"all of it, for names, true in every model of RCA₀ [Lean, not audited, N:clos-models-2]; provability by the completeness theorem, not formal.","all of it, for names, true in every model of RCA₀ [Lean, second reader N:audit-models]; so provable in RCA₀ by the completeness theorem [hand]."),
('ROADMAP-DETAILS.md',"All parts of the level hold in every model of RCA₀ [Lean, not audited, see below].","All parts of the level, for names, hold in every model of RCA₀ [Lean, second reader, see below]."),
('ROADMAP-DETAILS.md',"[Lean, modules `RoadWeakBaseClos*` and `RoadWeakBaseClt*`, not audited; `lanes/main/agents-2026-12-23/clos-models-2/NOTE.md`]","[Lean, modules `RoadWeakBaseClos*` and `RoadWeakBaseClt*`, second reader `lanes/main/agents-2026-12-23/audit-models/NOTE.md`; `lanes/main/agents-2026-12-23/clos-models-2/NOTE.md`]"),
('ROADMAP-DETAILS.md',"On ℕ the coded notions are the usual ones (`ax_dp`, `copD_true`, `cmp_true` and others). \"In every model\" is provability by the completeness theorem, not proved here;","On ℕ the coded data, copies, shifts, comparison and orders are the usual ones (`ax_dp`, `copD_true`, `shf_true`, `cmp_true`, `wo_true`). The axioms are the usual ones: `Sig0` is exactly the class of bounded formulas with parameters, and in `ca_iff_clos` patterns may also be given as data (both second reader, Lean in scratch only). By the completeness theorem the statements are then provable in RCA₀; this step, and the statements as formulas, are not in Lean;"),
('ROADMAP-DETAILS.md',"[Lean, not audited, `RoadWeakBaseCltOrd.wo_iff`]","[Lean, second reader N:audit-models, `RoadWeakBaseCltOrd.wo_iff`]"),
('ROADMAP-DETAILS.md',"the parts of `clos` and of `rep S` for ω·ξ are provable in RCA₀ [hand],","the parts of `clos` hold for names in every model of RCA₀ [Lean], those of `rep S` for ω·ξ are provable in RCA₀ [hand],"),
('lanes/main/stage-3/STATE.md',"The level and the three equivalences (ACA₀ twice, BΣ⁰₂) are proved in every model of RCA₀ (`clos-models`, `clos-models-2`); derivations in a formal system are missing.","The level, for names, and the three equivalences (ACA₀ twice, BΣ⁰₂) are proved in every model of RCA₀ (`clos-models`, `clos-models-2`; second reader `audit-models`); derivations in a formal system are missing."),
('lanes/main/stage-3/EXPOSITION.md',"Other calculi were not examined.","For orders with one named map there is an analysis by hand, not in Lean; the remaining calculi were not examined."),
('lanes/main/agents-2026-12-23/clos-models/NOTE.md',"here it is proved for one more number quantifier at a time (`all_sig0`, `ex_sig0`), not as a scheme.","here it is proved for all arithmetical formulas (`Ari.sig0`, with `set0`)."),
]
R=sys.argv[1]
if sys.argv[2]=='count':
    for f,o,n in C: print(open(R+'/'+f).read().count(o),f,o[:70])
else:
    for f,o,n in C: print(f'**`{f}`**\n\nOld:\n> {o}\n\nNew:\n> {n}\n')
