#!/usr/bin/env python3
"""Suggested texts (old, new) of audit-finite-1; prints how often each old text occurs. Changes nothing."""
R='/home/other/storage/projects/palace2/projects/logic-unity/'
C=[
('ROADMAP.md','(`no_descent_codes`) [Lean, 24 December, definitions not audited, N:finite-models, N:finite-tapes]','(`no_descent_codes`) [Lean, 24 December; the definitions it depends on have a second reader, N:audit-finite-1; N:finite-models, N:finite-tapes]'),
('ROADMAP-DETAILS.md','The frame is easy; the codes, L1 and L2 inside a model are open and are by far the larger part.','The frame is easy; the codes, L1, and L2 for sources (an embedding of the trees does not lower the value) are by far the larger part, and are proved inside each model since 24 December (below).'),
('ROADMAP-DETAILS.md','(`prt_std`, `prs_std`, `cod_std`, `clt_std`, `cov_std`) [Lean, definitions not audited].','(`prt_std`, `prs_std`, `cod_std`, `clt_std`, `cov_std`) [Lean; definitions read by a second reader, `lanes/main/agents-2026-12-23/audit-finite-1/NOTE.md`].'),
('ROADMAP-DETAILS.md','hypothesis and conclusion are about sequences that are sets of the model.','hypothesis and conclusion are about sequences that are sets of the model. The proof uses nothing about canon, the parser or print except that they are functions of the model; that the codes are the intended ones rests on the definitions and on the agreement on ℕ. That print(p) is a canonical code is not proved in the models.'),
('lanes/main/agents-2026-12-23/finite-proof-second/PROOF.md','The head expression hd(c) of a sum is its first atom, or seed if there is none.','The head expression hd(c) of a sum is the atom of its first term, or seed if c is empty or its first term has no atom.'),
]
for f,a,b in C: print(open(R+f).read().count(a),f,'|',a[:70])
