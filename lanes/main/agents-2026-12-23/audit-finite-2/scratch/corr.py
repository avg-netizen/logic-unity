#!/usr/bin/env python3
"""Suggested texts (old, new) of audit-finite-2; prints how often each old text occurs. Changes nothing."""
R='/home/other/storage/projects/palace2/projects/logic-unity/'
C=[
('ROADMAP.md','so KT(Σ) makes it a well-order there (`kt_wo`) [Lean, not audited, N:finite-models]','so KT(Σ) makes it a well-order there (`kt_wo`) [Lean, second reader N:audit-finite-2; N:finite-models]'),
('ROADMAP-DETAILS.md','the word of a sorted sum, read again, gives the sum (`sm_digs`) [Lean, not audited].','the word of a sorted sum, read again, gives the sum (`sm_digs`) [Lean; read by a second reader, `lanes/main/agents-2026-12-23/audit-finite-2/NOTE.md`].'),
('ROADMAP-DETAILS.md','and with KT(Σ) they are a well-order of the model (`kt_wo`) [Lean, not audited].','and with KT(Σ) they are a well-order of the model (`kt_wo`) [Lean; read by a second reader, `lanes/main/agents-2026-12-23/audit-finite-2/NOTE.md`]. `Lin` and `WO` include that the codes and the order are sets of the model.'),
]
for f,a,b in C: print(open(R+f).read().count(a),f,'|',a[:70])
