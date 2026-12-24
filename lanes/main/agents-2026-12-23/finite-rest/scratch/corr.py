#!/usr/bin/env python3
"""Suggested texts (old, new) of finite-rest; prints how often each old text occurs. Changes nothing."""
R='/home/other/storage/projects/palace2/projects/logic-unity/'
C=[
('ROADMAP.md','so KT(Σ) makes it a well-order there (`kt_wo`) [Lean, not audited, N:finite-models]. Open: the theorem as one sentence','so KT(Σ) makes it a well-order there (`kt_wo`) [Lean, not audited, N:finite-models]; and KT(Σ) gives, in each sequence of recognized tapes, one that is covered by a later one (`cov_good`) [Lean, not audited, N:finite-rest]. Open: the theorem as one sentence'),
('ROADMAP-DETAILS.md','That print(p) is a canonical code is not proved in the models.','That print(p) is a canonical code is not proved in the models. It is reduced to two statements (`cod_prt`): the parser is defined at print(p), and tapes with the same rows have sources with the same value; for the second only a proof by ranks is known, and no counterexample among 9069 sources [computation, `lanes/main/agents-2026-12-23/finite-rest/NOTE.md`]. On ℕ it holds (`cod_prt_std`).'),
('ROADMAP-DETAILS.md','and with KT(Σ) they are a well-order of the model (`kt_wo`) [Lean, not audited].','and with KT(Σ) they are a well-order of the model (`kt_wo`) [Lean, not audited]. Section 10 is complete there (`RoadWeakBaseRstCov`): KT(Σ) gives good pairs of recognized tapes under covering (`cov_good`), and for one sequence of the model, if the trees of the sources of its members i < j embed, the sequence does not descend at some place from i to j (`break_src`; no KT(Σ)) [Lean, not audited].'),
]
for f,a,b in C: print(open(R+f).read().count(a),f,'|',a[:70])
