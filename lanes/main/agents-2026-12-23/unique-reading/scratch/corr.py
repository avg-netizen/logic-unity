#!/usr/bin/env python3
"""Suggested texts (file, old, new) of unique-reading; prints how often each old text occurs. Changes nothing."""
R='/home/other/storage/projects/palace2/projects/logic-unity/'
C=[
('ROADMAP-DETAILS.md','That print(p) is a canonical code is not proved in the models. It is reduced to two statements (`cod_prt`): the parser is defined at print(p), and tapes with the same rows have sources with the same value; for the second only a proof by ranks is known, and no counterexample among 9069 sources [computation, `lanes/main/agents-2026-12-23/finite-rest/NOTE.md`]. On ℕ it holds (`cod_prt_std`).',
 'In every model print(p) is a canonical code for each legal source p (`cod_print`), and there are no other canonical codes (`cod_iff`): the parser is defined at the rows of each legal source (`prs_rows`), and legal sources with the same rows have the same value (`unique_reading`); the proof is a finite argument on the first entries of rows, without ranks (`RoadWeakBaseUrd*`, `lanes/main/agents-2026-12-23/unique-reading/PROOF.md` [hand], `NOTE-tapes.md` there) [Lean, not audited].'),
('lanes/main/agents-2026-12-23/finite-paper/PROOF.md','5. It is not shown that print(p) is a canonical code for every source p, and this is not used. (Tested on 114 sources, without exception [computation].)',
 '5. It is not shown here that print(p) is a canonical code for every legal source p, and this is not used. A proof, also over RCA₀ and without ranks: `../unique-reading/PROOF.md` [hand; also in Lean, in every model of RCA₀: `cod_print`].'),
]
for f,a,b in C: print(open(R+f).read().count(a),f,'|',a[:70])
