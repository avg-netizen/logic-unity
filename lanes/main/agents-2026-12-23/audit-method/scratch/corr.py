#!/usr/bin/env python3
"""Suggested texts (old, new) of audit-method; prints how often each old text occurs. Changes nothing."""
R='/home/other/storage/projects/palace2/projects/logic-unity/'
C=[
('ROADMAP.md','one that is covered by a later one (`cov_good`) [Lean, not audited, N:finite-rest].','one that is covered by a later one (`cov_good`), while this covering principle, for canonical codes and without KT(Σ), implies that no sequence of them descends (`no_descent_of_good`) [Lean, not audited, N:finite-rest, N:audit-method].'),
('ROADMAP.md','On acceptance it gives two relative bounds for the covering principle;','On acceptance it gives two relative bounds for the covering principle (in every model of RCA₀ both are theorems in Lean: KT(Σ) implies the principle, `good_cod`, and the principle implies that no sequence of canonical codes descends, `no_descent_of_good`);'),
('ROADMAP-DETAILS.md','**Licensed:** two relative bounds for the covering principle (components 5, 8).','**Licensed:** two relative bounds for the covering principle (components 5, 8); in every model of RCA₀ they are `good_cod` and `no_descent_of_good` (`RoadWeakBaseRstMore`), and the set of canonical codes is not empty there (`cod_seed`) [Lean, not audited].'),
]
for f,a,b in C: print(open(R+f).read().count(a),f,'|',a[:70])
