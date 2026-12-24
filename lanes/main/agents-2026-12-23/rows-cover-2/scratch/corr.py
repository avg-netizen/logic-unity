#!/usr/bin/env python3
"""Suggested texts (file, old, new) of rows-cover-2; prints how often each old text occurs. Changes nothing."""
R='/home/other/storage/projects/palace2/projects/logic-unity/'
C=[('ROADMAP.md','for canonical tapes also as a map of row positions [hand, N:rows-cover]','for canonical tapes also as a map of row positions (`rcov_wqo`, `not_before`), decided by a program [Lean, on ℕ, not audited, N:rows-cover-2; over RCA₀ hand, N:rows-cover]')]
for f,a,b in C: print(open(R+f).read().count(a),f,'|',a[:70])
