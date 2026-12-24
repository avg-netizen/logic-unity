#!/usr/bin/env python3
"""Suggested texts (file, old, new) of rows-cover; prints how often each old text occurs. Changes nothing."""
R='/home/other/storage/projects/palace2/projects/logic-unity/'
C=[('ROADMAP.md','structural WQO (on terms, not on rows)','structural WQO (on terms; for canonical tapes also as a map of row positions [hand, N:rows-cover]; covering of recognized tapes depends only on the rows [Lean, not audited, N:rows-cover])')]
for f,a,b in C: print(open(R+f).read().count(a),f,'|',a[:70])
