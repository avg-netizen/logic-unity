#!/usr/bin/env python3
"""One edit of lanes/main/mixed/EXPOSITION.md (section 7): the theorem is in the library now."""
P='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/mixed/EXPOSITION.md'
a='`no_descent_of_good`†, in `lanes/main/agents-2026-12-23/audit-finite-2/scratch/Aud2.lean`'
s=open(P).read();assert s.count(a)==1
open(P,'w').write(s.replace(a,'`no_descent_of_good`†'));print('1 edit')
