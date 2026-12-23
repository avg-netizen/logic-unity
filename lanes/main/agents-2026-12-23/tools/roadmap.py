#!/usr/bin/env python3
"""roadmap.py <text file>: insert one paragraph into the CROSS-ROOT row of ROADMAP.md, under a lock. One line, no '|'."""
import fcntl,sys
R='/home/other/storage/projects/palace2/projects/logic-unity/ROADMAP.md'
A="Dot's claims on normal terms up to ζ₀ and on ω-pointers over unstable isolated bodies"
with open('/home/other/.cache/logic-unity-commit.lock','w') as l:
    fcntl.flock(l,fcntl.LOCK_EX)
    x=open(sys.argv[1]).read().strip()
    assert '\n' not in x and '|' not in x, "one line, no pipe characters"
    t=open(R).read(); assert t.count(A)==1
    open(R,'w').write(t.replace(A,x+" "+A)); print("inserted",len(x),"characters")
