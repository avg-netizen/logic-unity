#!/usr/bin/env python3
"""roadmap.py <text file>: append one paragraph to the CROSS-ROOT log (lanes/main/cross-root/LOG.md), under a lock.
Since 2026-12-23 01:45 CST the CROSS-ROOT row of ROADMAP.md is a short summary, edited by the main thread only. Commit LOG.md, not ROADMAP.md."""
import fcntl,sys
R='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/cross-root/LOG.md'
with open('/home/other/.cache/logic-unity-commit.lock','w') as l:
    fcntl.flock(l,fcntl.LOCK_EX)
    x=open(sys.argv[1]).read().strip()
    assert x and '\n' not in x, "one paragraph on one line"
    t=open(R).read(); assert x not in t, "already there"
    open(R,'w').write(t.rstrip('\n')+"\n\n"+x+"\n"); print("appended",len(x),"characters to lanes/main/cross-root/LOG.md; commit that file, not ROADMAP.md")
