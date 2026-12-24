# each old text of the corrections occurs exactly once in its file
import re,os
R='/home/other/storage/projects/palace2/projects/logic-unity/'
f=None; n=0; bad=0
for l in open(R+'lanes/main/agents-2026-12-23/audit-late/NOTE.md').read().split('## Corrections')[1].splitlines():
    m=re.match(r'\*\*(\S+\.md)\*\*',l)
    if m: f=open(R+m[1]).read(); name=m[1]
    m=re.match(r'\s*(?:\d+\. )?Old: (.*)$',l)
    if m:
        c=f.count(m[1]); n+=1; bad+=c!=1; print(c,name,m[1][:70])
print(n,'old texts,',bad,'not exactly once')
