# each old text of NOTE.md, section 7, occurs exactly once in its file
import re,os
R='/home/other/storage/projects/palace2/projects/logic-unity/'
s=open(R+'lanes/main/agents-2026-12-23/audit-combined-14/NOTE.md').read().split('## 7.')[1]
f=None
for b in s.split('\n\n'):
    m=re.match(r'\*\*(\S+\.md)\*\*',b)
    if m: f=m.group(1)
    if b.startswith('> ') and old: print(f, open(R+f).read().count(b[2:].strip()), b[2:60])
    old=b.rstrip().endswith('Old:')
