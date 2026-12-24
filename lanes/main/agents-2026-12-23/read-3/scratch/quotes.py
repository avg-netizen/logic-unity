import re
R='/home/other/storage/projects/palace2/projects/logic-unity/'
t=open(R+'lanes/main/agents-2026-12-23/read-3/NOTE.md').read().split('## 5.')[1].split('## 6.')[0]
f=None
for l in t.split('\n'):
    m=re.match(r'\*\*(\S+\.md)\.?\*\*',l)
    if m: f=m[1]
    if 'Docstring' in l: f='lean/LogicUnity/CrossRepo/RoadWeakBasePitCov.lean'
    m=re.search(r'Old: "(.*?)" New: "',l)
    if m: print(open(R+f).read().count(m[1]),f,m[1][:60])
