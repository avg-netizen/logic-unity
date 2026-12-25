# each old passage of section 4 must occur exactly once in its file
import re, pathlib
here = pathlib.Path(__file__).resolve().parent
sec = (here/'NOTE.md').read_text().split('## 4. Proposed')[1].split('## 5.')[0]
f = None
for line in sec.split('\n'):
    m = re.match(r'\*\*`([^`]+)`\*\*', line)
    if m: f = here.parent/m[1]
    if line.rstrip().endswith('Old:'): old = True; continue
    if line.startswith('New:'): old = False
    if line.startswith('> ') and old:
        print(f.parent.name, f.read_text().count(line[2:]), line[2:60])
