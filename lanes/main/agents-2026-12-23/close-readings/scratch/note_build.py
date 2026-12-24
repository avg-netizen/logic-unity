# writes NOTE.md: the text below and the corrections of corr.py
from corr import C
T=open('note_head.txt').read()
out=[T,"## 5. Corrections, each old text occurs once in its file (`scratch/corr.py` counts)\n"]
for k,(f,o,n) in enumerate(C,1):
    out.append(f"{k}. `{f}`\n   - Old: {o}\n   - New: {n}\n")
open('../NOTE.md','w').write("\n".join(out))
