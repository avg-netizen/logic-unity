from corr import C
out=[open('note_head.txt').read(),"## 5. Corrections for the roadmap, each old text occurs once in its file (`scratch/corr.py` counts)\n"]
for k,(f,o,n) in enumerate(C,1): out.append(f"{k}. `{f}`\n   - Old: {o}\n   - New: {n}\n")
open('../NOTE.md','w').write("\n".join(out))
