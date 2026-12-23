# writes the present text of two rows of ROADMAP.md, unchanged, as lists: one item for each sentence or clause.
# checks that the items put together again are the text of the cell. run from the repo root
import re,sys
D='lanes/main/agents-2026-12-23/roadmap-audit/'
t=open('ROADMAP.md').read().split('\n')
def cells(l):
    r=re.split(r'(?<!\\) \| ',l.strip().strip('|').strip()); return r
def split(c):
    # cut after ". " or "; " at bracket depth 0
    out=[];d=0;cur='';code=False
    for i,ch in enumerate(c):
        if d==0 and not code and cur.endswith(' ') and c.startswith('**(',i): out.append(cur); cur=''
        cur+=ch
        if ch=='`': code=not code
        if code: continue
        if ch in '([{': d+=1
        if ch in ')]}': d=max(0,d-1)
        if d==0 and ch==' ' and len(cur)>1 and cur[-2] in '.;': out.append(cur); cur=''
    out.append(cur); return out
def bullets(c):
    s=split(c); assert ''.join(s)==c
    return '\n'.join('- '+x.strip() for x in s if x.strip()),len(s)
def row(start): return next(l for l in t if l.startswith(start))
rev=sys.argv[1]
cr=cells(row('| CROSS-ROOT |')); s3=cells(row('| 3. One measure |'))
b,n=bullets(cr[1])
open(D+'CROSS-ROOT-STATE.md','w').write(f'''# CROSS-ROOT: the full row of ROADMAP.md, as of commit {rev}

Draft for `lanes/main/cross-root/STATE.md`. The text is that of the row, unchanged, cut at its full stops and semicolons (`scratch/split.py` puts it together again and compares). Corrections are in `NOTE.md`, not here.
Bold marks that opened in one item may close in another.

## Target and state

{b}

## Needed by

{cr[2]}

## Settled by

{cr[3]}
''')
h,n1=bullets(s3[1]); l,n2=bullets(s3[2])
open(D+'STAGE-3-STATE.md','w').write(f'''# Stage 3, one measure: the full row of ROADMAP.md, as of commit {rev}

Draft for `lanes/main/stage-3/STATE.md`. The text is that of the row, unchanged, cut at its full stops and semicolons (`scratch/split.py` puts it together again and compares). Corrections are in `NOTE.md`, not here. In words: `lanes/main/stage-3/EXPOSITION.md`.

## Has

{h}

## Lacks

{l}
''')
print(len(cr),len(s3),n,n1,n2)
