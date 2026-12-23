# moves the text of four rows of ROADMAP.md, as it stands in git at REV, into files of their own.
#   split.py write REV   writes the files: the text unchanged, one item for each sentence or clause
#   split.py check REV   reads the files back and compares their items with the cells in git
# run from the repo root; "check" holds for the commit of the move, before later corrections of the files
import re,subprocess,sys
mode,REV=sys.argv[1:]
t=subprocess.run(['git','show',REV+':ROADMAP.md'],capture_output=True,text=True,check=True).stdout.split('\n')
def cells(s):
    l=[x for x in t if x.startswith(s)]; assert len(l)==1
    return re.split(r' \| ',re.sub(r'^\| | \|$','',l[0]))
def split(c):
    out=[];d=0;cur='';code=False
    for i,ch in enumerate(c):
        if d==0 and not code and cur.endswith(' ') and c.startswith('**(',i): out.append(cur); cur=''
        cur+=ch
        if ch=='`': code=not code
        if code: continue
        if ch in '([{': d+=1
        if ch in ')]}': d=max(0,d-1)
        if d==0 and ch==' ' and len(cur)>1 and cur[-2] in '.;': out.append(cur); cur=''
    out.append(cur); assert ''.join(out)==c
    return [x.strip() for x in out if x.strip()]
cr,s2,s3,mm=[cells(x) for x in ('| CROSS-ROOT |','| 2c. Unrestricted Qi tapes |','| 3. One measure |','| MIXED-MINIMA |')]
F={'lanes/main/cross-root/STATE.md':('CROSS-ROOT and unrestricted tapes: the full state',[('CROSS-ROOT: target and state',cr[1]),('Stage 2c, unrestricted tapes: has',s2[1]),('Stage 2c, unrestricted tapes: lacks',s2[2])]),
 'lanes/main/stage-3/STATE.md':('Stage 3, one measure: the full state',[('Has',s3[1]),('From the column "Lacks", with what is proved towards it',s3[2])]),
 'lanes/main/agents-2026-12-21/mixed-minima/STATE.md':('MIXED-MINIMA: the full state',[('Target and state',mm[1])])}
for p,(title,secs) in F.items():
    if mode=='write':
        o=f'# {title}\n\nThis text comes from ROADMAP.md at commit {REV} (23 December 2026), where it was one row of a table; it was moved here on the same day and cut into items at its full stops and semicolons. ROADMAP.md keeps a short form. Paths start at the root of the repository. Bold that opens in one item may close in a later one.\n'
        for h,c in secs: o+=f'\n## {h}\n\n'+'\n'.join('- '+x for x in split(c))+'\n'
        open(p,'w').write(o)
    s=open(p).read()
    for h,c in secs:
        b=s.split(f'\n## {h}\n\n')[1].split('\n\n## ')[0].rstrip('\n')
        items=[x[2:] for x in b.split('\n')]
        ok=' '.join(items)==re.sub(' +',' ',c)
        print(p,'|',h,'|',len(items),'items','SAME' if ok else 'DIFFERENT')
        assert ok or mode=='check'
