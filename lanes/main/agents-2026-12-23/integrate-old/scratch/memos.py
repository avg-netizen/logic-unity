"""memos.py: for every old inbox memo that is not in the repository: date, title, Lean modules it names, where the repository mentions the memo."""
import os,re,subprocess,time,collections,json,sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
I='/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/'
T='/tmp/claude-1002/s/862958720427/scratchpad/inbox-open.tsv'
rows=[l.rstrip('\n').split('\t') for l in open(T)]
md=[r[4] for r in rows if r[0]=='processed' and r[1]=='.md']
files=subprocess.run(['git','ls-files','-z'],cwd=R,capture_output=True,text=True).stdout.split('\0')
own='lanes/main/agents-2026-12-23/integrate-'
txt={f:open(R+f,errors='replace').read() for f in files if f.endswith(('.md','.txt','.tsv','.lean','.py')) and not f.startswith(own) and os.path.exists(R+f) and os.path.getsize(R+f)<1500000}
mods={os.path.basename(f)[:-5]:f for f in files if f.startswith('lean/') and f.endswith('.lean')}
# token index: words of 12+ characters, for file-name slugs and claim ids
w=re.compile(r'[A-Za-z0-9][A-Za-z0-9_-]{9,}')
ix=collections.defaultdict(set)
for f,s in txt.items():
    if f.endswith('.lean') and False: continue
    for t in set(w.findall(s)): ix[t].add(f)
out=[]
for p in md:
    b=os.path.basename(p)[:-3]; s=open(p,errors='replace').read()
    m=re.search(r'^#+\s*(.+)$',s,re.M); title=(m.group(1) if m else s.strip().split('\n')[0] if s.strip() else '')[:160]
    short=re.sub(r'^2026-12-\d\d-','',b)
    cite=set(ix.get(b,()))
    if len(short)>9: cite|=ix.get(short,set())
    nm=[x for x in dict.fromkeys(re.findall(r'\b([A-Z][A-Za-z0-9]{5,})\b',s)) if x in mods]
    named=[x for x in dict.fromkeys(re.findall(r'\b([A-Z][A-Za-z0-9]{5,})\.lean\b',s))]
    miss=[x for x in named if x not in mods]
    th=[x for x in dict.fromkeys(re.findall(r'`([a-z][A-Za-z0-9_\']{11,})`',s))]
    thin=[x for x in th if x in ix]
    out.append(dict(f=os.path.relpath(p,I),b=b,date=time.strftime('%m-%d %H:%M',time.localtime(os.path.getmtime(p))),size=len(s),title=title.replace('\t',' ').replace('|','/'),
      cite=sorted(cite),mods=nm,miss=miss,th=len(th),thin=len(thin),ar=sorted(set(re.findall(r'A-R\d{3,4}',s)))))
json.dump(out,open('/tmp/claude-1002/s/862958720427/scratchpad/memos.json','w'))
c=collections.Counter()
for o in out:
    o['g']='cited' if o['cite'] else 'modules' if o['mods'] else 'theorems' if o['thin'] else 'none'
    c[o['g'],bool(o['miss'])]+=1
print(len(out),c)
