# gemini.py: modules made by Gemini: prefix Gemini*, or named in the head of a note A-R* whose producer is Gemini. Then: which of our modules import one, directly or through others
import re,glob,os,json,collections,sys
os.chdir('/home/other/storage/projects/palace2/projects/logic-unity')
S='/tmp/claude-1002/s/862958720427/scratchpad/'
g=json.load(open(S+'graph.json')); imp=g['imp']; short={m.split('.')[-1]:m for m in g['mods']}
strip=lambda t:re.sub(r'_Inbox/gemini\S*|gemini-mcp','',t)
cross={m.split('.')[-1] for m in g['mods'] if '.CrossRepo.' in m}
prod={};notes={};mixed={}
for f in glob.glob('tracks/A-reflection-algebra/notes/A-R*.md'):
    t=open(f).read(); k=re.search(r'(A-R\d+)',f)[1]; head=strip('\n'.join(t.split('\n')[:14]))
    p=re.search(r'\*\*(?:Producer|Agent):?\*\*:?\s*([^\n]*)',head); line=p[1] if p else '\n'.join(head.split('\n')[:5])
    line=re.sub(r'(?i)[,;(]?\s*(built|verified|integrated|reconciled|finalized|audited|filed)[^·\n]*?\bby\b[^·\n]*','',line)   # who integrated is not the author
    if not re.search(r'gemini|\bagy\b',line,re.I): continue
    if re.search(r'(?i)review|referee|hand check|cross-check',line.split('\n')[0]): continue                         # notes of others about a memo
    who='joint' if re.search(r'Dot|Codex|Claude|Opus|Astra|Fable',line) else 'Gemini'
    ms=set()
    for l in head.split('\n'):
        ms|={x for x in re.findall(r'CrossRepo[/.](\w+)',l) if x in cross}
        if re.search(r'module|^#',l,re.I): ms|={x for x in re.findall(r'\w+',l) if x in cross and re.search('[a-z0-9][A-Z].*[a-z0-9][A-Z]|[a-z][A-Z].{6}',x)}
    ms={m for m in ms if not m.startswith(('Road','Dot','Opus','Astra'))}
    notes[k]=(who,sorted(ms),line[:110])
    for m in ms: (prod if who=='Gemini' else mixed).setdefault(m,set()).add(k)
for m in short:
    if m.startswith('Gemini'): prod.setdefault(m,set()).add('prefix')
json.dump(dict(prod={k:sorted(v) for k,v in prod.items()},mixed={k:sorted(v) for k,v in mixed.items()},notes=notes),open(S+'gem.json','w'))
print('notes with producer Gemini',sum(v[0]=='Gemini' for v in notes.values()),'mixed',sum(v[0]=='joint' for v in notes.values()),'; without a module name',[k for k,v in notes.items() if not v[1]][:20])
print('modules: prefix',sum('prefix' in v for v in prod.values()),'by note only',sum('prefix' not in v for v in prod.values()),'mixed',len(set(mixed)-set(prod)))
memo={}
def anc(m):
    if m in memo: return memo[m]
    memo[m]=set(); r=set()
    for i in imp.get(m,[]):
        r.add(i.split('.')[-1]) if i in imp else None
        if i in imp: r|=anc(i)
    memo[m]=r; return r
sys.setrecursionlimit(100000)
G=set(prod); P={m for m in G if m.startswith('Gemini')}
own=lambda s:s.startswith(('Road','Opus'))
fam=lambda s:next((n for n,p in [('RCA0','RoadWeakBase'),('Mixed','RoadMixed'),('Track A','RoadCrossRootMainTrack'),('one measure','RoadCrossRootMain(?:Coit|Meas|Bench|Plain)'),('CROSS-ROOT Main','RoadCrossRootMain'),('CROSS-ROOT','RoadCrossRoot'),('finite proof','RoadFinite')] if re.match(p,s)),'other Road/Opus')
d=[(s,sorted({i.split('.')[-1] for i in imp[m]}&G)) for s,m in short.items() if s not in G and own(s)]
print('\nOUR MODULES THAT IMPORT ONE WITH THE PREFIX DIRECTLY; and number through others')
q=collections.Counter()
for s,_ in d:
    a=anc(short[s])&P; x=sorted({i.split('.')[-1] for i in imp[short[s]]}&P)
    if x: print('  ',s,x)
    if a: q[fam(s)]+=1
print('  ',dict(q))
print('\nOUR MODULES THAT IMPORT ONE BY NOTE, DIRECTLY');[print('  ',s,x) for s,x in d if set(x)-P]
c=collections.defaultdict(collections.Counter)
for s,_ in d:
    a=anc(short[s])&G; c[fam(s)]['with' if a else 'without']+=1
    for x in a: c[fam(s)+' uses'][x]+=1
print('\nTRANSITIVE BY FAMILY'); 
for k,v in c.items(): print('  ',k,dict(v.most_common(14)))
