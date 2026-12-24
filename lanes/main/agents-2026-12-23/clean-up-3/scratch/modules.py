# modules.py [write] (copy of clean-up-2/scratch/modules.py; LEFT: modules left out on purpose): section 5 of lanes/main/cross-root/MODULES.md: every committed module Road*.lean without a line in sections 1 to 4, one line from its head (title and first main theorem).
# "+": added after commit c8c9c2b (24 December, 11:27). Run it again when a module is added; it replaces section 5 only.
import subprocess,re,sys,os,collections
os.chdir('/home/other/storage/projects/palace2/projects/logic-unity')
D='lean/LogicUnity/CrossRepo/'; MF='lanes/main/cross-root/MODULES.md'
git=lambda *a: subprocess.run(['git',*a],capture_output=True,text=True,check=True).stdout.split()
fs=[p[len(D):-5] for p in git('ls-tree','--name-only','HEAD',D) if p.endswith('.lean')]
new={p[len(D):-5] for p in git('diff','--name-only','--diff-filter=A','c8c9c2b','HEAD','--',D)}
M=open(MF).read().split('\n## 5. ')[0].rstrip('\n')+'\n'
SRC={'RoadClosureICore':'uses theorems by Dot and Gemini','RoadClosureIHead':'uses theorems by Dot and Gemini','RoadCrossRootEpsLow':'on a draft by Gemini; blocks by Dot','RoadCrossRootEpsTab':'on a draft by Gemini','RoadCrossRootEpsTabAll':'on a draft by Gemini','RoadCrossRootEpsZeta':'blocks built with operations by Dot',
 'RoadMixedLeastSix':'two statements first written in a draft by Gemini, the proofs are separate','RoadMixedPage':'some theorems copied from lane files by Astra','RoadmapAudit3':'theorems by Astra','RoadFiniteProofOrder':'by agy; does not compile, nothing may import it'}
TI={'RoadmapHeight':'Which lengths L have, for each n, n points in the relation of order 2: exactly those ≥ C','RoadmapOffset':'A flat tape for the seed and the tape of its successor: both valid and stable, with their ranks'}   # no head in the file
TH={'RoadClosureETwoPins':'two_wall','RoadClosureEWalls':'wall_add','RoadClosureICore':'last_cut_row','RoadClosureIHead':'eq_iff_core_heads_kept','RoadCrossRootThirdCallRows':'one_call','RoadWeakBaseGtsFml':'Fm','RoadWeakBaseGtsHilFm':'Hf','RoadWeakBaseGtsDrv':'Der','RoadWeakBaseGtsDv':'Dv','RoadWeakBaseGtsTrm':'Cm','RoadWeakBaseGtsHilDrv':'hder_bot','RoadWeakBaseGtsRed':'s_of_gam','RoadWeakBaseGtsHilSen':'nd_u2_prv','RoadWeakBaseGtsSen':'nd_s_prv',
 'RoadCrossRootEpsNext':'next_least','RoadCrossRootEpsLow':'zetaTab_all','RoadWeakBaseKpiMain':'pi1_kt','RoadWeakBaseKpiFfm':'cov_ffm_aca','RoadWeakBaseKpiNat':'kt_true','RoadWeakBasePitSen':'flmPi2_patPi1_prv','RoadWeakBasePitCov':'flmPi2','RoadmapPins':'keep','RoadmapCone':'fan_spec','RoadmapDiagonal':'overhead','RoadmapHeight':'rich_iff','RoadmapOffset':'next','RoadmapStep':'test_iff','RoadmapTriples':'fixedPair'}   # chosen by hand
SEC=[('CROSS-ROOT without one measure and Track A',r'RoadCrossRoot(?!Main(Coit|Meas|Bench|Plain|Track))'),('One measure: iterates and levels',r'RoadCrossRootMainCoit'),('One measure: measures and their names',r'RoadCrossRootMainMeas'),
 ('One measure: patterns and the completion test',r'RoadCrossRootMainBench'),('Statements from plain definitions',r'RoadCrossRootMainPlain'),('Track A',r'RoadCrossRootMainTrack'),('RCA₀ and stronger theories (WEAK BASE)',r'RoadWeakBase'),
 ('Mixed',r'RoadMixed'),('Other rows of the roadmap',r'Road')]
def line(f):
    t=open(D+f+'.lean').read(); m=re.search(r'/-!(.*?)-/',t,re.S); h=m[1].strip() if m else ''
    m=re.match(r'#+\s*(.+(?:\n(?!\s*$|\s*[*#]).+)*)',h); ti=' '.join(m[1].split()) if m else TI.get(f) or (re.split(r'(?<=[.]) ',' '.join(h.split()))[0] or None)
    if ti and len(ti)>200: ti=re.split(r'(?<=[.:;]) ',ti)[0]
    thms=re.findall(r'\*\*[^*]*?`([A-Za-z_][\w.\']*)`',h) or re.findall(r'^\s*[*-] `([A-Za-z_][\w.\']*)`',h,re.M)
    thms=[x for x in thms if re.search(r'(theorem|lemma|def|abbrev|structure|inductive)\s+(\S*\.)?'+re.escape(x.split('.')[-1])+r'(?!\w)',t)]
    if f in TH: assert re.search(r'(theorem|def|abbrev) (\S*\.)?'+TH[f]+r'(?!\w)',t),(f,TH[f]); return ti,TH[f]
    return ti,thms[0] if thms else None
LEFT={'RoadClosureICofinal'}   # another lane was working on it, 24 December, 14:37
miss=[f for f in fs if f not in LEFT and f.startswith('Road') and not f.startswith('RoadRoot') and not re.search(r'(?<![A-Za-z0-9])('+re.escape(f)+'|'+re.escape(f.replace('RoadCrossRoot',''))+r')(?![A-Za-z0-9])',M)]
G=collections.defaultdict(list); nt=[]
for f in miss:
    s=next(i for i,(_,p) in enumerate(SEC) if re.match(p,f)); ti,th=line(f)
    if not ti: nt.append(f); ti='(no title in the file)'
    ti=re.sub(r'^(CROSS-ROOT|WEAK BASE|Mixed)\s*[:,]\s*','',ti); ti=ti[0].upper()+ti[1:] if ti[1:2].isalpha() or ti[:2]=='a ' else ti; ti+='' if ti.endswith('.') else '.'
    G[s].append(f"- **`{f.replace('RoadCrossRoot','')}`**{' +' if f in new else ''} {ti}"+(f' `{th}`' if th else '')+(f' *({SRC[f]})*' if f in SRC else ''))
o=[M,f'''## 5. The other modules, all tracks

Sections 1 to 4 describe the modules `RoadCrossRoot…` of 23 December, 15:30. This section lists the {len(miss)} other modules `Road*.lean`, one line each: the title in the head of the file and the first theorem or definition named there. It is made by `lanes/main/agents-2026-12-23/clean-up-3/scratch/modules.py`; what rests on these modules is not computed. "+" means: added after 24 December, 11:27. Whose draft or operations a module uses is said for the modules with "+", and for a few others, where the head of the file or a note says it; some modules of the last part, from before 22 December, may be by other agents. For what is by Gemini or Dot among the *imports*, see the heads of the root files `RoadRoot*.lean`; these build whole tracks, `RoadRootRest` the modules outside the five tracks, and are not listed here. Left out: `RoadClosureICofinal`, in work when the list was made.
''']
for i,(n,_) in enumerate(SEC):
    if G[i]: o.append(f'### 5.{len([x for x in range(i+1) if G[x]])} {n} ({len(G[i])})\n\n'+'\n'.join(G[i])+'\n')
txt='\n'.join(o)
print(len(miss),'modules; new',sum(f in new for f in miss),'; no title',nt,'; without a theorem',sum('`' not in l.split('**')[2] for v in G.values() for l in v),{SEC[i][0]:len(G[i]) for i in G}, len(txt))
if 'write' in sys.argv: open(MF,'w').write(txt)
else: open('/tmp/claude-1002/s/862958720427/scratchpad/mod.md','w').write(txt)
