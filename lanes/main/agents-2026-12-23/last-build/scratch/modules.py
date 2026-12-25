# modules.py [write] (copy of clean-up-4/scratch/modules.py, with titles and theorems set by hand for new modules; last-build, 24 December; LEFT: modules left out on purpose): section 5 of lanes/main/cross-root/MODULES.md: every committed module Road*.lean without a line in sections 1 to 4, one line from its head (title and first main theorem).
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
TI={'RoadWeakBaseRasHilDrv':'Second-order arithmetic with arithmetical comprehension and transfinite induction up to each sum of the comparator of the canonical codes, in its usual form, and that its derivations go into S + TI',
 'RoadWeakBaseRasHilSen':'That this usual second-order arithmetic does not derive ⊥, as a sentence, and that RCA₀ derives it from "no sequence of canonical codes descends"',
 'RoadWeakBaseRamHilDrv':'Second-order arithmetic with arithmetical comprehension and transfinite induction below each notation < φ(1,0,0,0), in its usual form, and that its derivations go into S + TI','RoadmapHeight':'Which lengths L have, for each n, n points in the relation of order 2: exactly those ≥ C','RoadmapOffset':'A flat tape for the seed and the tape of its successor: both valid and stable, with their ranks'}   # no head in the file
TH={'RoadWeakBaseRasHilDrv':'hder_dv','RoadWeakBaseRasHilSen':'nd_uc_prv','RoadWeakBaseTibCAca':'strength','RoadWeakBaseTibCEmb':'der_emb','RoadWeakBaseTibCVal':'dv_true','RoadWeakBaseTibCDv':'dv_iff','RoadWeakBaseTibCCod':'dv_of_sox','RoadWeakBaseTibSTree':'step_wgT','RoadWeakBaseTibCode':'ev_leS','RoadWeakBaseSepMFal':'fq_spec','RoadWeakBaseSepMGThy':'TLx',
 'RoadWeakBaseMTypeRank':'mo_type','RoadWeakBaseExprCodType':'expr_type',
 'RoadWeakBaseRamHilDrv':'hder_dv','RoadWeakBaseRamDrv':'dTi','RoadWeakBaseUnprovGen':'gen','RoadRankLinkFrameGrow':'grow_tail','RoadRankLinkFrameLink':'link_ranked','RoadRankThreeLeft':'three_ranked','RoadCrossRootOrdETestOut':'outT_spec','RoadOneMeasureInsideRec':'rec_mem','RoadOneMeasureNormalShortCol':'collapse_mem','RoadOneMeasureNormalShortRest':'short_not_long','RoadCrossRootBackBlocksCls':'inB_halts','RoadCrossRootNamesMoreB':'namesB_iff_namesC',
 'RoadClosureETwoPins':'two_wall','RoadClosureEWalls':'wall_add','RoadClosureICore':'last_cut_row','RoadClosureIHead':'eq_iff_core_heads_kept','RoadCrossRootThirdCallRows':'one_call','RoadWeakBaseGtsFml':'Fm','RoadWeakBaseGtsHilFm':'Hf','RoadWeakBaseGtsDrv':'Der','RoadWeakBaseGtsDv':'Dv','RoadWeakBaseGtsTrm':'Cm','RoadWeakBaseGtsHilDrv':'hder_bot','RoadWeakBaseGtsRed':'s_of_gam','RoadWeakBaseGtsHilSen':'nd_u2_prv','RoadWeakBaseGtsSen':'nd_s_prv',
 'RoadCrossRootEpsNext':'next_least','RoadCrossRootEpsLow':'zetaTab_all','RoadWeakBaseKpiMain':'pi1_kt','RoadWeakBaseKpiFfm':'cov_ffm_aca','RoadWeakBaseKpiNat':'kt_true','RoadWeakBasePitSen':'flmPi2_patPi1_prv','RoadWeakBasePitCov':'flmPi2','RoadmapPins':'keep','RoadmapCone':'fan_spec','RoadmapDiagonal':'overhead','RoadmapHeight':'rich_iff','RoadmapOffset':'next','RoadmapStep':'test_iff','RoadmapTriples':'fixedPair'}   # chosen by hand
SEC=[('CROSS-ROOT without one measure and Track A',r'RoadCrossRoot(?!Main(Coit|Meas|Bench|Plain|Track))'),('One measure: iterates and levels',r'RoadCrossRootMainCoit'),('One measure: measures and their names',r'RoadCrossRootMainMeas'),
 ('One measure: patterns and the completion test',r'RoadCrossRootMainBench'),('Statements from plain definitions',r'RoadCrossRootMainPlain'),('Track A',r'RoadCrossRootMainTrack'),('RCA₀ and stronger theories (WEAK BASE)',r'RoadWeakBase'),
 ('Mixed',r'RoadMixed'),('Other rows of the roadmap',r'Road')]
def line(f):
    t=open(D+f+'.lean').read(); m=re.search(r'/-!(.*?)-/',t,re.S); h=m[1].strip() if m else ''
    m=re.match(r'#+\s*(.+(?:\n(?!\s*$|\s*[*#]).+)*)',h); ti=TI.get(f) or ' '.join(m[1].split()) if m or f in TI else (re.split(r'(?<=[.]) ',' '.join(h.split()))[0] or None)
    if ti and len(ti)>200: ti=re.split(r'(?<=[.:;]) ',ti)[0]
    thms=re.findall(r'\*\*[^*]*?`([A-Za-z_][\w.\']*)`',h) or re.findall(r'^\s*[*-] `([A-Za-z_][\w.\']*)`',h,re.M)
    thms=[x for x in thms if re.search(r'(theorem|lemma|def|abbrev|structure|inductive)\s+(\S*\.)?'+re.escape(x.split('.')[-1])+r'(?!\w)',t)]
    if f in TH: assert re.search(r'(theorem|def|abbrev) (\S*\.)?'+TH[f]+r'(?!\w)',t),(f,TH[f]); return ti,TH[f]
    return ti,thms[0] if thms else None
LEFT=set()
miss=[f for f in fs if f not in LEFT and f.startswith('Road') and not f.startswith('RoadRoot') and not re.search(r'(?<![A-Za-z0-9])('+re.escape(f)+'|'+re.escape(f.replace('RoadCrossRoot',''))+r')(?![A-Za-z0-9])',M)]
G=collections.defaultdict(list); nt=[]
for f in miss:
    s=next(i for i,(_,p) in enumerate(SEC) if re.match(p,f)); ti,th=line(f)
    if not ti: nt.append(f); ti='(no title in the file)'
    ti=ti.replace('codes. WEAK BASE, ','codes. ')
    ti=re.sub(r'^(CROSS-ROOT|WEAK BASE|Mixed)\s*[:,]\s*','',ti); ti=ti[0].upper()+ti[1:] if ti[1:2].isalpha() or ti[:2]=='a ' else ti; ti+='' if ti.endswith('.') else '.'
    G[s].append(f"- **`{f.replace('RoadCrossRoot','')}`**{' +' if f in new else ''} {ti}"+(f' `{th}`' if th else '')+(f' *({SRC[f]})*' if f in SRC else ''))
o=[M,f'''## 5. The other modules, all tracks

Sections 1 to 4 describe the modules `RoadCrossRoot…` of 23 December, 15:30. This section lists the {len(miss)} other modules `Road*.lean`, one line each: the title in the head of the file and the first theorem or definition named there. It is made by `lanes/main/agents-2026-12-23/last-build/scratch/modules.py`; what rests on these modules is not computed. "+" means: added after 24 December, 11:27. Whose draft or operations a module uses is said for the modules with "+", and for a few others, where the head of the file or a note says it; some modules of the last part, from before 22 December, may be by other agents. For what is by Gemini or Dot among the *imports*, see the heads of the root files `RoadRoot*.lean`; these build whole tracks, `RoadRootRest` the modules outside the five tracks, and are not listed here.
''']
for i,(n,_) in enumerate(SEC):
    if G[i]: o.append(f'### 5.{len([x for x in range(i+1) if G[x]])} {n} ({len(G[i])})\n\n'+'\n'.join(G[i])+'\n')

# Filed results by Gemini, statements checked by one of ours (notes integrate-gemini-1 to -5), filed since clean-up-3; lines by hand.
GEM=[('GeminiClosureEFirstLimit','CLOSURE on E: the first limit of walls that the older laws do not pass is no wall; where the next wall is','next_wall_eq_l_add_D','row 26','1'),
('GeminiClosureELimitWalls','CLOSURE on E: the same step after every (ε₀·ω²)·n, and that it breaks down at ε₀·ω³','not_wall_lOm_le_add_D','row 5','2'),
('GeminiClosureEWallTower','CLOSURE on E: the next wall after every ε₀·ω^(k+2), and that nothing from ε₀·ω^ω to below ε₀·ω^ω+ε₀·ω+ω is guarded','not_wall_LT_lt_WT','row 5','4'),
('GeminiClosureILastCutHeads','CLOSURE on I: the last cut with S a positive core, which facts a copy has to keep','posCore_lastCut_eq_iff_kept','row 4','3'),
('GeminiCrossRootEpsLevel','Names up to φ(ω,0), a computable table of blocks','names_tabPhiOm','row 25','1'),
('GeminiCrossRootEpsTransfinite','Names up to φ(ω,φ(ω,0)), a computable table of blocks','names_tabTrans','rows 13, 25','4'),
('GeminiCrossRootOmegaNonIsolated','The rank of ω-pointers over certain bodies that are not isolated',None,'row 7','2'),
('GeminiCrossRootRestDecided','`RestK` and `OrdR` are decided by a program',None,'row 14','1'),
('GeminiCrossRootRowOrderMonotone','A well-quasi-order on `OrdA` along which the rank is monotone',None,'row 18','2'),
('GeminiCrossRootThirdCallSevenLean','No tape of the recursive class has a row of more than 6 entries; the bound L+16 ≤ 3p for one call, from L = 22 on','treeIn_le_six','row 15','4'),
('GeminiMeasLongOrders','One measure: one moving map with sums along longer orders','one_mover_long_orders_equiv','row 21','2'),
('GeminiMeasSmallClassAudit','One measure: single steps of the program for one moving map; the theorem itself stays by hand',None,'row 29','2'),
('GeminiMeasSmallClassLean','One measure: copies of a pattern with sums and at most one moving map shrink to bounded seeds; the program itself stays by hand','oneMover_shrink_bounded_seeds','row 29','5'),
('GeminiMeasThreeMovers','One measure: three moving maps with sums, the reduction','compile3_iff_nat','row 21','2'),
('GeminiRecoverTwoPoints','RECOVER: two points and unrelated movers, equivalent to equal tables for every n','two_recover_iff_from_six','row 24','3'),
('GeminiTrackAExactTransfer','Track A: transfer between pairs, more settled pairs','exactAt_root_0_11_iff_0_7','row 28','1'),
('GeminiTrackAInvAndI2','Track A: what transfer gives for i = 2','no_rangeU_2_transfer_other_above_12','row 20','2'),
('GeminiWeakBaseAnyStepCover','WEAK BASE: covering statements without the condition on the first row',None,'row 23','1'),
('GeminiWitnessForwardFirstCase','WITNESSES (F): the raised family at n = 4d, first cases','not_triple_16_256_65536','row 8','3'),
('GeminiWitnessForwardSplitBoundComplete','WITNESSES (F): the three results that `GeminiWitnessForwardSplitBound` left unproved',None,'row 8','3')]
for f,_,th,_,_ in GEM: assert f in fs and (th is None or re.search(r'theorem (\S*\.)?'+th+r'(?!\w)',open(D+f+'.lean').read())),(f,th)
o.append(f"### 5.{sum(1 for x in range(len(SEC)) if G[x])+1} Results by Gemini, filed on 24 December after 14:47 ({len(GEM)})\n\nStatements checked by one of our sessions (N:integrate-gemini-1, -2, -3, -4); the proofs by Lean. Earlier files `Gemini*` are not listed here.\n\n"+'\n'.join(f"- **`{f}`** {ti}."+(f' `{th}`' if th else '')+f' *({r}, N:integrate-gemini-{n})*' for f,ti,th,r,n in GEM)+'\n')
txt='\n'.join(o)
print(len(miss),'modules; new',sum(f in new for f in miss),'; no title',nt,'; without a theorem',sum('`' not in l.split('**')[2] for v in G.values() for l in v),{SEC[i][0]:len(G[i]) for i in G}, len(txt))
if 'write' in sys.argv: open(MF,'w').write(txt)
else: open('/tmp/claude-1002/s/862958720427/scratchpad/mod.md','w').write(txt)
