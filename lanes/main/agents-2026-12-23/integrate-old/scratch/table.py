"""table.py: writes ../MEMOS.tsv from memos2.json (memos.py plus the disposition lines and the dates of the modules)."""
import json,re,collections,os
S='/tmp/claude-1002/s/862958720427/scratchpad/'
o=json.load(open(S+'memos2.json'))
KEEP={'2026-12-13-g5-p2-stability-check','2026-12-13-g16-longminimum-lvo-comparison','2026-12-13-g24-classical-hierarchy-identification',
 '2026-12-14-i1-first-waves-periodicity-and-sound-categoricity','2026-12-14-i1-diagram-complexity-and-clique-calibration',
 '2026-12-14-i1-theta-periodicity-and-clip-closure','2026-12-15-rn-vwb-primrec-recognition-blueprint'}
NF={'1320-rn-beyond-core-eps0':'RnBeyondCoreEps0','1336-hardy-visibility-svo':'HardyVisibilitySVO','1425-transfinite-veblen-fundsys-l1':'TransfiniteVeblenFundSys',
 '1755-rn-additive-categoricity':'RnAdditiveCategoricity','1758-rn-dilator-bachmann-howard':'RnDilatorBachmannHoward','1806-rn-elementary-normal-forms':'RnElementaryNormalForms',
 '1817-wilken2026-fundseq-localization':'Wilken2026FundSeq','1833-rn-carlson-part2-order-reduction':'RnCarlsonPart2OrderReduction'}
SUP={'1752-rn-double-kruskal-buchholz':'DotBuchholzReferenceSource','rn-ternary-omega-sq':'RnSmallVeblenOrdinal, A-R1101','rn-ackermann-veblen':'RnSmallVeblenOrdinal, A-R1101',
 'rn-beyond-core-omega-succ':'RnBeyondCoreShiftWall, A-R1100','rn-beyond-core-infinite-fork':'RnBeyondCoreOmegaFork, A-R1095',
 'rn-source-bound-epsilon-omega':'RnSharpSourceBound','rn-limit-row-placement-classification':'RnLimitRowCode, RnLimitRowMinima',
 'rn-post-313-correspondence-and-sigma-successor':'commit ebb1b16 (disposition line)'}
def best(c):
    def r(f): return (0 if '/notes/A-R' in f else 1 if f.endswith('.md') and '/notes/' in f else 2 if f.endswith('.md') else 3, f)
    return sorted(c,key=r)[0]
C=collections.Counter(); out=[]
for m in sorted(o,key=lambda m:(m['date'],m['f'])):
    b=m['b']; s=b[11:] if re.match(r'2026-12-\d\d-',b) else b
    if b in KEEP: d,p='kept here','memos/'+b+'.md'
    elif s in NF and NF[s] in ('TransfiniteVeblenFundSys','Wilken2026FundSeq','HardyVisibilitySVO'): d,p='draft filed after repair, provisional',NF[s]
    elif s in NF: d,p='draft not filed','not-filed/'+NF[s]+'.lean'
    elif s in SUP: d,p='superseded',SUP[s]
    elif os.path.basename(m['f'])=='README.md' or b.startswith(('ACTIVE-LANES','PROMPT')) : d,p='no result (inbox administration)','-'
    elif m['cite']: d,p='in the repository, memo cited',best(m['cite'])
    elif m['k']=='disp':
        q=re.search(r'Result:\*\*\s*([^-]{4,60}?)(?= - |\(|$)',m['disp']); ar=re.findall(r'A-R\d+',m['disp'])
        own=[x for x in m['mods'] if len(x)>9 and x!='LogicUnity' and x in m['disp']]
        w=[x for x in ar[:2]+own[:2]]
        d='in the repository, disposition line in the memo'; p=', '.join(w) or ('I1-FRONTIER.md' if 'I1-FRONTIER' in m['disp'] else 'supervisor STEERING/CONTINUE' if 'STEERING' in m['disp'] else 'commits named in the memo, all in the repository' if 'informational' in m['disp'] else 'disposition: '+(q.group(1).strip() if q else m['disp'][:90]))
    elif m['k']=='own': d,p='in the repository, module filed',', '.join(m['own'][:2])
    else: d,p='CHECK','-'
    C[d]+=1
    t=m['title']
    if t.startswith('Disposition'):
        h=[x.strip() for x in re.findall(r'^#+\s*(.+)$',open('/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/'+m['f'],errors='replace').read(),re.M)]
        h=[x for x in h if not x.startswith('Disposition')]; t=(h[0] if h else t)[:160].replace('\t',' ')
    m['title']=t
    out.append('\t'.join((m['f'].replace('processed/',''),m['date'],d,p,m['title'])))
open('../MEMOS.tsv','w').write('file (in processed/)\tdate\tdecision\tplace of the result\ttitle\n'+'\n'.join(out)+'\n')
for k,v in C.items(): print(v,k)
