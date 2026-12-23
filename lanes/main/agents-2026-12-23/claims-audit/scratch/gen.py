#!/usr/bin/env python3
# gen.py: writes Audit.lean (all cited names whose module is compiled in the mirror) and lists the rest.
import re,os
from stmts import G,path,decls
M='/home/other/.cache/logic-unity-olean-mirror/'
extra={'I1':'','I3':'junk_case jstar_target kstar_target','I4':'mbody_rank','G':'nameT_total genC_settles deep_outside','T':'TreeBase.found','W':'canonG_settles','N':'every_nest','M':'small_in small_word translator_restM','X2':'','C':'term_exists','X10':'canon_sub canon_iff rowE_canon rowE_eq_iff','S':'twice_outside','W5':'allW_bounded','D':'nameOfCut_sound','I2':'reader_chain','X9':'plain_top','W1':'accepts_code denotes_code'}
imps=[];names=[];skip=[]
def first_ns(m):
    return re.search(r'^namespace\s+(\S+)',open(path(m)).read(),re.M)[1]
E={'named_ready':'Indices','spend_total':'Feedback','run_move':'Origin','allCode13':'IncInner'}
for gid,ms,ns in G:
    T=[(m,decls(path(m))[1]) for m in ms.split()]
    for n in ns.split()+extra.get(gid,'').split():
        TT=T+([(E[n],decls(path(E[n]))[1])] if n in E else [])
        hit=[(m,d) for m,ds in TT for d in ds if d[2]==n or d[2].endswith('.'+n)]
        if not hit: skip.append((gid,n,'NOT FOUND')); continue
        for m,d in hit:
            full='LogicUnity.CrossRepo.'+(m if m.startswith('Dot') else 'RoadCrossRoot'+m)
            if os.path.exists(M+'scratch/'+m+'.olean'): i=m
            elif os.path.exists(M+full.replace('.','/')+'.olean'): i=full
            else: skip.append((gid,n,'no olean: '+m)); continue
            pre=d[3] if d[3] else first_ns(m)
            q=pre+'.'+d[2]
            if i not in imps: imps.append(i)
            if q not in [x[1] for x in names]: names.append((gid,q,m))
open('Audit.lean','w').write('\n'.join('import '+i for i in imps)+'\n\n'+'\n'.join('#print axioms '+q for _,q,_ in names)+'\n')
open('audit-names.txt','w').write('\n'.join('\t'.join(x) for x in names)+'\n')
open('audit-skipped.txt','w').write('\n'.join('\t'.join(x) for x in skip)+'\n')
print(len(imps),'imports',len(names),'names'); print(open('audit-skipped.txt').read())
