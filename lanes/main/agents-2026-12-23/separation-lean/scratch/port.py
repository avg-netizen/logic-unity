import re,sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
s=open(R+'lean/LogicUnity/CrossRepo/RoadWeakBaseFiniteEqArith.lean').read()
s=s[s.index('/-! ### Notations -/'):s.index('end\nend LogicUnity.CrossRepo.WeakBase.Feq.Num')]
s=s.replace('(fun _ _ => by rdd) (fun _ _ => by rdd) (fun _ _ => by odd','(.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)) (fun _ _ => by odd')
s=s.replace('(fun _ _ => .var 2) (fun _ _ => by rdd)','(.var 2) (.add (.add (.var 0) (.add (.var 1) .one)) (.var 2))')
s=s.replace('(fun _ _ => .add (.var 0) (.const _))','(.add (.var 0) .one)')
s=s.replace('(fun _ _ => .add (.var 0) (.var 1))','(.add (.var 0) (.var 1))').replace('(fun _ _ => .var 0)','(.var 0)')
s=s.replace('AfF','PfF').replace('AfO','PfO').replace('afr','pfr')
s=re.sub(r'\bAf\b','Pf',s)
s=re.sub(r'\b(afOm|afEx|afCo|afRe)\b',lambda m:'p'+m.group(1),s)
s=s.replace('dCodA','pCod').replace('dcLtA','pcLt')
open(R+'lanes/main/agents-2026-12-23/separation-lean/scratch/port.txt','w').write(s)
