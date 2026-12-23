"""imports.md, section 4 of MODULES.md, from imports.json and try.log"""
import json,re
d=json.load(open('imports.json'));PO=('Main','MainStage','MainBench');f=lambda m:m.split('RoadCrossRoot')[-1] if 'RoadCrossRoot' in m else m.replace('LogicUnity.CrossRepo.','')
un=[u for u in d['unu'] if f(u[2]) not in PO];ok={l.split()[0] for l in open('try.log') if 'errors 0;' in l}
o=['## 4. Imports that are not needed\n',f"The modules have {d['tot']} imports. {len(d['rep'])} are repeated: another import of the same module brings them anyway, so they cost nothing. {len(un)} are not used: the module compiles the same constants from its other imports (the files `Main`, `MainStage` and `MainBench`, which mostly import, are not counted). The ten that bring the most with them:\n",
'| Module | Import that it does not need | Modules no longer loaded for it | of them in the project |\n|---|---|---|---|']
for a,p,m,y in un[:10]:
    assert 'RoadCrossRoot'+f(m) in ok,m
    o.append(f'| `{f(m)}` | `{f(y)}` | {a} | {p} |')
o.append('\nEach of the ten was compiled once without the import, without an error. Nothing was changed: later modules may get something through these imports, so a change needs a build of all that rests on them.')
open('imports.md','w').write('\n'.join(o)+'\n');print(len(un),'unused')
