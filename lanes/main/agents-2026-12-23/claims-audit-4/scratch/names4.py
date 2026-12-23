#!/usr/bin/env python3
# names4.py (from claims-audit-3/scratch/names3.py): writes <Out>.lean: a shared traversal over every declaration of the audited modules, and per-name lists for the cited names
import sys,re
# names.py <Out> <group,...|WALK>: groups of stmts2.py; WALK adds the twelve Walk/Run modules
sys.dont_write_bytecode=True
sys.path[:0]=['/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/claims-audit-2/scratch','/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/claims-audit/scratch']
from stmts4 import G,path,decls
OLD={}
SK='WalkRun WalkExec WalkHalt WalkNormal WalkNormalRun WalkLimitRun WalkNameRun WalkParseRun WalkNameQRun WalkAllRun DigitsRun ComposeRRun'.split()
out=sys.argv[1]; use=sys.argv[2].split(',')
mods=[];names=[];miss=[]
def full(m,d): return (d[3]+'.' if d[3] else '')+d[2]
for g,(ms,ns) in G.items():
    if g not in use: continue
    ms=ms.split(); mods+=ms
    T=[(m,decls(path(m))[1]) for m in ms]
    want=[d[2] for _,ds in T for d in ds if d[1]!='instance'] if ns=='*' else ns.split()
    for n in dict.fromkeys(want):
        h=[full(m,d) for m,ds in T for d in ds if (d[2]==n or d[2].endswith('.'+n)) and d[2] not in('O',':')]
        if h: names+=h
        else: miss.append((g,n))
cited=set(n for _,_,ns in OLD for n in ns.split())
walk=[]
for m in SK:
    for d in decls(path(m))[1]:
        if d[2].split('.')[-1] in cited or d[2] in cited: walk.append(full(m,d))
if 'WALK' not in use: SK=[];walk=[]
imps=list(dict.fromkeys(mods+SK))
names=list(dict.fromkeys(names))
with open(out+'.lean','w') as f:
    for m in imps: f.write(f'import LogicUnity.CrossRepo.RoadCrossRoot{m}\n')
    f.write('''open Lean
/-- Visit every constant reachable from the stack once; return the visited axioms. -/
partial def visitAll (env : Environment) (stack : Array Name) : Nat × Array Name := Id.run do
  let mut st := stack
  let mut seen : NameHashSet := {}
  let mut ax : Array Name := #[]
  while st.size > 0 do
    let n := st.back!
    st := st.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => ax := ax.push (`MISSING ++ n)
    | some c =>
      if c matches .axiomInfo _ then ax := ax.push n
      for m in c.getUsedConstantsAsSet do
        unless seen.contains m do st := st.push m
      if let .opaqueInfo o := c then
        for m in o.value.getUsedConstantsAsSet do
          unless seen.contains m do st := st.push m
  return (seen.size,ax)
run_cmd do
  let env ← getEnv
  let mods : List Name := [''')
    f.write(','.join(f'`LogicUnity.CrossRepo.RoadCrossRoot{m}' for m in imps))
    f.write(''']
  let mut total := 0
  let mut all : Array Name := #[]
  for m in mods do
    match env.getModuleIdx? m with
    | none => logInfo m!"NO MODULE {m}"
    | some i =>
      let cs := env.header.moduleData[i.toNat]!.constNames
      let own := cs.filter fun c => match env.find? c with | some (.axiomInfo _) => true | _ => false
      if own.size > 0 then logInfo m!"AXIOM DECLARED in {m}: {own}"
      total := total+cs.size
      all := all ++ cs
  let (k,ax) := visitAll env all
  logInfo m!"modules {mods.length}, declarations {total}, constants reached {k}, axioms reached {ax}"
''')
    for n in names+walk: f.write(f'#print axioms {n}\n')
print(len(imps),'modules;',len(names),'cited names;',len(walk),'Walk/Run names; not in entry modules:',miss)
