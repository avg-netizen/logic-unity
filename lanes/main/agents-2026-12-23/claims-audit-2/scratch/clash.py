#!/usr/bin/env python3
# clash.py: full names declared in more than one new RoadCrossRoot module (private declarations left out)
import sys,re,collections
sys.dont_write_bytecode=True
from stmts2 import G,path,decls
from names_mods import MODS
D=collections.defaultdict(set)
for m in MODS:
    L,ds=decls(path(m))
    for d in ds:
        if re.match(r'^(@\[[^\]]*\]\s*)?private',L[d[0]]) or d[1]=='instance' or d[2] in(':',): continue
        D[(d[3]+'.'+d[2]).replace('LogicUnity.CrossRepo.RoadCrossRoot.','')].add(m)
for n,s in sorted(D.items()):
    if len(s)>1: print(n,sorted(s))
