import sys
def ed(p,prs):
    t=open(p).read()
    for o,n in prs:
        assert t.count(o)==1,(p,t.count(o),o[:50]); t=t.replace(o,n)
    if 'w' in sys.argv: open(p,'w').write(t)
ed('lanes/main/weak-base/EXPOSITION.md',[("[`nd_gam_prv`, `nd_phi_prv` in `RoadWeakBaseLopSen.lean`; no second reader]. In a model with nonstandard numbers these forms include nonstandard ones.","[`nd_gam_prv`, `nd_phi_prv` in `RoadWeakBaseLopSen.lean`; read by `audit-combined-30`]. In a model with nonstandard numbers the forms and notations include nonstandard ones.")])
ed('lanes/main/mixed/EXPOSITION.md',[('[`nd_gam_prv`, `nd_phi_prv`; no second reader]','[`nd_gam_prv`, `nd_phi_prv`; read by `audit-combined-30`]')])
