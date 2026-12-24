import sys
def ed(p,prs):
    t=open(p).read()
    for o,n in prs:
        assert t.count(o)==1,(p,t.count(o),o[:50]); t=t.replace(o,n)
    if 'w' in sys.argv: open(p,'w').write(t)
ed('lanes/main/weak-base/EXPOSITION.md',[("[`nd_gam_prv`, `nd_phi_prv` in `RoadWeakBaseLopSen.lean`; no second reader]. In a model with nonstandard numbers these forms include nonstandard ones.","[`nd_gam_prv`, `nd_phi_prv` in `RoadWeakBaseLopSen.lean`; read by `audit-combined-30`]. In a model with nonstandard numbers the forms and notations include nonstandard ones.")])
ed('lanes/main/mixed/EXPOSITION.md',[("no sequence of Cantor normal forms below ε₀ descends [`nd_eps_prv`; read by `audit-combined-29`].","no sequence of Cantor normal forms below ε₀ descends [`nd_eps_prv`; read by `audit-combined-29`], and no sequence of notations with the Veblen function below φ(1,0,0,0) [`nd_phi_prv`; read by `audit-combined-30`].")])
