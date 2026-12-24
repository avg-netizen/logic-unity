import sys
def ed(p,prs):
    t=open(p).read()
    for o,n in prs:
        assert t.count(o)==1,(p,t.count(o),o[:50]); t=t.replace(o,n)
    if 'w' in sys.argv: open(p,'w').write(t)
ed('lanes/main/weak-base/EXPOSITION.md',[("One consequence is proved: RCA₀ derives that, if no sequence of canonical codes descends, no sequence of Cantor normal forms below ε₀ descends [`nd_eps_prv` in `RoadWeakBaseLoeSen.lean`; no second reader].","About the conclusion, the well-order of the canonical codes, one implication is proved: RCA₀ derives that, if no sequence of canonical codes descends, no sequence of Cantor normal forms below ε₀ descends [`nd_eps_prv` in `RoadWeakBaseLoeSen.lean`; read by `audit-combined-29`]. In a model with nonstandard numbers these forms include nonstandard ones.")])
ed('lanes/main/mixed/EXPOSITION.md',[("[`nd_eps_prv`; no second reader]","[`nd_eps_prv`; read by `audit-combined-29`]")])
