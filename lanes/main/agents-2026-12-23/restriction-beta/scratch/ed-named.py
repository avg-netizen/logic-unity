p='../named-strength/NOTE.md'; t=open(p).read()
o="the upper bound of row 10 becomes the same.\n"
assert t.count(o)==1
t=t.replace(o,o+"- **β + ξ is now in Lean, too** (added 24 December): `../restriction-beta/NOTE.md`, `reb_iff`: BΣ⁰₂ + WO(ω^(ω²)) for all β and all m. For row 10, by hand there: the same for each standard m ≥ 2, WO(ω^ω) for m = 1.\n")
open(p,'w').write(t)
