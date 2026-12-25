p='../named-strength/NOTE.md'; t=open(p).read()
o="since the first term bounds the exponents only at its first place. The argument then holds.\n"
assert t.count(o)==1
t=t.replace(o,o+"- **Now in Lean** without S and for ω·ξ, for all m of the model (added 24 December): `../restriction-all/NOTE.md`, `rea_iff`, `reaM_iff`. **For β + ξ the gap is closed by hand**: equivalent to BΣ⁰₂ + WO(ω^(ω²)). The table of row 6, and with it IΣ⁰₂, is not needed for the upper bound; the upper bound of row 10 becomes the same.\n")
open(p,'w').write(t)
