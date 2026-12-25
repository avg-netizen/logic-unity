t=open('RebUp.lean').read()
a="/-- **The restriction theorem for ξ ↦ β + ξ from least copies, BΣ⁰₂ and WO(ω^(ω²))**, for one well-order, one β and one m. -/"
assert a in t
t=t.replace(a,"/-- **BΣ⁰₂ and WO(ω^(ω²)) give the restriction theorem for ξ ↦ β + ξ**, for all well-orders, all β and all numbers of points of the model. -/")
t=t.replace("least copies of closed tuples (`LeaB`, which is BΣ⁰₂) and WO(ω^(ω²)) give `RebB`","BΣ⁰₂ and WO(ω^(ω²)) give `RebB`")
open('RebUp.lean','w').write(t)
