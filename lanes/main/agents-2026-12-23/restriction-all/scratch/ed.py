t=open('ReaBox.lean').read()
a=t.index("# WEAK BASE: the argument"); b=t.index("-/\n",a)
t=t[:a]+'''# WEAK BASE: the argument with boxes, for any measure

**`box_no`**: let E be a linear order of the model such that the names over E are a well-order, that is WO(ω^E). A sequence v lies in a box a; each box has a measure in E; and if a box contains v_n and a later v_k, then v_k lies in one of finitely many boxes with smaller measures that are computed from the box and v_n. This is impossible.
The proof keeps a finite list of boxes, those with larger measures first. When v_n is read, one box that contains it is replaced by the boxes with smaller measures (`step_box`); then the list of the measures descends as a name over E. That every later v_k lies in a box of the list is a Π⁰₁ statement, and is proved by induction. `dickson` is a case of this argument.
'''+t[b:]
open('ReaBox.lean','w').write(t)
t=open('ReaLow.lean').read()
t=t.replace("* **`rea_iff`**, **`reaM_iff`**","* **`reaM_low`**: the same for the level with ω·ξ. There the numbers s are fixed exponents of the world, different tuples have different types (`canM_uniq`), and the last point is not needed.\n* **`rea_iff`**, **`reaM_iff`**")
open('ReaLow.lean','w').write(t)
