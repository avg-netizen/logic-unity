import re
d='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
a=open('ThirdCall.lean').read(); b=open('ThirdRows.lean').read()
ha='''/-!
# CROSS-ROOT: one call into the recursive class, the count

A call with one result copies rows and then completes rows. The proof for flat ends (`call_bound` in `UniqCalls`) uses flatness to see that nothing is
completed: all copied rows have an even number of entries. Here completions are allowed and counted, by the numbers of entries of the rows alone.

* `Grows a b`: what completions do to these numbers. A row stays; or a row of `n ≥ 5` entries becomes two rows of `n+1` and `n+2`; or more rows, the second of
  8 or more entries. **`M_grows`**: every call under rule 5 is a copy followed by such a change.
* `Tri`: a list with numbers at most 6, except for a 7 after 5, 6. **`Grows.count_from`**: under `Tri` two rows out of three were there before the completions.
* **`call_tri`**: a call into a linked tape with `Tri` ends in at most `3p-7` rows, `p` the number of rows at the start. **`call_two`**: at most `2p-3` rows if the
  end has no row of more than 6 entries.

That the tapes of the class have the property `Tri` is in `RoadCrossRootThirdCallRows`.
-/
'''
hb='''/-!
# CROSS-ROOT: one call into the recursive class, flat or not

* **`class_rows`**: in every tape of the recursive class, at every rank, the rows have at most 6 entries, except for rows of 7 entries that stand after a row of 5
  and a row of 6. The leaves of the class are tapes in the cones of the chain roots, where this is read off the laws of rows (`TR.lawful`, from `FastCone`).
* **`class_call`**: `P` valid with `p` rows, one call with one result from a tape `Q` of the class: `Q` has at most `3p-7` rows. No condition on `Q`, on the rank, or on
  the stability of `P`.
* **`one_call`**: if `P` has rank `ε_f`, `f < ω^ω` or a limit, then `L+7 ≤ 3p`, where `L = 6 + wN eC f` is the least number of rows of the class at `ε_f`.
* `narrow_call`, `third_of_narrow`: at most `2p-3` rows if `Q` has no row of 7 entries, and then `L+16 ≤ 3p` for `L ≥ 22`, the bound of `ThirdOn`.

Not proved: that tapes of the class of rank `ε_f` with `f < ε₀` have no row of 7 entries. Two or more calls are not treated.
-/
'''
strip=lambda s: re.sub(r'\n#print axioms[^\n]*','',s)
a=a.replace('/-! scratch -/\n',ha)
a=a.replace("theorem call_parts {U : Pat} (lk : Linked U) (l6 : 6 ≤ (stem++U).length) (v","theorem call_parts {U : Pat} (lk : Linked U) (v").replace("call_parts lk l6 v h","call_parts lk v h")
a=a.replace("theorem call_two {U : Pat} (lk : Linked U) (l6 : 6 ≤ (stem++U).length) (v","theorem call_two {U : Pat} (lk : Linked U) (l4 : 4 ≤ (stem++U).length) (v")
b=b.replace('/-! scratch -/\n',hb).replace('import ThirdCall\n','import LogicUnity.CrossRepo.RoadCrossRootThirdCall\n').replace("(s.reads g).block.linked l6 v h n","(s.reads g).block.linked (by omega) v h n")
open(d+'RoadCrossRootThirdCall.lean','w').write(strip(a)); open(d+'RoadCrossRootThirdCallRows.lean','w').write(strip(b))
