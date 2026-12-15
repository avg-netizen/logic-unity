# G35: what a genuine limit splice would have to prove

The checked clipping/condensation obstruction does not rule out adjoining a **new limit endpoint**. A coherent family that fixes below a and always sends a to the same b can have disjoint source caps e_i<b. At a limit the new cap can be the shared pin only when sup_i e_i=b. In particular arbitrary wide disjoint examples at unrelated critical heads do not supply the needed family.

## Exact logical requirement at the new cap

For an ordinal cap e, form the open canonical diagram on Iio(e) with its ordinary row relations. Expand it by relations S^e_k on finite tuples below e:
```
S^e_k(x_1,...,x_k) iff Fact [x_1,...,x_k,e] 1.
```
A strictly increasing map f:Iio(e)→Iio(c) extends with e↦c to an elementary map in the high closed view **iff** it is elementary between these two expanded open diagrams. Forward: relativize formulas to points below the named cap; S^e_k is the step-one relation with the named cap appended. Reverse: split each quantifier into the open part and the greatest point, and translate by formula induction with the variables assigned to the greatest point marked. For order and equality, atoms involving the greatest point simplify. A row involving the greatest point is false unless it is the unique final pin and the step is one; the surviving case is precisely S^e_k. All other rows are the unchanged open relations. In the low view the cap colors are empty.

Thus a coherent union of open maps has to preserve the **full expanded elementary type**, not just the open language or a few positive rows ending at the cap. A sufficient union argument would place a cofinal system of restricted maps inside elementary substructures of these *final* expanded open diagrams, on both sides, and then apply Tarski–Vaught. The original closed clips do not themselves form an elementary chain (the cap is always the greatest point). This identifies a missing mechanism rather than claiming one from arbitrary countable condensation.

## Positive control in pure order only

Let ρ=ω^ω. On [0,ρ·2] fix everything below ρ and send ρ+t to ρ·2+t for t≤ρ, into [0,ρ·3]. This map is elementary in the language of order. For each finite tuple, corresponding gaps are isomorphic except those with an additional copy of ρ appended in front of their common remainder. Those gaps are equivalent for every finite number of Ehrenfeucht–Fraïssé rounds: for r rounds, ordinals with the same remainder below ω^r after a nonzero multiple of ω^r are r-equivalent. The criterion follows by induction, splitting at a chosen point and matching the remainder modulo ω^(r−1) and whether its prefix has a nonzero such block, with one full ω^(r−1) block available for the suffix before the common remainder. A named greatest point is matched separately.

Each restriction to cap ρ+ω^i is disjoint: its first image remains ρ·2. Adjoining the new limit source cap ρ·2 makes the first image equal the source cap, with target cap ρ·3. This proves the limitation of any blanket limit-union no-go in pure order. It does **not** establish a native suitable fact: preservation of the canonical open rows and the expanded step-one cap types is exactly the missing step. This note is a paper criterion, separate from the Lean-checked clipping and exact-condensation results.