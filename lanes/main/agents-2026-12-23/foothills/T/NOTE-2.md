# Foothills T, second climb: labels are lowered (lane E, 26 December 2026)

Order 1 only. Orders 2 and 3, labelled patterns, E and I are not treated. Notation as in `NOTE.md` and `../L/NOTE-7.md`. Grades: [Lean] = library module, axioms propext, Classical.choice, Quot.sound; [hand] = no second reader.

| Result | Grade |
|---|---|
| Lowering of labels for the rule M on named points (section 1) | [Lean] `lower_labels`, `lower_copy`, `lowering`, `loss_label` |
| The same base has at least one collapse | [Lean] `marked_collapse`; order type by hand |
| The hypotheses are met | [Lean] `lowering_met`, `power_all`, `exists_gap` |
| The same for M itself, on the ordinals | [hand], by names, as before; the Lean proof does not cover it (section 3) |
| M_D, labels of sort 0 | not by this proof (section 4); still [hand], by names |
| A label read off normal forms is seen soon or never | [Lean] `soon`, `short` |

## 1. The statement

**The base** (`RoadFoothillBaseBlocks`). Block a has, in this order:
- the power v a 0 and the values v a x for labels x < a;
- a mark w a;
- free points z a x d, x ≤ a, where d runs through an order G; the points z a x ⊥ with x > 0 are the *codes* of x, and they are free too;
- a mark n a.

The relation: p(c, v a 0) = v a (lab c) for free points and end marks c of lower blocks. Each mark is joined to its block, and powers can be recognized. G is the order type of the least κ > 0 with κ ≤₁ ∞ over the order alone (`exists_gap`).

So this is M with names in place of ordinals, and with marks (section 3): a value is seen together with each lower code of its label, and nothing at a code tells whether its label is new.

> **`lower_labels`.** Let the power z of block ζ reach a value γ = v c s with s ≥ ζ. Each finite set of points up to γ has a copy with the same order, the same P and the same ≤₁, in which all labels are < ζ, the points below z stay, no label below ζ changes, and all points are < γ.
>
> **`lower_copy`.** So it has such a copy below z.
>
> **`lowering`.** So z reaches all further values of block c, up to the mark w c.

`loss_label`: if z loses among the values of a block, it is at a label < ζ. This is the statement of outpost 1, and a little more: not only γ + 1, but all values over the same power.

> **`marked_collapse`** (`RoadFoothillBaseMarked`). If a power of this base reaches everything, the closed terms 0 and ϑ(Ω·e + s) have values below it, strictly increasing.

So over one and the same base there is at least one collapse, and no label ≥ z is left in a loss of z among values. By the order type of the terms (by hand, as for `rule_M`) the place is at least BH.

**No hypothesis is missing for this base.** Two that could have been expected follow from "z reaches γ":
- ζ is a limit (`room'`), so there is room for the lowered labels;
- a code can take any smaller label, because all codes reach exactly the end of their block (`Q_c`).

## 2. The proof

1. *First change.* Leave all powers where they are and send the labels ≥ ζ below ζ, in order. Every point stays or goes down, so ≤₁ is kept in one direction. In the other it can fail: a power e > z that loses at a label t with ζ ≤ t < e may now reach a lowered label. So e must go down as well. A lowering that moves only labels is not exact, and the proof in `../L/NOTE-7.md`, 3.2, does this through the names ("evaluated again").
2. *Least covering* (`least`, after lane F's `exact`). Among all changes of names that keep ≤₁ in one direction take a least one. If a power p reaches u after the change but not before, exchange the piece [p, u) for a copy below p (`swap`).
3. *The exchange is the difficult part.* A copy knows the label of a code only if a later power of the piece shows it. The codes in the last block of the piece are not seen by any power, so the copy may give them labels that do not fit. They are named again: the new label is the smaller one of the old label and the new block. This is allowed for one reason: a power that reaches a code reaches the whole block (`code_end`). So if q in the piece reaches such a code, then so does p, and p would reach u already before the change.
4. The least covering is exact, and all its points are < γ. So z ≤₁ γ copies it below z.

Lane F's observation did save the harder half: only one direction has to be kept by hand.

## 3. M on the ordinals: what the Lean proof does not cover

The base above is M with three changes. The first two matter for the proof.

1. **Marks.** w a and n a are joined to the power of their block. So it can be seen that a code lies in the block of a given power. In M no point shows this: a copy may put a power h into one block and its code into a later one, with a label that is too great for the block of h. Step 3 uses the marks at this place (`ρle` in the proof of `swap`).
2. **The first gap.** In M, if h is a limit of powers, then h + Λ(h) = h·2, and the code of r is the r-th free point. For r < ε₀ a power can reach the code of r and not the next points, so `code_end` fails for these codes. With c·3 + r in place of c·2 + r this would not happen for blocks h ≥ ε₀.
3. **Only named points.** This is no loss for finite sets that are closed under names.

The marks show no label and do not say whether a label is new. One collapse remains with them (`marked_collapse`). So they should not change the place [conj]. For M itself the lowering stays [hand], by the names of `../L/NOTE-7.md`, 3.2; I found no error there, and point 1 is what a reader should check first: that the names can be evaluated again *with each code in the block of its power*.

## 4. Sort-0 labels of M_D: where this proof stops

The first change works as before: sort-0 labels ≥ c go below c, everything else stays. The exchange does not work.

Take a block [d, d⁺) of D in it p < q₁, where q₁ loses at a sort-1 label t with p ≤ t < q₁. The order of p, t, q₁ is seen at d⁺. If the piece [p, u) with u ≤ d⁺ is exchanged, the copy does not see this order, as no point below d⁺ shows it. By section 1, inside the block, t may even go below the new p. For codes in the last block the way out was that the reach is total there. Here q₁ loses at t, so t cannot be named again freely.

So the copy is the wrong tool inside a block of D. The proof in `NOTE.md`, 3.2, does not use it: it takes the new p as ⟨γ, b⟩, the least power above b with the right reach, and names t and q₁ over it. That needs that every point of the block has a name, and that order and ≤₁ depend only on names. I found no error in it, but it is not covered by the Lean proof, and it is the place to check first for the upper bounds of M_D. Its grade stays [hand].

## 5. Rules read off normal forms: seen soon or never [Lean]

`RoadFoothillBaseShort`. Write each ordinal with 0, ω^a + b and ε-numbers. T(x, y) is *read off normal forms* if it does not change when the ε-numbers in the names of x and y are replaced by others in the same order. Read T(x, y) as "the label of x is shown at y".

> **`soon`.** Let T(x, y₀) hold for one y₀ beyond an ε-number > x. Let μ have infinitely many ε-numbers between x and μ. Then T(x, y) holds for some y between μ and the second ε-number after μ.

*Proof.* Keep the ε-numbers ≤ x in the name of y₀. Send the greatest one to the next ε-number after μ, and the others to ε-numbers between x and μ. ∎

> **`short`.** A class read off normal forms and unbounded has a point between μ and the second ε-number after μ.

**What this answers.** In a rule read off normal forms, a label is shown only before the next ε-number, or again and again, at distances of at most two ε-numbers. A tie that is first seen at the end of a long block cannot occur. So:
- For M_D with D read off normal forms, the next point of D above Ω is < ε_{Ω+2}. By the count of `NOTE.md`, section 4, the place is at most ϑ(ε_{Ω+2}) [hand], and D = the ε-numbers reaches this. The second full collapse needs a class that normal forms do not give.
- ≤₁ does not help to define such a class *inside the rule*: P is fixed before ≤₁ is built, so ≤₁ can decide which points use a tie, but not where a label is shown.

**What stays open.** Not all rules have the form M_D. In y + x every label is shown at every later power, and the depth is ∞. I know no rule read off normal forms with finite depth ≥ 2 and long blocks, and `soon` excludes the one way that was found in the first climb. Whether there is a gap for *all* such rules, between one full collapse and depth ∞, is not decided [conj: there is].

## What could be wrong

- In the Lean part: only whether the base is the right one. Two checks: codes of one label look the same in all blocks (`Q_c`, `Q_z`), so a new label is not marked; and all codes below a power count, so that a value is tied to parameters.
- The upper bound BH itself is not in Lean: names and their order (`../L/NOTE-7.md`, 3.3 and 3.4) are still by hand.
- Section 3: whether the marks change anything.
- "At most ϑ(ε_{Ω+2})" uses the count for M_D, which rests on section 4.

## For the log

- 08:25–09:10. No safeguard stop. Nothing refused.
- Dead ends: (a) a base without free points of limit order: a label that is new at a limit place is always a source, so it can be recognized there; all codes must have the same long zone behind them. (b) To lower only the label s of γ, a little: this is exact if s is a limit and nothing loses near s, but it fails for s + 1 when a power loses exactly at s.
- `collapse_loc` and `closed_loc` repeat the proofs of `Label.collapse` and `Label.closed` with the weaker hypothesis `Loc`; the old modules are unchanged.
- `region` (of `RoadFoothillBaseRegion`) needs relations with x < y strictly; the marks were chosen for that.
