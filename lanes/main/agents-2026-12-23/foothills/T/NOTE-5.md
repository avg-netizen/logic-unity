# Foothills T, fifth climb: a rule over the ordinals themselves, without marks

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-t5`. Order 1 only; orders 2 and 3, labelled patterns, E and I are not treated. Notation as in `NOTE-4.md`.

## Result

Two rules p(x, y) = y + lab(x), for powers y = ω^a (a ≥ 1) and x < y:

- **M**: lab(ω^c·2 + r) = r for r < ω^c, otherwise 0.
- **N**: lab(x) = x − ω^(log x)·2, the rest of x behind twice its leading power. So lab(ω^c·2 + r) = r for all r < ω^(c+1).

| | Grade |
|---|---|
| **Rule N: the least α > 0 with α ≤₁ β for all β ≥ α is the rank of the word 0 3.** No hypothesis, no marks, no gaps to choose | [Lean] `Rest.place_rest`, `Rest.exists_rest` |
| Rule M: the same equality | "≥" [Lean] `rank_M`; "≤" still [hand], `../L/NOTE-7.md` 3.4 |
| M: what a power loses first, the relation behind the values, codes, ends of blocks | [Lean] `RoadFoothillBaseFree`, `-Zone` |
| M: a map of blocks and labels is an exact copy as soon as the powers keep their relations | [Lean] `Move.move` |
| M: costs of ways without marks; ways of smaller cost lead less far | [Lean] `Way.mn` |

**The question asked was M, and for M "at most" is not proved in Lean.** N is a different rule, chosen because all its blocks look alike. It does give a statement over the ordinals without marks, which was the purpose. With lane D's `RoadFootTermRank.start_term` the rank is the order type of Buchholz's normal terms below D_0 D_2 0 (lane D's theorem, not checked again here).

Modules, all in `lean/LogicUnity/CrossRepo/`: `RoadFoothillBaseFree`, `-Move`, `-Zone`, `-Way` (M); `RoadFoothillBasePins`, `-Rest`, `-RestMap`, `-RestSwap`, `-RestCover`, `-RestCode`, `-RestRank` (N). No `sorry`; axioms propext, Classical.choice, Quot.sound.

## 1. What replaces the marks

- **Mark w** (all labels of the block are passed): the first point S behind the values together with S + 1. Values reach nothing, so a point of the block that reaches a later point lies at S or behind it (`behind`), and S ≤₁ S + 1 (`st_next`). For N, S = ω^a·2. For M, S = ω^a·2 if a is a limit and ω^a + ω^e if a = e + 1.
- **Mark n, end e**: the next power itself. Behind S a point reaches the next power iff its position is a multiple of ε₀ (`pos_end`).
- **Places in the first gap**: positions d with 0 < d < ε₀. Between them ≤₁ is the relation of the order alone (`pos_iff`).

The seven modules of the marked proof:

| Module | Positions changed only | Uses the marks in earnest |
|---|---|---|
| `-Cost` | yes (`-Way`, `-Rest`); w occurs in `sup` only, replaced by `behind` | |
| `-Cover` | | yes: w, n and freely chosen places in `swap`. Replaced by held positions and a minimum (section 3) |
| `-Code` | yes, and shorter (`-RestCode`): the end e becomes the next block, no places are chosen | |
| `-Upper` | yes | |
| `-Value`, `-Eq` | exponents w and e disappear; points that are no powers need codes of their own (`count`) | |
| `-Rank` | not needed: `RoadFoothillsPlaceMod` gives the positions directly | |

## 2. The free zone and the cost table

Yes to the question, with one addition: **the table loses w and also e.** What is left:

 ex(label x) = x, ex(position d) = Λ + d for 0 < d < ε₀, ex(later power, way r) = Λ + ε₀ + V(r).

A way that reaches position ε₀ reaches the next power, and so is a way of the third kind. For M the losses of a power y in its own block are exactly of two forms (`loss`): the first point not reached is y + (s + 1), or y·2 + (α + 2) with α + 2 < ε₀. So nothing is lost first at y·2, at y·2 + 1, or from position ε₀ on.

## 3. The proof for N, where it differs from the marked one

1. **Held positions** (`Pins`). A finite set of positions below ε₀ can be enlarged to a finite set in which no position can be put lower by a map that keeps order and ≤₁ of the order alone (`pins`). So a label is split as (multiple of ε₀) + (rest below ε₀); maps move the multiples and keep the rests.
2. **Coverings are closed under minimum.** Images may be lowered, because reaching a point gives reaching all points before it. In `swap` the new labels are the minimum of three functions: the old labels, the labels read off the copy, and a function that only respects the blocks. This does the work of the marks n.
3. **Block a + 1 is always sent next to the image of block a** (`nb`). This is possible since a successor power reaches nothing.
4. `reach_of_cover`, `code`, `real_reach`, `full_of_real` follow as before. `count` compares with the collapse; points that are no powers ω^c, c ≥ ε₀, get codes below all costs, by their last exponent.
5. "At least" is `Label.rank_label` with the code ω^(log v)·2 + v.

## 4. What is left for M

Exact statement: for R with `ResP (Gr Label.Pow fun x y => y + labM x) R` and α with `∀ ξ < α, 0 < ξ → ∃ y, ξ ≤ y ∧ ¬ R ξ y`, show `α ≤ (ends (start 1)).rank`. By `count` (whose ways have to be read with M's bound on labels) and `Way.mn` it is enough to have, for M, `reach_of_cover` and `code`.

Plan, [hand, sketch], not checked:
- Two more kinds of points: ω^(e+1) + ω^e + s, with s < ω^(e+1), and ω^b·3 + s, with s < ω^(b+1). Both have label 0. Send them to ω^(βe+1) + ω^(βe) + σs and ω^(βb)·3 + σs, with the same σ as for labels. Points ω^b·2 + r keep r < ω^b.
- The code of r moves to block log r + 1, so this block has to be among the used ones, and the parameter b₀ needs a distance of 2 to the images.
- From one kind to a later kind in the same block a point reaches iff its rest is a multiple of ε₀; the start S is the exception. Positions from ε₀ on lead to the next power, so `swap` needs held positions only at the start of a block.
- In `rho` the label of the copy has to be positive; this holds because the value itself lies before u.

I see no obstacle, but the case lists for `F_lt`, `F_P`, `F_free` grow from 3 kinds to 5.

## 5. What could be wrong

- The definition of N is mine. A reader should look at `lN`, `Label.Pow`, `Jump.Gr` and `Jump.ResP`: they are the whole statement besides the rank.
- The rule is defined for x < y only, and only for powers ω^a with a ≥ 1.
- Nothing is claimed about other rules; the proof uses that every label below ω^a has a code below ω^a.

## For the log

Foothills T, fifth climb (lane E). For rule N over the ordinals, p(x, y) = y + (rest of x behind twice its leading power), without marks: the least α > 0 with α ≤₁ ∞ is exactly the rank of the word 0 3 [Lean, `Rest.place_rest`, `Rest.exists_rest`]. For rule M "at most" stays [hand]; in Lean for M: the table of losses, exact copies by names, and costs without marks (`Free.loss`, `Move.move`, `Way.mn`). Marks are replaced by the first point behind the values and by the next power; the cost table loses w and e. Left for M: `reach_of_cover` and `code` with two more kinds of points (`NOTE-5.md`, section 4).
