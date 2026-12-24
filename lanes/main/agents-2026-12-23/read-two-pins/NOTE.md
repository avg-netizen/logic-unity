# Second reading: rows of E with two fixed low pins, and walls

24 December 2026 · Claude (Opus 5.6), subagent, reader · part of row 5 of `BLOCKED-OPUS56.md` · claim `2026-12-24-1416-claude-opus56-read-two-pins`. No safeguard stopped this work (one pause, by the usage limit). A reading of what is proved; no walls were searched.

Read in full: `RoadClosureETwoPins` (c719ffe) and its note. Not mine: agent E wrote them; author and reader are the same model. The later module `RoadClosureEWalls` was not read.

## Errors and over-claims

**No error in Lean.** S = C stays open, and the note says so. In the texts:

1. **"(P) of A-R1604 at successors cofinal below S is enough" (note, ROADMAP-DETAILS) is not (P).** (P) says: every point below S is the least coordinate of a finite demand; the demand may be realized anywhere, or, in the form used with (L), below S. The hypothesis in Lean says: for cofinally many successors q < S, every point below q is the least coordinate of a demand realized **below q**. This implies (P) at S, in both forms (`gives_P`). The converse is not proved. So a reader who takes "(P) alone is enough" from the text takes too much: that (P) at S gives S = C is *not* proved.
2. **"A sufficient condition for S = C became weaker" (note, verdict) holds only against one of the older conditions.** Against "cofinally many q with `PinnedDownIn q` and `LowerBelow q`" (`stageOne_eq_coreLimit_of_cofinal_lowerCut`), for successors q, the second half is dropped: weaker. Against "(P) and (L) at S" (A-R1604) neither is known to imply the other: (L) is dropped, and (P) is sharpened.
3. **The relation to the restart points of A-R1604 is missing.** Let q be the next point after p. Then **p is a wall if and only if p is guarded and `RelCut q` holds** (`wall_is`). So the theorem on walls also follows from an older one, `stageOne_eq_coreLimit_of_cofinal_relCut_bare` (`from_old`). What is new is the way to `RelCut q`: `PinnedDownIn q` alone gives it at a successor q, where `relCut_of_lowerCut` also needed (L).
4. **ROADMAP-DETAILS, "For one row with two fixed low pins they can be put back":** it does not say what is put back for what, nor that the new pins are at most the old ones. "Below which no row … moves an entry" should be "at or below which".
5. **Note, section 4, `Wall.exchange`:** two hypotheses are missing in the words: the top pair (xₙ, yₙ) stays, and the first entry of the new row is ≤ p or is the old first entry. So the low pins may be exchanged, but not all be left out.

## 1. Definitions

| Name | Definition | Words in the note |
|---|---|---|
| `E n x y` | x₀ < … < xₙ and y₀ < … < yₙ with xᵢ ≤ yᵢ, and every finite set of points below the roof yₙ has an increasing map that fixes the points below x₀, sends yᵢ to xᵢ, has values below xₙ and sends rows to rows | right |
| `PosMap V g` | g is increasing on V and sends rows over V to rows; values anywhere | "positive map", right |
| `Guard p e` | some finite set of points ≤ p contains e, and no positive map of it lowers e | right |
| `Wall p`, `top` | `Guard p p` | right |
| `Wall p`, `still` | in a row with roof yₙ > p, every entry i < n with yᵢ ≤ p has xᵢ = yᵢ. The same then holds for entries with xᵢ ≤ p, and xₙ > p (`Wall.split`) | right |
| `PinnedDownIn q` | every a < q is the least value of one coordinate of a finite demand, taken in a realization whose top is below q | the note calls this "(P)"; see point 1 |
| `Two e₀ e₁ s b` | E 2 (e₀,e₁,s) (e₀,e₁,b) | right |

The first field makes p a hard wall: no point ≤ p reaches past p (`hard`). Points with this field are cofinal below S already (least tops). The open part is the second field.

## 2. `Wall.exchange` and `two_wall`

- **Induction** on the roof c = yₙ. The response to the new row is the identity up to p and the old response f above p. The guard gives p ≤ f p, so the two parts stay in order. A row of the test set with roof ≤ p does not move. A row (a, d) with roof > p is split by the wall into a fixed low part and a part above p; f sends it to a row with roof f(d_k) < xₙ ≤ yₙ, and the induction hypothesis puts the low part back. Correct, with no bound on the width.
- **The condition on the first entry** is used at one place: the response must fix the points of the test set below u₀. If u₀ ≤ p they do not move; if u₀ = x₀ the old response fixes them. All four uses supply it: in the induction step (a₀ ≤ p, or the first entry is unchanged), in `two_wall` and in `Wall.param` (first pin ≤ p), and in no case is it used with less.
- **Against (L).** (L) at B (`LowerBelow B`): in rows with roof < B a fixed prefix may be replaced by any increasing prefix below B that is entry by entry at most the old one. The law of the note is the case of width 2 with two fixed pins (`law_of_L`). `two_wall` is different, not a case: it needs a wall between the new pins and s, has no bound on the roof, and the new pins need not be lower.
- **What is proved of the law** (`cases_done`): from `Two a₀ a₁ s b`, e₀ < e₁ and e₀ ≤ a₀ follows `Two e₀ e₁ s b` if e₁ = a₁, or e₁ ≤ a₀, or some wall p has e₁ ≤ p < s. For e₁ ≤ a₁ this leaves exactly: a₀ < e₁ < a₁ and no such wall.

## 3. `stageOne_eq_coreLimit_of_cofinal_walls`

**In other words** [Lean, `scratch/Own.lean`, `mine`, derived from it]:

> Suppose that for every e < S there is p with e ≤ p < S such that (i) some finite set of points ≤ p contains p, and no increasing map of it that sends rows to rows lowers p; and (ii) in every row with roof above p, every entry with yᵢ ≤ p has xᵢ = yᵢ. Then every finite set F has an increasing map that sends rows over F to rows, fixes the points of F below S, and has all values below S.

- **Hypotheses:** Ω a well-order in which countable sets are bounded (`OmegaRegular`), and walls cofinal below S. Nothing else.
- **Is it S = C in other words?** Not by what is proved. One wall p < S gives the row E 1 (e,S) (e,C) for all e ≤ p (`Wall.param`), and S = C is this for all e < S. The other direction, S = C gives walls cofinal below S, is not proved here and I found no such theorem. By form a wall says more: it speaks about all rows with a roof above p, also those with roof below S.
- **Is it impossible for a simple reason?** I found none, and no refutation. What stands against walls: under a normal measure some row with roof below S moves an entry (`exists_moving_row_below_stageOne`), so no p between that entry and the roof is a wall. Such stretches exclude walls inside them only. If (P) holds below S, each moved entry has bounded stretches, but this gives no p outside all of them. So the condition is open in both directions.
- **ε₀·ω+2** is proved to be a wall by the same definition, `Wall` on the ordinals, through `wall_of_pinnedDownIn` and the older theorem `pinnedDownIn_eps0_mul_omega_add_three`.

## 4. `…_of_cofinal_pinned`, `…_iff_two`

- `wall_of_pinnedDownIn`: at the next point q after p, `PinnedDownIn q` gives a guard ≤ p for every a ≤ p (`local_guard`), and `wall_of_guards` then gives a wall. Correct. The successor is needed for "≤ p". That this is not (P) itself is point 1 above.
- **`stageOne_eq_coreLimit_iff_two` follows from the known form with one pin** (`stageOne_eq_coreLimit_iff_forall_E1`) and `one_iff_two`, a fact about single rows: for p above some point, the row with the pin p holds iff the rows with the pins q, p hold for all q < p. From left to right this is adding a lower pin (`E.param`); from right to left one takes q as the greatest point of the test set below p. Nothing about S is used but S ≤ C and the row at the least point. So it is a rewording of the known form, and gives no new information on S = C; the note does not claim more.

## 5. Texts, old and new

**`ROADMAP-DETAILS.md`, CLOSURE, "Tried"** (each old passage occurs once)

- Old: "For one row with two fixed low pins they can be put back, except if the new second pin lies strictly between the old ones and no wall lies from it up to the high entry; a wall is a point that is guarded by points up to itself and below which no row with a higher roof moves an entry."
- New: "For one row with two fixed low pins a₀ < a₁ and the high pair (s, b): the pins may be replaced by e₀ < e₁ with e₀ ≤ a₀, e₁ ≤ a₁, except if a₀ < e₁ < a₁ and there is no wall p with e₁ ≤ p < s. A wall is a point p that no positive map of a certain finite set of points up to p lowers, and such that no row with a roof above p moves an entry at or below p; equivalently, p is guarded in this way and the next point is a restart point (`RelCut`) of A-R1604."

- Old: "Walls cofinal below S give S = C, so (P) of A-R1604 at successors cofinal below S is enough, without (L); whether there are such walls is open (`RoadClosureETwoPins` [Lean], N:closure-e-two-pins, no second reader yet)."
- New: "Walls cofinal below S give S = C. So it is enough that for cofinally many successors q < S every point below q is pinned by a demand realized below q, without (L); this is more than (P) of A-R1604, and that (P) alone is enough is not proved. Whether walls are cofinal below S is open (`RoadClosureETwoPins` [Lean], N:closure-e-two-pins, second reader N:read-two-pins)."

**`OPEN-TARGETS.md`, section 4** (my draft, changed there; the words on walls by the second reader are right)

- Old: "(`stageOne_eq_coreLimit_of_cofinal_walls`, our own, no second reader yet)"
- New: "(`stageOne_eq_coreLimit_of_cofinal_walls`, our own, checked N:read-two-pins)"

**Note of `closure-e-two-pins`** (not mine, not changed): points 1, 2, 3 and 5 above.

## Files and checks

`scratch/Own.lean`: exit 0, no `sorry`, at most propext, Classical.choice, Quot.sound; it only recombines theorems read or older ones. `scratch/kernel.log`: `leanchecker` on `RoadClosureETwoPins`, exit 0. Read as statements only, not their proofs: the theorems of A-R1604 and A-R1606 used for comparison, `stageOne_eq_coreLimit_iff_forall_E1`, `stageOne_E1_coreLimit_bot`, `pinnedDownIn_eps0_mul_omega_add_three`; there I rely on Lean. The subcase table in section 3 of the note has one line marked [hand] ("two lines"); I did not check it.
