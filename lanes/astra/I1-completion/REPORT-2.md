# I1-completion, run 2

**Ranking even k = 2 would prove rank existence for Qi's p_BO.** I proved
`Floor.bo_necessary` for every k ≥ 2. The key is an exact replacement
for p_BO by a five-row limit F, with the same rank at every ordinal
(`Floor.floor_bo`). This does not assume either pattern ranked. I have
no converse from p_BO to the repeated-pair family. The case k = 0 is
the successor of the base and k = 1 is run 1's `root_pair_ranked`.
The cases k ≥ 2, p_BO and general I-1 remain open.

Other results include the full stage formula and two subsequent calls,
rank-preserving reattachment of a completed block with one extra insertion,
a ranked family with two consecutive roots, and removal of the six-entry
step-2 row throughout the p_BO problem. All of these results are in Lean.

I use one-based addresses. A pair (b,c) at i means (b,c,i,i+1)/1.
`Ranked P` means existence of a raw rank. `Below P Q` means every raw rank
of Q gives a raw rank of P at most that large. The results concern
rank existence and comparison only. No ordinal notation for p_BO follows.

## Why the second pair already brings in p_BO

Write F for base, root 3, (2,3,4,5)/1, (0,1,2,3,5,6)/3. In the
first M at k = 2 the first completed face is precisely this last row
of F. F is therefore a stable prefix of that child. For k > 2 first
pass to the stable prefix with two pairs, then take its M step.
`Floor.necessary` uses `below_prefix` twice and `below_moves` once.
This argument uses prefix comparison, so it does not assert that the
literal path from every k visits F.

Let `bare n` be base and n blocks consisting of root i and pair (2,i)
at successive i = 3,5,7,… . These pairs point to **different roots**.
Let `paired n` be Qi's four-row prefix and n such blocks starting at 5.
The only difference between `paired n` and `bare (n+1)` is slot 4,
respectively (0,1,2,3,4,5)/2 and (2,3,4,5)/1. I prove

```lean
theorem paired_iff (n : ℕ) (α : Ordinal.{0}) :
    HasRankRaw (paired n) α ↔ HasRankRaw (bare (n+1)) α
```

The proof below works even when this discrepancy gets copied many times.
Now `spread` and `Named.E_bo` give a cofinal comparison. Put d = 2^(m+1).

| Limit | Child at m+1 | Equal-rank representative |
|---|---|---|
| F | bare d | bare d |
| Named.bo | paired d | bare (d+1) |

The bare patterns form an increasing chain of stable prefixes.
Since d ≤ d+1 ≤ 2d, the child from either side is bounded by a
child on the other. Taking suprema proves both `floor_below` and
`bo_below`. Rank uniqueness gives `floor_bo`. In particular the
shift by one in `paired_iff` matters even though it vanishes at the
supremum. See [Floor](../../../lean/LogicUnity/Lanes/AstraA7/Floor.lean)
and [BO](../../../lean/LogicUnity/Lanes/AstraA7/BO.lean).

## Erasing six-entry step-2 rows

Mark every row of length six and step two. `shrink` drops its first
two names and sets the step to one. `project` does this simultaneously
at every mark, preserving addresses. Three facts make the proof work.

1. **Completion commutes.** The third entry from the end and suitability
   are unchanged everywhere. So every predecessor chain is identical.
   Nonempty completion at a suitable row produces only steps ≥ 3.
   Shifting later addresses commutes with dropping the two names.
   Thus the entire descending sweep commutes on valid tapes, even
   without the protection condition below. This gives the forward
   successful M simulation for an unmarked terminal, including calls
   with completion. E also commutes for an unmarked terminal by
   `project_E`.
2. **Protect two addresses.** In `Safe` every mark must end a triple at
   c,c+1,c+2 with explicit names (a,b)/1, (a,b,c)/2, (a,b,c,c+1)/2,
   omitting each owner and successor. All later rows omit c+1 and c+2.
   The zero-based index in `Three` is i = c+1. A later copy cannot cut
   this triple at either internal boundary. New copies have consecutive
   owners and retain the omissions by order and injectivity. For the old
   triple, moved names below the cut take their images from the quiet
   terminal. Names fixed below its head either precede the protected
   addresses or come from rows already quiet. A later completion chain
   cannot enter the protected addresses from above, and predecessors
   below them cannot climb back. The middle row itself needs no
   completion since pred(c) = b. An earlier insertion shifts the whole
   triple together. `Guard` checks these claims, including preservation
   through the auxiliary copy steps of E.
3. **Reflect the case and contract.** For an unmarked terminal the two
   names dropped from any copied mark are still tested for clearance by
   the pair at c in the very same interval. Thus deletion agrees too.
   A terminal mark has case M and copies [c,c+1), replacing itself
   exactly by its four-entry projection. This consumes zero calls on
   the projected side. The replacement is unmarked. Rank induction in
   both directions now gives `transfer` under `Ok` (valid, stable, Safe).
   The initial Qi family satisfies this condition with its sole mark
   at address 4.

Dropping the omission requirement breaks the contraction argument.
`Stages.split_witness` appends (3,4,5,6)/1 to `Named.prefix4`.
This valid stable pattern copies address 4 alone. The resulting
(0,1,2,4,5,6)/2 at address 5 has an M child of length 6, while
shrinking in place gives length 5. This refutes that simulation step.
It says nothing about inequality of the two ranks.

## Attaching a completed block

[Packets.lean](../../../lean/LogicUnity/Lanes/AstraA7/Packets.lean) builds with standard axioms.
For a successful ordinary copy over a stable prefix Z, `plan Z t i w` looks up
the source of the copied image w at zero-based offset i−|Z|. It returns the
insertion list in Z for the new gap if the old gap high is moved, else [].
`attach` ignores this list on nonsuitable rows. On a suitable row it emits
all the even faces and final odd face (or the unchanged singleton), then
shifts the recursively completed tail by the **new** length above address
i+1. References to i+1 keep the first face. Internal references to other
faces already present in the original block are ordinary addresses in
their own right. This is an equality for M, without a rank transfer claim.

`render` proves this by splitting the descending sweep, using prefix locality
for each successive read. `prior` discharges the old prefix. `M_attach` uses
Band.copy_schedule. A second attachment may recompute a different length.
Transporting the old list instead requires Band.mirror_iff (all observed
links including the stop), order on inserted names for sorting and correct
mapping of the fresh addresses. Mirroring a call also needs matching case,
copy interval and clearance. Band.attachment_obstruction rules out deducing
the link condition from stability, validity and an internal cut.

In the example from [A-R742](../../../tracks/A-reflection-algebra/notes/A-R742.md),
[4,3,2] would map to [5,3,2], but the actual chain interior is [5,2].
Precisely, both patterns must be valid with l < h ≤ |P| and
f(l) < f(h) ≤ |Q|. Under these hypotheses chain transport is equivalent
to commuting with the thresholded predecessor `nextIn` at every x in
h :: inserted P l h. This checks a stop as well as positive links.

[Reattach](../../../lean/LogicUnity/Lanes/AstraA7/Reattach.lean)
gives a rank-preserving instance with changing chain length.
Take the entire `compBlock` of (u,v,b,c,c+1)/2 with increasing insertion
list T, followed by q+1 pairs (b,c). Assume c = |H|+1 ≥ 3, every
name in [u,v]++T is below b < c, and the whole input with prefix H
is valid and stable. Set n = c+|T|+1+q. Retain the input without its
last pair. Attach the entire packet of (u,v,c,n,n+1)/2 with list
T++[b], then q pairs (c,n). This is exactly one M step, hence preserves
rank at every ordinal. The newly computed insertion at the copied odd
row is [b]. `packet_eq` identifies the resulting concatenation of old
and new faces as one packet. This proves a family of actual attachments.
A transfer theorem for arbitrary changes of context remains open.

## The repeated pair formula

[Stages.lean](../../../lean/LogicUnity/Lanes/AstraA7/Stages.lean) builds with standard axioms.
For k pairs put a(j)=3+jk, b(0)=2, b(j+1)=a(j). Let L(0)=[0,1]
and L(j+1)=L(j)++[b(j)]. The stage j block starts at c=a(j), with
b=b(j), L=L(j). Including the owner and successor, its rows are

* for each 0 ≤ m < j in order, L.take(m+3) ++ [b] ++ range'(c,m+2), step m+3
* L ++ [b] ++ range'(c,j+2), step j+2
* k−j pairs with explicit names b,c.

The preceding history consists of the base and each earlier block with
its last pair dropped, hence k slots apiece. This is the run 1 formula
with the initial 2 moved into b at stage zero. `grow` proves the transition
even for arbitrary L of the right length below b and any history of the
right length satisfying the stated validity and stability hypotheses.
The first face at c points to b (also when j=0). Stability of the old
odd row gives pred(b) ≤ last(L). Hence the new list computed in Z is
exactly [b]. Its two faces extend the old j translated even faces, and
the following pairs shift one slot. `stages` carries validity and stability
through the entire induction. At j=k the terminal has **width 2k+5
and step k+2**. `terminal` also proves pointwise rank equivalence,
including k=0.

## One more root in the history

[TwoRoots.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoRoots.lean)
builds with standard axioms. Any valid four-entry history X over base,
then roots z and y=z+1, then (2,y,y+1,y+2)/1, is ranked. The first
two M steps use AstraA2.PairMoves. The translated root is terminal,
so AstraA6.shifted_successor_boundary gives a third M step to a literal
pointer. Over base++X the resulting word is root, root, ptr y, pair
(y,y+1), the translated pairs from X, ptr (y+2). All names in the word encoding
are local, so tail_ranked applies. This also covers X empty.

## The next wide call and its completion

[Return.lean](../../../lean/LogicUnity/Lanes/AstraA7/Return.lean) builds with standard axioms.
For k=j+2 put x=a(j), y=a(j+1), z=a(k), n=z+k. The wide cap
copies exactly [x,y). Write U=L(j)++[b(j)]. The terminal is
U ++ [x] ++ V ++ [n,n+1], where V=[y]++range'(z,k). Each coordinate
of U maps to its corresponding coordinate of V. The interval goes to
[n,n+k). Thus the output over the old prefix below the cap is a
j-packet of the same form with L'=V.dropLast, b'=n−1 and c'=n,
then the pair (n−1,n). The new gap (n−2,n−1) is consecutive.
The next pair fires `grow` again. It leaves the j-packet and appends
a (j+1)-packet with L=V, b=n and c=n+k−1. This is `after j`.
`two_more` proves the literal M result at the wide call, the full
k+2 steps, and equivalence at every ordinal.

`Return.single_even` proves that the new terminal reads [n−1,n),
the final even face of the stage k packet, and that the call is nonaffine.
In particular dropping the even faces while retaining just the odd row
and its chain would erase the very next source. Its head is y. The
move sends y to n and z to n+k−1, so affine closure does not apply.
This family retains the old odd rows and head-2 pairs, outside AstraA8.Clean
and the local A-R732 word hypothesis. No rank induction follows just from
the smaller new packet.

For example at k = 2 the terminal after four steps is
(5,7,8,9,10,11,12)/3. It reads [8,9), with image
(0,1,2,3,9,10,11,12)/4. The copy of just one face breaks the
whole-packet hypothesis of `reattach`. The difficulty persists at the
limit. `Floor.controls` checks that eight M steps lead to the 11-row
`limit2`, whose rows after F are

```text
 6   (0,1,2,3,5,6,7)/3
 7   (0,1,2,5,7,8)/3
 8   (0,1,2,3,5,7,8,9)/4
 9   (5,7,8,9,10)/2
10   (5,7,8,9,10,11)/3
11   (0,1,2,10,11,12)/3
```

The first positive E duplicates row 10. Its initial names 5,7,8
prevent treating it as a pointer, and 8 addresses the earlier even
face. The translated five at 9 is still present. Thus even success
at the wide step does not reduce the remaining history to a local word.

## The first limit for Qi

Use the [uniform trace](../../../lean/LogicUnity/Lanes/AstraA6/FirstLimitTrace.lean)
from `paired n` to `OpusA6.L n` in 3n+4 M calls for n ≥ 1.
[Limits](../../../lean/LogicUnity/Lanes/AstraA7/Limits.lean) proves that
`bare (n+1)` reaches `project (L n)` within that bound. It really is a
limit, has no six-entry /2 row, and has exactly the same raw ranks as
`L n`. This gives an exact test for rank existence.

```lean
theorem first_limit_test :
    Ranked Named.bo ↔ ∀ n : ℕ, Ranked (project (L (n+2)))
```

Here it is important to distinguish two starting indices.
[L 1 is ranked](../../../lean/LogicUnity/Lanes/AstraA6/FirstLimitRanks.lean)
by `firstLimit_one_rank`. Qi's first positive E child is `paired 2`.
It reaches L 2 in ten calls. Its projection `bare 3` reaches the
17-row projected L 2 in **nine** calls (`controls`). This limit is
different from the 11-row limit above.

The two-root shortcut fails here. After two calls from `bare 3`,
address 12 carries (7,8,9,12,13)/2. Address 13 carries the pair
(9,12) and immediately copies that five before it can become terminal.
The new gap (8,12) reads 12 → 9 → 8 and inserts [9]. The two faces
have explicit names (7,8,9,12)/3 and (7,8,9,12,13)/3. At the limit
translated fives remain at 10,12,15 and translated six-entry /3 rows
at 13,16. The later pairs explicitly use the translated addresses.
The protection argument for /2 marks cannot eliminate those fives.

What remains for this first positive branch is **rank existence**
for the projected L 2. Equivalently, `first_open` combines the new
transfer with [OwnerWindowRank](../../../lean/LogicUnity/Lanes/AstraA6/OwnerWindowRank.lean).
For every m and every c in `WindowChoices (2^(m+1)-1)`, one needs
a rank for `firstLimitOwnerBoundary 1 m c`. Their iterated supremum
is the required rank. This is one exact boundary at which to resume
the argument. For all of p_BO the higher projected first limits
are also required. The /2 discrepancy is discharged throughout.

## Evidence and next step

From the repository root run

```sh
python3 -B lanes/astra/I1-completion/check2.py
```

This uses the literal `blp.py` calls. It checks every stage through
k+2 for k = 2,…,32, the small examples above, and agreement at every
step of the projected first-limit trace for n = 1,…,24. I conjecture
that **exactly one** M step contracts in every positive trace, giving
3n+3 calls on the projected side. All 24 traces did so. Lean proves
the upper bound 3n+4 uniformly and checks the nine-step example.
I still expect rank existence for the repeated-pair family, but the
stage calculation gives no decreasing measure for it. Finite traces
supply no evidence about unbounded limit choices.

**Single next step.** At projected L 2, try to prove closure under
copying a translated five followed by a pair that names its owner,
as at 12–13 above. Use a predicate on tail transformations quantified
over ranked continuations which can name the first even face. Require
the predicate to survive recomputing the gap in the new prefix and
then selecting that face alone. The one-face read at k = 2 is a small
test of this condition. A predicate quantifying only over continuations
that preserve whole packets would miss that read. I would try this
before pursuing exact trace lengths.

## Build and axiom check

From `lean/` the three module targets are

```sh
lake build LogicUnity.Lanes.AstraA7.Reattach
lake build LogicUnity.Lanes.AstraA7.TwoRoots
lake build LogicUnity.Lanes.AstraA7.Cut
```

All succeeded. They cover the twelve new modules below. I also imported
the three targets together and ran `#print axioms` on all 70 new public
theorems. 48 use propext, Classical.choice and Quot.sound, 15 use
propext and Quot.sound, six use propext alone, and one uses none.
There is no sorry or native_decide in the new proofs. The filed
Moving and Band modules are unchanged.

## Exact Lean statements

The following are the public theorem headers copied in their module
namespaces, with proof terms omitted. Links give definitions and private
lemmas. `R` abbreviates `Row × ℕ`. All namespaces below are relative to
`LogicUnity.Lanes.AstraA7`.


### [BO.lean](../../../lean/LogicUnity/Lanes/AstraA7/BO.lean) in Floor

```lean
theorem pair_info (n : ℕ) :
    Valid (paired n) ∧ Safe (paired n) ∧
    (∀ i, i<(paired n).length → mark (read (paired n) i) → i=3) ∧
    project (paired n)=bare (n+1)

theorem paired_iff (n : ℕ) (α : Ordinal.{0}) :
    HasRankRaw (paired n) α ↔ HasRankRaw (bare (n+1)) α

theorem floor_below : Below F Named.bo

theorem bo_below : Below Named.bo F

theorem floor_bo (α : Ordinal.{0}) : HasRankRaw F α ↔ HasRankRaw Named.bo α

theorem bo_necessary (k : ℕ) (h : 2≤k) : Below Named.bo (Stages.startTape k)
```

### [Limits.lean](../../../lean/LogicUnity/Lanes/AstraA7/Limits.lean) in Floor

```lean
theorem limits (n : ℕ) :
    let D := project (L (n+1))
    (∃ m≤3*(n+1)+4, moves m (bare (n+2))=some D) ∧ case D=.limit ∧
    (∀ r∈D, ¬mark r) ∧ ∀ α, HasRankRaw D α ↔ HasRankRaw (L (n+1)) α

theorem first_limit_test :
    Ranked Named.bo ↔ ∀ n : ℕ, Ranked (project (L (n+2)))

theorem first_open (α : Ordinal.{0}) :
    HasRankRaw (bare 3) α ↔ ∃ f : (m : ℕ) → WindowChoices (windowWidthIndex m) → Ordinal.{0},
      (∀ m c, HasRankRaw (firstLimitOwnerBoundary 1 m c) (f m c)) ∧
      α=⨆ m, ⨆ c, f m c

theorem controls :
    moves 8 (Stages.startTape 2)=some limit2 ∧ case limit2=.limit ∧
    moves 9 (bare 3)=some (project (L 2)) ∧ case (project (L 2))=.limit
```

### [Reattach.lean](../../../lean/LogicUnity/Lanes/AstraA7/Reattach.lean) in Stages

```lean
theorem packet_eq (u v : ℕ) (T : Row) (b c q : ℕ) :
    packet u v T b c ++ pairs b c (c+T.length+1) q =
      block (u::v::T) b c T.length q

theorem reattach {H : Pat} {T : Row} {u v b c q : ℕ} (hc : H.length+1=c)
    (lo : ∀ x∈u::v::T,x<b) (bc : b<c) (c3 : 3≤c) :
    let P := H++packet u v T b c++pairs b c (c+T.length+1) (q+1)
    let Z := P.dropLast
    let n := c+(T.length+1+q)
    let Q := Z++packet u v (T++[b]) c n++pairs c n (n+(T.length+1)+1) q
    Valid P → Stable P →
      case P=.M ∧ M P=some Q ∧ ∀ α, HasRankRaw P α ↔ HasRankRaw Q α

theorem split_witness :
    let Z := LogicUnity.Lanes.AstraA.Named.prefix4
    let P := Z++[pair 3 4 5]
    let t : R := ([0,1,2,4,5,6],2)
    Valid P ∧ Stable P ∧ case P=.M ∧ M P=some (Z++[t]) ∧
      case (Z++[t])=.M ∧ (M (Z++[t])).map List.length=some 6 ∧
      (Z++[Erase.shrink t]).length=5
```

### [TwoRoots.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoRoots.lean) in TwoRoots

```lean
theorem three_moves {X : Pat} {z : ℕ} (v : Valid (base++X)) (f : Four X)
    (h : (base++X).length+1=z) :
    Valid (src X z) ∧ moves 3 (src X z)=some (dst X z) ∧ Valid (dst X z)

theorem ranked {X : Pat} {z : ℕ} (v : Valid (base++X)) (f : Four X)
    (h : (base++X).length+1=z) : Ranked (src X z)
```

### [Packets.lean](../../../lean/LogicUnity/Lanes/AstraA7/Packets.lean) in Packets

```lean
theorem M_attach {Z B : Pat} {t : R} (v : Valid (Z++[t])) (st : Stable Z)
    (cp : copied (Z++[t])=some (Z++B)) :
    M (Z++[t])=some (Z++attach (plan Z t) Z.length B)

theorem single {Z A D : Pat} {t w : R} (v : Valid (Z++[t])) (st : Stable Z)
    (cp : copied (Z++[t])=some (Z++(A++w::D)))
    (left : inert A) (right : inert D) (su : suitable w.1=true) :
    let i := Z.length+A.length
    let T := plan Z t i w
    M (Z++[t])=some (Z++A++faces w (i+1) T++D.map (laterRow (i+1) T.length))
```

### [Stages.lean](../../../lean/LogicUnity/Lanes/AstraA7/Stages.lean) in Stages

```lean
@[simp] theorem size (L : Row) (b c j q : ℕ) :
    (block L b c j q).length=j+1+q

theorem splitLast (L : Row) (b c j q : ℕ) :
    block L b c j (q+1) = block L b c j q ++ [pair b c (c+(j+1+q))]

theorem inert_even {L : Row} {j : ℕ} (len : L.length=j+2) (b c : ℕ) :
    inert (evens L b c j)

theorem inert_pair (b c i q : ℕ) : inert (pairs b c i q)

theorem awake {L : Row} {j : ℕ} (len : L.length=j+2) (b c : ℕ) :
    suitable (cap L b c j).1=true

theorem gap {L : Row} {j : ℕ} (len : L.length=j+2) (b c : ℕ) :
    gapLo (cap L b c j)=L.getD (j+1) 0 ∧ gapHi (cap L b c j)=b

theorem grow {H : Pat} {L : Row} {b c j q : ℕ} (hc : H.length+1=c)
    (len : L.length=j+2) (lo : ∀ x∈L,x<b) (bc : b<c) (c3 : 3≤c)
    (v : Valid (H++block L b c j (q+1))) (st : Stable (H++block L b c j q)) :
    let P := H++block L b c j (q+1)
    let Z := H++block L b c j q
    case P=.M ∧ M P=some (Z++block (L++[b]) c (c+(j+1+q)) (j+1) q)

theorem more_moves {m n : ℕ} {p q r : Pat}
    (h : moves m p=some q) (k : moves n q=some r) : moves (m+n) p=some r

theorem a_succ (k j : ℕ) : a k (j+1)=a k j+k

@[simp] theorem left_len (k j : ℕ) : (left k j).length=j+2

theorem prior_len {k j : ℕ} (h : j≤k) : (history k j).length+1=a k j

theorem before {k j : ℕ} (h : j≤k) : prev k j<a k j

theorem lower {k j : ℕ} (h : j≤k) : ∀ x∈left k j, x<prev k j

theorem stage_step {k j : ℕ} (h : j<k) (v : Valid (stage k j)) (st : Stable (stage k j)) :
    case (stage k j)=.M ∧ M (stage k j)=some (stage k (j+1))

theorem stages (k j : ℕ) (h : j≤k) :
    moves j (startTape k)=some (stage k j) ∧ Valid (stage k j) ∧ Stable (stage k j)

theorem terminal (k : ℕ) :
    moves k (startTape k)=some (below k++[wide k]) ∧
    (wide k).1.length=2*k+5 ∧ (wide k).2=k+2 ∧
    ∀ α, HasRankRaw (startTape k) α ↔ HasRankRaw (below k++[wide k]) α
```

### [Return.lean](../../../lean/LogicUnity/Lanes/AstraA7/Return.lean) in Return

```lean
theorem two_more (j : ℕ) :
    let k := j+2
    let y := a k (j+1)
    let z := a k k
    M (below k++[wide k])=some (below k++landing y z j) ∧
    moves (k+2) (startTape k)=some (after j) ∧
    ∀ α, HasRankRaw (startTape k) α ↔ HasRankRaw (after j) α
```

### [Cut.lean](../../../lean/LogicUnity/Lanes/AstraA7/Cut.lean) in Return

```lean
theorem single_even (j : ℕ) :
    let k := j+2
    let y := a k (j+1)
    let z := a k k
    let n := z+k
    let s := face (left k k) y z (j+1)
    (∃ t, (after j).getLast?=some t ∧ cutLo t=n-1 ∧ cutHi t=n ∧
      spanRows (after j) t=[s] ∧ y∈s.1 ∧ moved t y) ∧ ¬Affine (after j)
```

### [Floor.lean](../../../lean/LogicUnity/Lanes/AstraA7/Floor.lean) in Floor

```lean
theorem spread (m : ℕ) : E F m=some (bare (2^m))

theorem floor_iff : Ranked F ↔ ∀ m : ℕ, Ranked (bare (2^(m+1)))

theorem necessary (k : ℕ) (h : 2≤k) : Below F (startTape k)

theorem all_bare {k : ℕ} (h : 2≤k) (r : Ranked (startTape k)) :
    ∀ m : ℕ, Ranked (bare (2^(m+1)))

theorem discrepancy (n : ℕ) :
    bare (n+1) = startTape 1 ++ Named.pairs 5 n ∧
    paired n = Named.prefix4 ++ Named.pairs 5 n
```

### [Erase.lean](../../../lean/LogicUnity/Lanes/AstraA7/Erase.lean) in Erase

```lean
theorem unchanged {r : R} (h : ¬mark r) : shrink r=r

theorem same (r : R) :
    suitable (shrink r).1=suitable r.1 ∧ fromEnd (shrink r).1 3=fromEnd r.1 3

theorem atD (P : Pat) (i : ℕ) : (project P).getD i ([],0)=shrink (P.getD i ([],0))

theorem chains (P : Pat) (lo fuel x : ℕ) :
    chainXs (project P) lo fuel x=chainXs P lo fuel x

theorem faces_high (r : R) (i : ℕ) {S : Row} (ne : S≠[]) (hi : 2≤r.2) :
    ∀ w∈compBlock r i S, 2<w.2

theorem comm_later (i u : ℕ) (r : R) :
    shrink (laterRow i u r)=laterRow i u (shrink r)

theorem one {P : Pat} (v : Valid P) {i : ℕ} (hi : i<P.length)
    (su : suitable P[i].1=true) :
    fullcomp (project P) (i+1)=project (fullcomp P (i+1))

theorem fold {P : Pat} (v : Valid P) (ks : List ℕ)
    (ord : List.Pairwise (· > ·) ks)
    (live : ∀ k∈ks,∃ h : k<P.length,suitable P[k].1=true) :
    ks.foldl (fun X k=>fullcomp X (k+1)) (project P)=
      project (ks.foldl (fun X k=>fullcomp X (k+1)) P)

theorem completion {Q : Pat} (v : Valid Q) :
    finish (project Q)=project (finish Q)

theorem mapped {t r u : R} (e : remap t r=some u) :
    remap t (shrink r)=some (shrink u)

theorem ordinary {Z Q : Pat} {t : R} (nt : ¬mark t) (cp : copied (Z++[t])=some Q) :
    copied (project Z++[t])=some (project Q)

theorem project_M {Z Q : Pat} {t : R} (v : Valid (Z++[t])) (nt : ¬mark t)
    (go : M (Z++[t])=some Q) : M (project Z++[t])=some (project Q)

theorem project_E {Z Q : Pat} {t : R} {m : ℕ}
    (go : E (Z++[t]) m=some Q) : E (project Z++[t]) m=some (project Q)

theorem contract {H : Pat} {a b c : ℕ} (ab : a<b) (bc : b<c) (len : H.length+1=c)
    (st : Stable H) :
    let Z := H++[([a,b,c,c+1],1),([a,b,c,c+1,c+2],2)]
    let t := special a b c
    case (Z++[t])=.M ∧ M (Z++[t])=some (Z++[shrink t])
```

### [Guard.lean](../../../lean/LogicUnity/Lanes/AstraA7/Guard.lean) in Erase

```lean
theorem read_left {P : Pat} (D : Pat) {i : ℕ} (h : i<P.length) :
    read (P++D) i=read P i

theorem read_at {P : Pat} (v : Valid P) {i : ℕ} (h : i<P.length) :
    RowAt (i+1) (read P i)

theorem Safe.left {P D : Pat} (s : Safe (P++D)) : Safe P

theorem snoc {P : Pat} {t : R} (s : Safe P) (nt : ¬mark t)
    (q : ∀ i, i<P.length → mark (read P i) → Quiet i t) : Safe (P++[t])

theorem Three.map {P Q : Pat} {i d : ℕ} (s : Three P i) (f : ℕ→ℕ)
    (up : ∀ x, i-1≤x → x≤ i+2 → f x=x+d)
    (go : ∀ j, i-2≤j → j≤ i → read Q (j+d)=mapRow f (read P j)) :
    Three Q (i+d)

theorem Three.keep {P Q : Pat} {i : ℕ} (s : Three P i)
    (go : ∀ j, j≤ i → read Q j=read P j) : Three Q i

theorem mark_map (f : ℕ→ℕ) (r : R) : mark (mapRow f r) ↔ mark r

theorem end_mem {s : Row} {l : ℕ} (pos : 0<l) (h : l≤s.length) :
    fromEnd s l∈s

theorem Safe.last {Z : Pat} {t : R} (s : Safe (Z++[t])) {i : ℕ}
    (hi : i<Z.length) (m : mark (read Z i)) : Quiet i t

theorem copied_safe {Z Q : Pat} {t : R} (v : Valid (Z++[t])) (st : Stable Z)
    (s : Safe (Z++[t])) (cp : copied (Z++[t])=some Q) : Safe Q

theorem full_safe {P : Pat} (v : Valid P) (s : Safe P) {k : ℕ}
    (hk : k<P.length) (su : suitable P[k].1=true) : Safe (fullcomp P (k+1))

theorem safe_M {Z Q : Pat} {t : R} (v : Valid (Z++[t])) (st : Stable (Z++[t]))
    (s : Safe (Z++[t])) (run : M (Z++[t])=some Q) : Safe Q

theorem safe_E {P Q : Pat} {m : ℕ} (v : Valid P) (st : Stable P)
    (s : Safe P) (lim : case P=.limit) (e : E P m=some Q) : Safe Q
```

### [Transfer.lean](../../../lean/LogicUnity/Lanes/AstraA7/Transfer.lean) in Erase

```lean
theorem same_case {Z : Pat} {t : R} (v : Valid (Z++[t])) (s : Safe (Z++[t]))
    (nt : ¬mark t) : case (project Z++[t])=case (Z++[t])

theorem strip {Z : Pat} {t : R} (v : Valid (Z++[t])) (st : Stable (Z++[t]))
    (s : Safe (Z++[t])) (m : mark t) :
    case (Z++[t])=.M ∧ M (Z++[t])=some (Z++[shrink t]) ∧ ¬mark (shrink t)

theorem transfer {P : Pat} (h : Ok P) (α : Ordinal.{0}) :
    HasRankRaw P α ↔ HasRankRaw (project P) α

```
