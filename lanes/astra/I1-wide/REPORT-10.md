# I1-wide, run 10

**All three run-9 tests are empty on actual checked outputs under
Floor.F.** The unrestricted tests are open. The literal split comparison
fails even with a ranked W. Two exact reductions survive.

* For Six, `tenth_iff` leaves a crossing over repeated blocks and a
  distant switch that redirects a name in the cropped interval.
* For BO, `bo_next_pair` leaves the four-entry row of the second or
  later translated pair, with its immediate five-entry root already
  ranked. `bo_lift_pair` computes the resulting change of level.
  The new frame is ranked for a singleton receiving interval.
  This is a separate reduction because the initial pair violates Clean.

All 20 new modules compiled. All 86 theorem names match the checked
axiom output. No proof of general LateClosure Six or rank of Named.bo
is claimed.

## Scope

`Six` requires `Clean`. Its only five-entry rows above the base are
(0,1,2,k,k+1)/2, and a four-entry row above the base must have head at
least 3. Already row 4 of Floor.F violates this. Hence relative closure
for Six alone does not cover Floor.F. The leading-triple rule requires
a separate bridge to any result scoped to Six.

## Split probe

Run `python3 -B lanes/astra/I1-wide/split_probe.py` from the repository root.
For a donor at j with third-last entry d below the split source u, let
n be the address of the caller (one more than |W|), J the new address
and D the new third-last entry. On the first copy

    J - D = (j - u) + (n - D)
    (J - D) - (j - d) = (n - D) - (u - d).

Pullback accounts for [u,j). The interval [D,n) remains, replacing
[d,u). In the fixed case it includes the original donor. In the moved
case it can include that donor too. Example W above the base consists
of root 3, limit 3 at 4, pair (3,4) at 5, root 6, and (3,4,5,6,7,8)/3.
Repeat from 7 by the limit at 8. The new interval [6,8) contains both
root 6 and the old donor. With pair (6,7) at 8 it is [7,8) instead.
The original strict prefix contains no high six-entry row. These are
literal calls, without any failure premise.

The bounded Floor search used depth-first traversal with E indices 1
and 2, an 80-row cap and a 20,000-pop budget. It visited 19,733 distinct
prefixes of length at least 3. M calls were included only when the
ordinary copy was already the complete child. For high
six-entry donors the split pairs included 359 fixed limit cases, all
growing, and 2,136 growing, 800 tied and 954 shrinking moved M cases.
These counts measure separations. They give no count of MovingSide edges.

A-R793's crossing and a split are different. The split has source above
the entire retained T and separates a parameter from its donor. The
A-R793 crossing starts in the old context below the inserted block and
copies across the block. Stationary.insert gives a list identity for equal
external images. It supplies neither accessibility after arbitrary
insertion nor equality when an external image changes.

`OnSide .split` says |T| < src s. In particular, with p the old
image in T, p < src s. The straddling condition of A-R793 needs
src s < p at that same insertion, as in the early direction, plus
the upper-cut and target conditions. The split itself cannot be
that step. `MovingName.crossing` finds a possibly different step
on a path below the earlier output if the later output fails. Even
that step may have its upper cut exactly at the boundary. The result
does not identify the first long-row creation with the crossing.

## Checked projection

`BeforeInsert` and `InsertProjection` compile with standard axioms.
For H a prefix of K, insert K's extra rows at p = |H|+1 before a tail
B. If the low and high cuts are below p, a high copy commutes, even
when a moved target is in B. Internal copies and internal limits
commute as well. A deletion just takes the prefix. Thus the only
possible obstruction has source below p and is a limit or has upper
cut at least p. In image coordinates this means past all of K.

`InsertExit`, `PartialRepeat` and `ReplicaCrossing` compile. A failed
insertion has an actual crossing on a Below path from the inserted
pattern. The projected terminal is ranked and lies below the original.
Its strict prefix is a strict raw descendant of the original. A replica
has a ranked prefix K consisting of H and j ≥ 1 whole copies of U, with
a shifted prefix V of U appended. Failure of such a replica forces a
non-affine high crossing, possibly after descent to a smaller source.
The descent is on the insertion address. A limit failure starts another
replica at its source and so does an affine M failure, allowing a partial
last block. Both addresses are strictly smaller. `crossing_iff` is
relative to Below P. No general crossing closure is claimed.

`MovingReplica` and `RemoteCopy` compile. Both moving tests follow
from `AllCrossings`. The exact new alternatives are

```lean
theorem crossing_remote : LateClosure Six ↔ AllCrossings ∧ WellFounded Remote
theorem tenth_iff : LateClosure Six ↔ AllCrossings ∧ WellFounded RemoteCopy
```

`RemoteCopy` requires an actual non-affine M caller whose **cropped**
interval already moves a name. The proof uses the same replica condition
for an unredirected interval because that interval is a prefix of the
suffix of K. The two new tests are open. The implications for the
moving cases require crossing closure.

## What the restriction proves

`FloorClean` and `FloorTests` compile. Every tape in Under Floor.F retains
the original pair at row 4, or is the first cap, the entry (3,4,5,6)/1
over root 3 and limit 3, or Pure. This follows by prefix persistence
until the four-row tape is reached, then two deterministic calls to
the entry and a third to a pure tape. Clean excludes that pair and the
cap. Thus `floor_clean_rank` proves rank in the intersection even without
a rank hypothesis on the history. Both moving tests are empty there.
`floor_remote_wf` first gives well-foundedness for Remote there.

`PointerBands` and `FloorBands` then exclude every Remote edge.
An exposed checked output would have to be pure. Apart from the
first pure node at 5, whenever p ≥ 3 is used as a pointer, all
nonbase pointers in rows at addresses ≥ p are at least p. The first
node repeats only the pointer to 3. Every subsequent repeat consists
of blocks whose nonbase sources stay in their block. Consequently
at most one nonbase source p can cross the cut at |K|. Exposure would
force p > 4. Then K is Light at p and each external source is a
SmallExit there, contradicting exposure. The node at 5 has no
such large pointer.

`floor_tests_empty` rules out all three on the original endpoint
alone. `OutsideFloor` removes **both** endpoints under F from the
global equivalence, successively in `after_floor_split`,
`after_floor_early` and `after_floor_remote` (statements below).
Within the restriction, the split test drops out leaving early and
Remote, then only Remote remains, then no tests remain.
These statements require actual provenance under F. The isolated
leading-triple shape lacks that hypothesis. Even the local example
below has the specified leading triple and permits both kinds of
literal split. This gives no MovingSide edge on shape alone.

`floor_late` proves LateClosure for Six intersected with Under Floor.F.
`floor_six_closure` proves the full one-row implication there.
The domain in RawUnderExact includes rows excluded by Clean. That
prevents using this restriction to deduce rank of Named.bo.
`floor_gap` exhibits an actual M with ranked history outside Six,
namely Stages.startTape 1. This particular tape is already ranked by
A7. It witnesses the mismatch of hypotheses.

`SplitExample` now proves the two calls in Lean with Ranked splitW and
Six callers. Neither interval is a Piece of beforeDonor, even allowing
arbitrary admissible renamings. Its strict descendants lie below
floorEntry, where a high final six is impossible. A suffix of a Piece
is a Piece. These calls refute the local pullback claim on literal
splits. They do not witness MovingSide, whose further hypotheses might
still yield a different comparison.

Deleting the initial pair before comparing adjacent bare histories runs
into the low cap. Its span starts at row 2 and copies the pair in the
middle. The next section tests closure in the cap child one
translated pair at a time using A7's Carries.

## Exact four-entry test for BO

`CarriedPairs` and `PairStages` compile. In A7 notation take P = bare
(n+1), h = 5+2n, P ranked. Start with host P h (append a base root)
and an enclosed D beginning with the pointer to h at h+1, with host++D
ranked. Write c = h+1+|D|. Append the image of bare (j+1) from row 2
on, sending (0,1,2) to (h,h+1,c) and shifting from 2. This gives
`pairHead P h D c j`, an entry followed by j+1 translated pairs.
A7's Carries requires rank of this result whenever it is under F, for
all these D. `first_pair_carries` proves it for j=0 from one_acts.
If all runs up to j+1 pairs already carry, `carried_root` ranks the
next W5 by root_output, including its limit cases. Only the W4
(c,i,i+1,i+2)/1 with i=c+3+2j remains.

`bo_next_pair : Ranked Named.bo ↔ NextPair` tests that single row
for j<n, on actual tapes, with the earlier universal Carries facts
and the ranked strict prefix. The reverse proof is induction up to
n+1 translated pairs followed by specialization to D a singleton
in the actual home of the base cap. Thus the first pair is covered,
and every remaining test has a previous pair at exactly the same
level. The cases j<n are still open.

`LevelCopy`, `LevelStep` and `FloorFinish` compile. The pair makes a
frame and cap. The cap reads the whole body of earlier pairs including
the entry, taking h to i, h+1 to i+1 and c to i+2, shifting from c.
`cap_body` works for any translated U with the recorded live level.
`run_step` removes one pair from the active run in two deterministic
calls. The new host includes the old body, root and node. Iterating
yields a final W4 entry on a stack of successively shorter bodies.
Both images stay in Under Floor.F. Thus

```lean
theorem bo_lift_pair : Ranked Named.bo ↔ LiftPair
theorem bo_last_entry : Ranked Named.bo ↔ LastEntry
```

The rank of the new host is part of the conclusion, so decreasing the
number of pairs alone does not close either test.

## The singleton receiving interval closes for the frame

`CarriedRoots` and `FrameTests` compile. A carried long history U
supports any finite number of further base roots. Induct on the number
of roots using A7's root_output at each step. For D a single pointer,
the W6 in the new frame translates a node pointing to the last such
root. By internal_read, the limit children of that node amount to
repeating the last root. Hence `PairStage.short_frame` ranks the
whole frame for |D| = 1. Attaching the body over it is still required.

```lean
theorem bo_frame_tests : Ranked Named.bo ↔ LongFrame ∧ OverFrame
```

* LongFrame only concerns |D| > 1. Write Z for the ranked prefix
  ending in the new W5 at i. Rank Z followed by D with h sent to i
  and h+1 and above shifted to start at i+1. This is the actual
  child of the W6. The source body consists just of the earlier
  translated pairs and their entry, with all earlier Carries facts.
* OverFrame assumes the full frame ranked. Attach the earlier body
  over (i,i+1,i+2). The body has j+1 pairs, one fewer than the
  tested input. The test includes singleton and longer D.

## Conjecture and next step

I expect OverFrame to follow from a form of Carries that allows the
receiving root and node to be translated along with the earlier
body. The evidence is the exact copy identity, the preservation of
all earlier Carries facts at the old level and the root iteration
proved here. Carries itself holds h fixed. It cannot be applied at i
just by changing D.

The most promising next step is LongFrame. Generalize the singleton
proof by using the whole family of carried root repetitions as the
source for A7's local_action. The target is the start of the final
root, at i. The obstacle is that local_action currently targets the
start of the entire body, at c. The part before i is the earlier
translated body for which PairStage supplies Carries. A useful lemma
would permit that prefix to remain between D and the repeated roots
while moving h to i. This is a specific instance of the insertion
problem, with both histories and all root repetitions available.

## Verification

Branch `work/i1-recovery-20261212`. No commit or push. Only new source
files in the two assigned directories. I compiled the modules with
`lean` and the existing build cache. The BO part uses the concurrent
A7 `RepeatBO` and A9 `Frontier` modules and their imports. Their
compiled dependencies must be available first. From the repository root

```bash
cd lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for name in BeforeInsert InsertProjection InsertExit PartialRepeat ReplicaCrossing \
    MovingReplica RemoteCopy FloorClean FloorTests SplitExample CarriedPairs \
    PairStages LevelCopy LevelStep FloorFinish PointerBands FloorBands OutsideFloor \
    CarriedRoots FrameTests
do
  f=LogicUnity/Lanes/AstraA8/$name
  lean "$f.lean" -o ".lake/build/lib/lean/$f.olean" || exit 1
done
```

All 86 theorem names checked in order against `#print axioms`.
Only `propext`, `Classical.choice`, `Quot.sound` occurred. No warnings,
`sorry`, `admit` or `native_decide` in the final checks.

## Exact Lean statements

Copied in module order in `LogicUnity.Lanes.AstraA8.Transform`.
The linked files supply the open namespaces, implicit variables and
definitions. The BO test uses the following hypotheses.

```lean
structure PairStage (P : Pat) (h j : ℕ) (D : Pat) (c : ℕ) : Prop where
  start : Ranked P
  address : P.length+1=h
  high : 3<h
  size : h+1+D.length=c
  inside : Enclosed h (h+1) D
  receiver : Ranked (host P h++D)
  earlier : ∀ k≤j, Carries (host P h) h (h+1) (Floor.bare (k+1))
  actual : Under Floor.F (pairHead P h D c (j+1))
  root : Ranked (pairHead P h D c j++[w5 h (h+1) c (c+(3+2*j))])

def NextPair :=
  ∀ n j, j<n → ∀ D c, PairStage (Floor.bare (n+1)) (5+2*n) j D c →
    Ranked (pairHead (Floor.bare (n+1)) (5+2*n) D c (j+1))
```

```lean
def newFrame (P : Pat) (h : ℕ) (D : Pat) (c j : ℕ) :=
  frameAt (host P h++D) h c (j+1)

def readFrame (P : Pat) (h : ℕ) (D : Pat) (c j : ℕ) :=
  let i := c+(3+2*j)
  pairHead P h D c j++[w5 h (h+1) c i]++tr (AstraA7.Resumption.Frames.action h (h+1) (i+1) i) D

def LongFrame :=
  ∀ n j, j<n → ∀ D c, PairStage (Floor.bare (n+1)) (5+2*n) j D c →
    1<D.length → Ranked (readFrame (Floor.bare (n+1)) (5+2*n) D c j)

def OverFrame :=
  ∀ n j, j<n → ∀ D c, PairStage (Floor.bare (n+1)) (5+2*n) j D c →
    let i := c+(3+2*j)
    let X := newFrame (Floor.bare (n+1)) (5+2*n) D c j
    Ranked X → Ranked (X++body i (i+1) (i+2) (Floor.bare (j+1)))
```

### [BeforeInsert](../../../lean/LogicUnity/Lanes/AstraA8/BeforeInsert.lean)

```lean
theorem shift_before_entry (u : RowAt i t) (lo : 3≤p) (l : cutHi t<p) (hi : p ≤ i)
    (k : ℕ) (a : k<p) :
    apEntry (t.1.map (sh p d)) t.2 k=(apEntry t.1 t.2 k).map (sh p d)

theorem span_before (sub : H<+:W) (l : cutHi t≤H.length) (u : RowAt i t) :
    spanRows W t=spanRows H t

theorem shift_before_mirror (v : Valid (H++B++[t])) (sub : H<+:K)
    (lo : 3≤p) (eq : H.length+1=p) (l : cutHi t<p)
    (fit : Fits (mapRow (sh p d) t)
      (spanRows (K++B.map (mapRow (sh p d))) (mapRow (sh p d) t))) :
    Fits t (spanRows (H++B) t) ∧
    (spanRows (K++B.map (mapRow (sh p d))) (mapRow (sh p d) t)).map
      (mapRow (act (mapRow (sh p d) t))) =
      ((spanRows (H++B) t).map (mapRow (act t))).map (mapRow (sh p d))
```

### [InsertProjection](../../../lean/LogicUnity/Lanes/AstraA8/InsertProjection.lean)

```lean
theorem project_call (v : Valid (H++B++[t])) (cl : Clean (H++B++[t]))
    (sub : H<+:K) (lo : 3≤p) (eq : H.length+1=p) (len : K.length=H.length+d)
    (s : Six (placed K p d B++[mapRow (sh p d) t]))
    (safe : ¬Crosses H.length t)
    (go : StepR rawStep Q (placed K p d B++[mapRow (sh p d) t])) :
    Q=placed K p d B ∨
    ∃ D, Q=placed K p d D ∧ StepR rawStep (H++D) (H++B++[t])

theorem cross_image (lo : 3≤p) (eq : H.length+1=p) (len : K.length=H.length+d)
    (h : Crosses H.length t) :
    src (mapRow (sh p d) t)<p ∧
      (hd (mapRow (sh p d) t)<3 ∨ K.length<cutHi (mapRow (sh p d) t))
```

### [InsertExit](../../../lean/LogicUnity/Lanes/AstraA8/InsertExit.lean)

```lean
theorem insert_exit (sub : H<+:K) (lo : 3≤p) (eq : H.length+1=p)
    (len : K.length=H.length+d) (ak : A K)
    (v : Six (H++V)) (a : A (H++V)) (s : Six (placed K p d V))
    (no : ¬A (placed K p d V)) :
    ∃ B t, InsertExit H K p d V B t ∧ Failure (placed K p d B) (mapRow (sh p d) t)

theorem insert_iff (sub : H<+:K) (lo : 3≤p) (eq : H.length+1=p)
    (len : K.length=H.length+d) (ak : A K)
    (v : Six (H++V)) (a : A (H++V)) (s : Six (placed K p d V)) :
    A (placed K p d V) ↔
    ∀ B t, InsertExit H K p d V B t → A (placed K p d B++[mapRow (sh p d) t])
```

### [PartialRepeat](../../../lean/LogicUnity/Lanes/AstraA8/PartialRepeat.lean)

```lean
theorem replica_whole (lo : 3≤p) (eq : H.length+1=p)
    (pos : 1≤j) (a : A (Blocks H V j)) (s : Six (Blocks H V (j+1))) :
    Replica p H (Blocks H V j) V (V.length*j) ∧
    placed (Blocks H V j) p (V.length*j) V=Blocks H V (j+1)

theorem replica_repeat (s : Six T) (a : A T) (lo : 3≤p) (le : p≤T.length)
    (out : Six (Repeated p T n)) (bad : ¬A (Repeated p T n)) :
    ∃ K d, Replica p (T.take (p-1)) K (T.drop (p-1)) d ∧
      placed K p d (T.drop (p-1))<+:Repeated p T n ∧ ¬A (placed K p d (T.drop (p-1)))

theorem Failure.replica (f : Failure W q) (kind : hd q<3 ∨ Affine (W++[q])) :
    ∃ H K V d, Replica (src q) H K V d ∧ W<+:K ∧
      Below (W++[q]) (placed K (src q) d V) ∧ ¬A (placed K (src q) d V)
```

### [ReplicaCrossing](../../../lean/LogicUnity/Lanes/AstraA8/ReplicaCrossing.lean)

```lean
theorem Replica.exit (r : Replica p H K V d) (bad : ¬A (placed K p d V)) :
    ∃ B t, InsertExit H K p d V B t ∧ Failure (placed K p d B) (mapRow (sh p d) t)

theorem Replica.active (r : Replica p H K V d) (bad : ¬A (placed K p d V)) :
    ∃ n L J D e B t, n≤p ∧ K<+:J ∧
      ActiveCross n L J D e B t ∧
      Below (placed K p d V) (placed J n e D) ∧
      Failure (placed J n e B) (mapRow (sh n e) t)

theorem replicas_iff :
    CrossingTest (fun _=>True) ↔
    ∀ p H K V d, Replica p H K V d → A (placed K p d V)

theorem crossing_iff (P : Pat) :
    CrossingTest (Below P) ↔
    ∀ p H K V d, Replica p H K V d → Below P (placed K p d V) → A (placed K p d V)
```

### [MovingReplica](../../../lean/LogicUnity/Lanes/AstraA8/MovingReplica.lean)

```lean
theorem MovingName.replica (e : MovingName i y x) (bad : ¬A y.output) :
    ∃ T k K d, x.op.K<+:T ∧ T<+:y.op.K ∧ T.length<y.op.f i ∧
      let p := x.op.f i
      Replica p (T.take (p-1)) K (T.drop (p-1)) d ∧
      Below x.output (Repeated p T k) ∧
      placed K p d (T.drop (p-1))<+:Repeated p T k ∧
      ¬A (placed K p d (T.drop (p-1)))

theorem MovingName.crossing (e : MovingName i y x) (bad : ¬A y.output) :
    ∃ p H K V d B t, p≤x.op.f i ∧ x.op.K<+:K ∧ ActiveCross p H K V d B t ∧
      Below x.output (placed K p d V) ∧
      Failure (placed K p d B) (mapRow (sh p d) t)

theorem MovingName.paid (e : MovingName i y x) (h : CrossingTest (Below x.output)) :
    A y.output

theorem AllCrossings.localize (h : AllCrossings) (P : Pat) : CrossingTest (Below P)

theorem AllCrossings.moving (h : AllCrossings) (i : ℕ) : WellFounded (MovingName i)

theorem AllCrossings.side (h : AllCrossings) (s : Side) (i : ℕ) :
    WellFounded (MovingSide s i)

theorem all_crossings_of_late (h : LateClosure Six) : AllCrossings

theorem crossing_remote : LateClosure Six ↔ AllCrossings ∧ WellFounded Remote
```

### [RemoteCopy](../../../lean/LogicUnity/Lanes/AstraA8/RemoteCopy.lean)

```lean
theorem Checked.plain (sub : x.input<+:x.op.K) (h : ¬Redirects x) :
    ∃ d, Replica (x.op.H.length+1) x.op.H x.op.K x.arg d ∧
      x.output=placed x.op.K (x.op.H.length+1) d x.arg

theorem Checked.redirect (sub : x.input<+:x.op.K) (bad : ¬A x.output)
    (h : CrossingTest (Below x.output)) : Redirects x

theorem Switch.copy_caller (e : Switch y x) (move : Redirects y) :
    ∃ q, Below x.output (y.op.K++[q]) ∧ Below (y.op.K++[q]) y.output ∧
      3≤hd q ∧ y.op.f=act q ∧ y.op.H.length+1=cutLo q ∧ y.arg<+:spanRows y.op.K q

theorem Growth.copy_caller (e : Growth y x) (move : Redirects y) :
    ∃ q, Below x.output (y.op.K++[q]) ∧ Below (y.op.K++[q]) y.output ∧
      3≤hd q ∧ y.op.f=act q ∧ y.op.H.length+1=cutLo q ∧ y.arg<+:spanRows y.op.K q

theorem Remote.copy (r : Remote y x) (bad : ¬A y.output)
    (h : CrossingTest (Below x.output)) : RemoteCopy y x

theorem tenth_iff : LateClosure Six ↔ AllCrossings ∧ WellFounded RemoteCopy
```

### [FloorClean](../../../lean/LogicUnity/Lanes/AstraA8/FloorClean.lean)

```lean
theorem pure_pre (u : Pure P) (pre : Q<+:P) : Pure Q

theorem small_floor (h : Under Floor.F P) :
    Stages.startTape 1<+:P ∨ P=floorCap ∨ P=floorEntry ∨ Pure P

theorem floor_clean (h : Under Floor.F P) (c : Clean P) :
    P=floorEntry ∨ Pure P

theorem floor_clean_rank (h : Under Floor.F P) (v : Valid P) (c : Clean P) : Ranked P
```

### [FloorTests](../../../lean/LogicUnity/Lanes/AstraA8/FloorTests.lean)

```lean
theorem floor_high_last (h : Under Floor.F (P++[q])) (s : Six (P++[q])) (hi : 3≤hd q) :
    P=landing ∧ q=([3,4,5,6],1)

theorem floor_no_moving (h : InFloor x) (i : ℕ) : ¬MovingTest i y x

theorem floor_no_side (h : InFloor x) (s : Side) (i : ℕ) : ¬MovingSide s i y x

theorem floor_exposed (h : InFloor x) (e : Exposed x) : Pure x.output

theorem floor_remote (h : InFloor x) (r : Remote y x) :
    Pure x.output ∧ Pure y.output ∧ ¬Redirects y

theorem floor_remote_wf : WellFounded (InRegion InFloor Remote)

theorem floor_tests :
    (∀ i, WellFounded (InRegion InFloor (MovingSide .early i)) ∧
      WellFounded (InRegion InFloor (MovingSide .split i))) ∧ WellFounded (InRegion InFloor Remote)

theorem floor_six_closure :
    ∀ X, Under Floor.F X → Six X → Raw.case X=.M → Ranked X.dropLast → Ranked X
```

### [SplitExample](../../../lean/LogicUnity/Lanes/AstraA8/SplitExample.lean)

```lean
theorem no_donor_piece (n : ℕ) : ¬Piece beforeDonor n [donor7]

theorem split_example :
    Ranked splitW ∧
    Six (splitW++[nodeRow 7 8]) ∧ Six (splitW++[([6,7,8,9],1)]) ∧
    rawStep (splitW++[nodeRow 7 8]) 0=some (splitW++[([3,4,5,6,8,9],3)]) ∧
    rawStep (splitW++[([6,7,8,9],1)]) 0=some (splitW++[([3,4,5,7,8,9],3)]) ∧
    ¬Piece beforeDonor 5 [nodeRow 0 6,donor7] ∧ ¬Piece beforeDonor 6 [donor7]
```

### [CarriedPairs](../../../lean/LogicUnity/Lanes/AstraA8/CarriedPairs.lean)

```lean
theorem first_pair_carries (hh : 3<h) (ad : P.length+1=h) (r : Ranked P) :
    Carries (host P h) h (h+1) (Floor.bare 1)

theorem pair_image (P : Pat) (h : ℕ) (D : Pat) (c j : ℕ) :
    let i := c+(3+2*j)
    pairHead P h D c (j+1) =
      pairHead P h D c j++[w5 h (h+1) c i]++[w4 c i (i+1)]

theorem carried_root (hh : 3<h) (ad : P.length+1=h)
    (a : Carries (host P h) h (h+1) (Floor.bare (j+1))) (eq : h+1+D.length=c)
    (z : Enclosed h (h+1) D) (rd : Ranked (host P h++D))
    (u : Under Floor.F (pairHead P h D c j++[w5 h (h+1) c (c+(3+2*j))])) :
    Ranked (pairHead P h D c j++[w5 h (h+1) c (c+(3+2*j))])

theorem pairHead_size (ad : P.length+1=h) (eq : h+1+D.length=c) :
    (pairHead P h D c j).length+1=c+(3+2*j)

theorem pair_cap_iff (le : 2≤U.length)
    (u : Under Floor.F (U++[w5 h b c i]++[w4 c i (i+1)])) :
    Ranked (U++[w5 h b c i]++[w4 c i (i+1)]) ↔
      Ranked (frame U h b c i++[w7 h b c i])
```

### [PairStages](../../../lean/LogicUnity/Lanes/AstraA8/PairStages.lean)

```lean
theorem NextPair.carries (t : NextPair) (r : Ranked (Floor.bare (n+1))) (le : j≤n) :
    Carries (host (Floor.bare (n+1)) (5+2*n)) (5+2*n) (5+2*n+1) (Floor.bare (j+1))

theorem bo_next_pair : Ranked Named.bo ↔ NextPair
```

### [LevelCopy](../../../lean/LogicUnity/Lanes/AstraA8/LevelCopy.lean)

```lean
theorem cap_entry (bc : h+1<c) (x : ℕ)
    (u : x=h ∨ x=h+1 ∨ c≤x) (l : x≤ i) :
    apEntry (w7 h (h+1) c i).1 3 x=some (double h (h+1) c i x)

theorem body_double (bc : h+1<c) (ci : c< i) (U : Pat) :
    tr (double h (h+1) c i) (body h (h+1) c U) = body i (i+1) (i+2) U

theorem cap_copy (bc : h+1<c)
    (ad : W.length+1=c) (sz : c+B.length=i) (v : Valid (W++B))
    (sup : ∀ t∈B,∀ x∈t.1,x=h ∨ x=h+1 ∨ c≤x) :
    copied (frame (W++B) h (h+1) c i++[w7 h (h+1) c i])=
      some (frame (W++B) h (h+1) c i++tr (double h (h+1) c i) B)

theorem cap_body (hh : 3<h) (bc : h+1<c) (ci : c< i)
    (ad : W.length+1=c) (sz : c+(body h (h+1) c U).length=i)
    (p : AstraA9.Book (W++body h (h+1) c U))
    (l : AstraA9.Live (W++body h (h+1) c U) (.level h (h+1) c)) :
    let X := frame (W++body h (h+1) c U) h (h+1) c i
    Raw.case (X++[w7 h (h+1) c i])=.M ∧
      M (X++[w7 h (h+1) c i])=some (X++body i (i+1) (i+2) U)
```

### [LevelStep](../../../lean/LogicUnity/Lanes/AstraA8/LevelStep.lean)

```lean
theorem run_snoc (W : Pat) (h c k : ℕ) :
    let i := c+(1+2*k)
    runAt W h c (k+1)=runAt W h c k++[w5 h (h+1) c i]++[w4 c i (i+1)]

theorem run_length (h c k : ℕ) :
    (body h (h+1) c (Floor.bare k)).length=1+2*k

theorem run_step (hh : 3<h) (bc : h+1<c) (ad : W.length+1=c)
    (u : Under Floor.F (runAt W h c (k+1))) :
    let i := c+(1+2*k)
    let X := runAt W h c (k+1)
    let Y := frameAt W h c k++[w7 h (h+1) c i]
    let Z := runAt (frameAt W h c k) i (i+2) k
    rawStep X 0=some Y ∧ rawStep Y 0=some Z ∧ (Ranked X ↔ Ranked Z)

theorem run_finish (hh : 3<h) (bc : h+1<c) (ad : W.length+1=c)
    (u : Under Floor.F (runAt W h c k)) :
    Under (runAt W h c k) (finishAt W h c k) ∧
    (Ranked (runAt W h c k) ↔ Ranked (finishAt W h c k))
```

### [FloorFinish](../../../lean/LogicUnity/Lanes/AstraA8/FloorFinish.lean)

```lean
theorem PairStage.bounds (s : PairStage P h j D c) :
    h+1<c ∧ (host P h++D).length+1=c

theorem PairStage.lift (s : PairStage P h j D c) :
    let i := c+(3+2*j)
    let X := frameAt (host P h++D) h c (j+1)++body i (i+1) (i+2) (Floor.bare (j+1))
    Under Floor.F X ∧ (Ranked (pairHead P h D c (j+1)) ↔ Ranked X)

theorem PairStage.finish (s : PairStage P h j D c) :
    let X := finishAt (host P h++D) h c (j+2)
    Under Floor.F X ∧ (Ranked (pairHead P h D c (j+1)) ↔ Ranked X)

theorem bo_lift_pair : Ranked Named.bo ↔ LiftPair

theorem bo_last_entry : Ranked Named.bo ↔ LastEntry
```

### [PointerBands](../../../lean/LogicUnity/Lanes/AstraA8/PointerBands.lean)

```lean
theorem Bands.pre (b : Bands P) (s : Q<+:P) : Bands Q

theorem owner_bound (v : Valid P) (m : r∈P) : fromEnd r.1 2≤P.length

theorem owner_tail (v : Valid (H++B)) (m : r∈B) : H.length<fromEnd r.1 2

theorem Bands.blocks (v : Valid (H++B)) (b : Bands (H++B)) (lo : 3≤p)
    (eq : H.length+1=p) (z : ∀ t∈B, 3≤src t → p≤src t) (k : ℕ) :
    Bands (H++RawTransientClosure.copies p B k)

theorem Bands.step (v : Valid P) (u : Pure P) (b : Bands P) (g : StepR rawStep Q P) :
    Bands Q

theorem after_node (g : StepR rawStep Q floorNode) : Bands Q
```

### [FloorBands](../../../lean/LogicUnity/Lanes/AstraA8/FloorBands.lean)

```lean
theorem floor_bands (h : Under Floor.F P) (u : Pure P) : P=floorNode ∨ Bands P

theorem low_head (u : Pure P) (v : Valid P) (m : r∈P) : hd r<3

theorem floor_no_exposed (h : InFloor x) : ¬Exposed x

theorem floor_no_remote (h : InFloor x) : ¬Remote y x

theorem floor_late : LateClosure (fun X=>Six X ∧ Under Floor.F X)

theorem floor_tests_empty (h : InFloor x) :
    (∀ i, ¬MovingSide .split i y x) ∧ (∀ i, ¬MovingSide .early i y x) ∧ ¬Remote y x
```

### [OutsideFloor](../../../lean/LogicUnity/Lanes/AstraA8/OutsideFloor.lean)

```lean
theorem outside_side (s : Side) (i : ℕ) :
    MovingSide s i=InRegion OutsideFloor (MovingSide s i)

theorem outside_remote : Remote=InRegion OutsideFloor Remote

theorem after_floor_split : LateClosure Six ↔
    (∀ i, WellFounded (MovingSide .early i) ∧
      WellFounded (InRegion OutsideFloor (MovingSide .split i))) ∧ WellFounded Remote

theorem after_floor_early : LateClosure Six ↔
    (∀ i, WellFounded (InRegion OutsideFloor (MovingSide .early i)) ∧
      WellFounded (InRegion OutsideFloor (MovingSide .split i))) ∧ WellFounded Remote

theorem after_floor_remote : LateClosure Six ↔
    (∀ i, WellFounded (InRegion OutsideFloor (MovingSide .early i)) ∧
      WellFounded (InRegion OutsideFloor (MovingSide .split i))) ∧
    WellFounded (InRegion OutsideFloor Remote)

theorem floor_gap :
    ¬Six Floor.F ∧ Under Floor.F (Stages.startTape 1) ∧
    Raw.case (Stages.startTape 1)=.M ∧ Ranked (Stages.startTape 1).dropLast ∧
    ¬Six (Stages.startTape 1)
```

### [CarriedRoots](../../../lean/LogicUnity/Lanes/AstraA8/CarriedRoots.lean)

```lean
theorem carries_roots (hh : 3<h) (ad : V.length+1=h+1)
    (v : Valid U) (l : LongTail U) (a : Carries V h (h+1) U) (k : ℕ) :
    let X := U++RawTransientClosure.copies (U.length+1) [rt (U.length+1)] k
    Valid X ∧ LongTail X ∧ Carries V h (h+1) X

theorem carried_pointer (hh : 3<h) (ad : V.length+1=h+1)
    (v : Valid U) (l : LongTail U) (a : Carries V h (h+1) U)
    (rd : Ranked (V++[pt h (h+1)]))
    (u : Under Floor.F (Two.placed (U++[rt (U.length+1)]++[pt (U.length+1) (U.length+2)])
      V h (h+1))) :
    Ranked (Two.placed (U++[rt (U.length+1)]++[pt (U.length+1) (U.length+2)]) V h (h+1))

theorem PairStage.short_frame (s : PairStage P h j D c) (short : D.length≤1) :
    Ranked (frameAt (host P h++D) h c (j+1))
```

### [FrameTests](../../../lean/LogicUnity/Lanes/AstraA8/FrameTests.lean)

```lean
theorem PairStage.frame_under (s : PairStage P h j D c) :
    Under Floor.F (newFrame P h D c j)

theorem PairStage.frame_read (s : PairStage P h j D c) :
    Ranked (newFrame P h D c j) ↔ Ranked (readFrame P h D c j)

theorem bo_frame_tests : Ranked Named.bo ↔ LongFrame ∧ OverFrame
```
