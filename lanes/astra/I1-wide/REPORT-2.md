# I1-wide, second run

**Both census patterns are ranked. No completion ever fires on either path.**
The Lean proofs cover every reachable call. The six-entry clean problem
remains open, with a sharper exact reduction. In particular a jump from
(a,b) to (c,d) forces an old bad pair with source exactly c. I found no
infinite path.

All six new files are in [AstraA8](../../../lean/LogicUnity/Lanes/AstraA8/).
The first seven files are unchanged.

| Entry point | Result |
| --- | --- |
| [Census](../../../lean/LogicUnity/Lanes/AstraA8/Census.lean), [Packets](../../../lean/LogicUnity/Lanes/AstraA8/Packets.lean) | Both starts and an unconditional class with movable names 0, 1, 2 and arbitrarily many five-entry rows |
| [Relay](../../../lean/LogicUnity/Lanes/AstraA8/Relay.lean), [Six](../../../lean/LogicUnity/Lanes/AstraA8/Six.lean) | Clearance through the tied exit, the exact residual `six_iff`, and two ranked controls |
| [Loose](../../../lean/LogicUnity/Lanes/AstraA8/Loose.lean), [FiveFrontier](../../../lean/LogicUnity/Lanes/AstraA8/FiveFrontier.lean) | A necessary obstruction for any completion-free raw failure of width at most five, exact for an auxiliary relation |

## The census

I checked the capped observation first. For the first 400 calls the script
compares M against Copied on every transient call. Thereafter it checks
the predecessor at each newly copied five. The old prefix is unchanged,
the initial gap is complete, and these are the only suitable rows in
these runs. The script uses a 100,000-call cap and a million-row cap.

| Last row above the root | Length at 400 | Calls run | Peak length | Outcome |
| --- | ---: | ---: | ---: | --- |
| (2,4,5)/1 | 3,192 | 7,370 | 1,021,533 | length cap |
| (0,1,4,5)/1 | 35 | 6,570 | 55 | base |

These counts are computational. Both rank and absence of completion are
proved independently of these caps by `Five.first_ranked` and
`Five.second_ranked`. The proof does not calculate ordinal values.

### Why the projection works

Omit the last two addresses of each row. A protected triple starting at c
has rows (h), (h,c), (h,c,c+1) at c, c+1, c+2. In `Packed` every five
ends such a triple, and no three- or four-entry row has lower cut c+1
or c+2. Its other parameters may mention those positions. The original
base and root form such a triple. The first start enters this class
after two calls and the second after one. The tails over the original
base and root are then

    first    (0,1)  (4)  (4,5)  (4,5,6)
    second   (1)    (1,4)       (1,4,5)

A successful short copy takes a suffix. If it contains a five it must
contain the whole triple. An external short source stays fixed or lands
on the cut, so it cannot enter an old protected position. An internal
source translates with its triple. A terminal five copies only the first
row (h) of the triple, sending h to c+1. Its new short source c+1 is
allowed because that triple just dissolved. Consecutive gap ends force
stability even when h moves. A terminal root can simply pop.

Project each five to (c+1) at its own address, leaving all other rows
unchanged. Successful short copies commute with projection since the
projected row keeps a subset of the entries and projection commutes with
renaming. A blocked copy may become possible after projection. This is
why the proof uses strict prefix descent for a deletion. A transient
five makes no change on the projection and decreases the number of
fives. Induct on accessibility for the transitive closure of calls on
the projection, then on the number of fives. A-R737 supplies the first
accessibility proof. `pack_call` proves both the descent and preservation
of the class. `packed_dry` propagates absence of completion along actual
raw paths.

## A sharper clean frontier

Keep the notation of [run 1](REPORT.md). The failing terminal r is over
a ranked prefix Z, c is its lower cut and p is the late image of the
source of a copied t. Minimize bad pairs first by source, then by cost,
where cost is the head except that equality to the source costs zero.
The target in `Follow` retains Z. Its prefix W has the form Z followed
by an image of a supported tail B.

### The copied pair

For r = (a,b,c,d,n,n+1)/2 and t a pair (a,b), the transported pair
is (c,d). Its failure forces a successful copy. The entire suffix
W[d,end) is clear of names strictly between c and d. The following
point closes the same-source descent that was missing in run 1.

Suppose an exit from this pair copy has source d again. Its donor in
W mentions c. Call the new terminal q. Every parameter of q below d
is strictly below c. In fact the pair moved c to d and fixed only the
smaller names. If q is a high-headed transient, its upper cut is
strictly above d. That cut must come from an internal name, since every
external image is at most d. Thus it reaches at least the first address
after W. The new span includes the original donor mentioning c. If q
has head below d, c lies in its moved band but is absent from q. The
copy is blocked. This is `stopped`. The argument works even if a long
sequence of internal calls preceded the exit.

This rules out a further wide jump at d. A tied exit can still be a
triple with head d or a limit with pointer d. Either can repeat a
suffix that still contains c. Clearance excludes only the **open**
interval (c,d). The newly attached part after the pair copy contains
no c. The part added to Z by the original /2 can have source c, but
then its cost is smaller by run 1's descent. Consequently a bad return
must use an old row y in Z[d,n) with source exactly c and cost at least
a. For this /2 case that means a high-headed row with a ≤ head(y) < c.
The old row itself lies in a ranked prefix. Its pair must admit some
bad extension in the family.

`relay` keeps clearance, the original prefix and safety of exits below
d through the tied case. `pair_return` gives the conclusion above. A
transported pair with head strictly below c cannot fail, since clearance
then forces every lower exit strictly below c (`low_pair`).

### Exact residual at width six

`six_closed` checks closure under raw calls and prefixes containing the
base. `six_iff` reduces rank of this entire class to extensions satisfying
`SixGap`. In all cases r has length six, the copied row jumps strictly
past c, and the literal linked failure of run 1 is retained. There is
only one possible late image, d for /2 and the fourth parameter for /3.

* A jumping triple or limit needs an old bad pair in Z[p,n) with source
  in [c,p). The triple case is new.
* A jumping four-entry row needs the clearance and old return at c
  proved above. Its transported head must equal c. It cannot be below c
  by `low_pair`, or strictly between c and p by uniqueness of the late
  image. In /3 the single moved name lands above c, so this pair case
  requires /2.
* For a jumping six-entry high-headed transient the old suffix Z[p,n)
  must pass the band test of the transported terminal. Explicitly, every
  name x there in [act(head(t)),p) is at most c and must be act(z) for a
  parameter z of the original t strictly below its source. This is
  `OldBand`. A root cannot jump.

For the last case, the upper cut of the transported terminal exceeds p.
Uniqueness of the late image forces this upper cut to come from an
internal address, so the new copy has to include all of Z[p,n). The
preserved stamp recovers each pre-source parameter from t, even after
internal calls. Thus the test can be applied directly to the original
tape. It also excludes every name strictly between c and p in this
case, since the transported head lies below p and hence at most c.

The equivalence leaves these cases open. In particular I have no proof
that an old pair satisfying the cost bound is always safe.

### Attempts to realize a second jump

`Tests.blocked_second` starts with roots 3,4, pair (3,4) at 5, triple
(3) at 6, root 7, (3,5,6,7,8,9)/3 at 8, and (3,4,5,6,9,10)/2.
After the pair (5,6) fires the terminal is (3,6,9,10,11,12)/3.
It could send 3 to 10, but row 8 still mentions 5. The terminal is
deleted. This failed construction led to `stopped`.

`Tests.old_return` shows why the endpoint c must be treated separately.
Keep the same first five rows, then pair (3,5), triple (5), and
(3,4,5,6,8,9)/2. The next two terminals are pair (5,6) and triple (6).
The third call copies the old pair (3,5) again. This realizes the
geometry of the return, including the cost equality. Both controls
are ranked. Neither witnesses badness.

## Moving the base in general

`Loose.Move` permits a pop at every letter and an ordinary successful
copy at every letter of positive lower cut. It uses row addresses from
1, with no row for 0. It imposes no fixed base on the **source word**
in an attachment. Contexts of length zero and one occur naturally.
This also allows the source root to be copied when its transported
image becomes a transient five. Requiring the two raw steps to mirror
in that situation would be false. `Loose.attach` transports ordinary
copies under an increasing map on the supported names. It needs no
condition fixing 0, 1 or 2. The proof of `Ren.entry` checks the index
bound on each lookup because a default value of 0 need not be fixed.

The advantage of width five is that at most one parameter precedes
the cut. Minimize the head h of a bad extension reachable from P under
these auxiliary moves. Treat the sole parameter of a triple as its
head. A bad triple forces a bad pair at a strictly earlier source, so
every bad source is strictly above h. In the exit from the minimal
extension, the donor source is at most h by copyability. A donor head
below h would stay fixed, contradicting minimality. Thus its head and
source both equal h, forcing the donor to be a triple.

This triple now points to the image p of h. Its failure forces a bad
exit below p. No such exit can come from the new tail, whose images
are below h, equal to p, or internal. Hence some old row in Z[p,end)
has head at least h and source strictly between h and p, with a bad
pair. A four-entry terminal would forbid this old row in the suffix it
just copied. Only a five (h,c,d,i,i+1)/2 remains, with p=d. This is
`Loose.Gap`. The lower bound here is h, not c.

`Loose.iff_gap` is exact for auxiliary accessibility. For a valid raw
pattern of width at most five with no completion on any reachable M
call, `Loose.valid_dry_obstruction` proves the corresponding **necessary**
condition. Even the path to the witness stays on valid patterns, since
a five at its end requires a five throughout. The path may still pop
early, copy a root or skip a completion. I have no converse identifying
auxiliary failure with raw failure. The two census proofs bypass this
issue entirely. `Five.scheduled` uses the other lane's
`Band.copy_schedule` to certify a single ordinary M from empty insertion
lists at moved gap ends in the old stable prefix. I did not analyze
calls with nonempty insertions.

## Conjecture and next step

I expect the clean width-six class to be ranked. The retained donor
blocks the most direct attempt to iterate a jump, and a return at
equal cost is realizable even in a ranked example. These facts favor
keeping the actual donor and its position in the proof.

**Next step.** Keep an explicit witness for the old return at c in
the pair case. Replace the bad-pair conclusion by the actual linked
failure inside the repeat at d, including the position of its donor.
Test whether the return's upper cut reaches this donor. A return that
reaches it must copy its own old reference to c. A return that misses
it leaves a shorter interval to compare. The cost-equality control
above makes it important to track which occurrence survives, even for
identical pairs. This proposal is unproved.

## Reproduction and audit

From the repository root run

```sh
python3 -B lanes/astra/I1-wide/packets2.py
cd lean
lake build LogicUnity.Lanes.AstraA8.Census LogicUnity.Lanes.AstraA8.Six LogicUnity.Lanes.AstraA8.FiveFrontier
```

The targeted build succeeded, including all six new files. Every printed
axiom check gave only propext, Classical.choice, Quot.sound or a subset.
The new files contain no sorry or native_decide. No failed Lean files
remain.

## Exact Lean statements

These declarations are copied from the six files with proofs omitted.
The common namespace is LogicUnity.Lanes.AstraA8. R abbreviates Row × ℕ
and A abbreviates Acc (StepR rawStep). The source files contain the
auxiliary lemmas and binder declarations.

### Packets.lean

`LogicUnity.Lanes.AstraA8.Five`

```lean
def tri (h c : ℕ) : R := ([h,c,c+1],1)

def mid (h c : ℕ) : R := ([h,c,c+1,c+2],1)

def last5 (h c : ℕ) : R := ([h,c,c+1,c+2,c+3],2)

def Packed (P : Pat) :=
  ∀ r∈P, 4<r.1.length → ∃ h c, r=last5 h c ∧ tri h c∈P ∧ mid h c∈P ∧
    ∀ t∈P,t.1.length≤4 → cutLo t≤c ∨ c+2<cutLo t

def proj (r : R) : R := if r.1.length≤4 then r else (r.1.drop 2,1)

def Dry (P : Pat) := ∀ Q, RawLiteralReach.Reaches P Q → Raw.case Q=.M → M Q=copied Q

theorem Packed.suffix (g : Packed (Z++[r])) (v : Valid (Z++[r])) (vz : Valid Z)
    (s : r.1.length≤4) (fit : Fits r (Z.drop (cutLo r-1))) :
    Packed (Z++(Z.drop (cutLo r-1)).map (mapRow (act r)))

theorem Packed.five_copy (g : Packed (Z++[last5 h c])) (v : Valid (Z++[last5 h c]))
    (vz : Valid Z) :
    copied (Z++[last5 h c])=some (Z++[tri (c+1) (c+2)])

theorem short_sim (g : Packed (Z++[r])) (v : Valid (Z++[r])) (vz : Valid Z)
    (sm : r.1.length≤4) (cp : copied (Z++[r])=some Q) :
    Packed Q ∧ rawStep ((Z++[r]).map proj) 0=some (Q.map proj)

def count (P : Pat) := (P.filter (fun r=>decide (4<r.1.length))).length

theorem pack_call (v : Valid P) (g : Packed P) :
    (Raw.case P=.M → M P=copied P) ∧
    ∀ Q, StepR rawStep Q P → Packed Q ∧
      (TransGen (StepR rawStep) (Q.map proj) (P.map proj) ∨
       Q.map proj=P.map proj ∧ count Q<count P)

theorem packed_ranked (v : Valid P) (g : Packed P) : Ranked P

theorem packed_dry (v : Valid P) (g : Packed P) : Dry P
```

### Census.lean

`LogicUnity.Lanes.AstraA8.Five`

```lean
def first := base++[last5 0 1,tri 2 4]

def second := base++[last5 0 1,([0,1,4,5],1)]

def first1 := base++[last5 0 1,([0,1,4,5],1),([0,1,4,5,6],2)]

def first2 := base++[last5 0 1,([0,1,4,5],1),tri 4 5,mid 4 5,last5 4 5]

def second1 := base++[last5 0 1,tri 1 4,mid 1 4,last5 1 4]

theorem first_ranked : Ranked first ∧ Dry first

theorem second_ranked : Ranked second ∧ Dry second
```

### Relay.lean

`LogicUnity.Lanes.AstraA8`

```lean
def ClearAt (c p : ℕ) (W : Pat) :=
  OnRows (fun x=>x≤c ∨ p≤x) (W.drop (p-1))

theorem stopped {Qrow : R} (v : Valid (W++[r])) (h : 3≤hd r) (len : r.1.length≤4)
    (vw : Valid W) (m : t∈spanRows W r) (l : src t<cutLo r)
    (same : act r (src t)=cutLo r)
    (s : OnRows (Dom r) (B++[Qrow]))
    (w : Valid (W++B.map (mapRow (act r))++[mapRow (act r) Qrow]))
    (eq : cutLo (mapRow (act r) Qrow)=cutLo r)
    (ok : Fits (mapRow (act r) Qrow)
      (spanRows (W++B.map (mapRow (act r))) (mapRow (act r) Qrow))) :
    hd (mapRow (act r) Qrow)=cutLo r

theorem relay (cl : Closed D) (cp : c<p) (early : ∀ x,x<c→∀ b,¬Bad D x b)
    : ∀ k W r, Z<+:W → ClearAt c p W → Valid W → Valid (W++[r]) → Clean (W++[r]) →
      D (W++[r]) → A W → src r=p → cost p (hd r)=k →
      (∀ t∈W.drop (p-1),src t<p→¬Bad D (src t) (hd t)) →
      ((hd r=c ∧ r.1.length≤4) ∨ hd r=p ∨ hd r<3) → A (W++[r])

theorem pair_return (cl : Closed D) (v : Valid (Z++[r])) (h : 3≤hd r)
    (early : ∀ q,q<cutLo r→∀ b,¬ Bad D q b)
    (small : ∀ b,cost (cutLo r) b<cost (cutLo r) (hd r)→¬ Bad D (cutLo r) b)
    (l : src t<cutLo r) (jump : cutLo r<act r (src t))
    (len : t.1.length=4) (head : act r (hd t)=cutLo r)
    (follow : Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r)
      (src t) (hd t) (stamp t)) :
    let p := act r (src t)
    ClearAt (cutLo r) p Z ∧
      (∃ y∈Z.drop (p-1), src y=cutLo r ∧ Bad D (src y) (hd y) ∧
          cost (cutLo r) (hd r)≤cost (cutLo r) (hd y))

theorem triple_return (cl : Closed D) (v : Valid (Z++[r])) (h : 3≤hd r)
    (early : ∀ q,q<cutLo r→∀ b,¬ Bad D q b)
    (small : ∀ b,cost (cutLo r) b<cost (cutLo r) (hd r)→¬ Bad D (cutLo r) b)
    {t : R} (l : src t<cutLo r)
    (_jump : cutLo r<act r (src t)) (len : t.1.length=3)
    (follow : Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r)
      (src t) (hd t) (stamp t)) : Return D Z r (act r (src t))

theorem low_pair (cl : Closed D) 
    (early : ∀ q,q<cutLo r→∀ b,¬ Bad D q b)
    (jump : cutLo r<act r (src t)) (len : t.1.length=4)
    (follow : Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r)
      (src t) (hd t) (stamp t)) : cutLo r≤act r (hd t)

def RelayJump (D : Pat→Prop) (Z : Pat) (r : R) :=
  ∃ t∈spanRows Z r, src t<cutLo r ∧ cutLo r<act r (src t) ∧
      Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r) (src t) (hd t) (stamp t) ∧
      (hd t=0 → Return D Z r (act r (src t))) ∧
      (t.1.length=3 → Return D Z r (act r (src t))) ∧
      (t.1.length=4 → cutLo r≤act r (hd t)) ∧
      (t.1.length=4 → act r (hd t)=cutLo r →
        let p := act r (src t)
        ClearAt (cutLo r) p Z ∧
          (∃ y∈Z.drop (p-1), src y=cutLo r ∧ Bad D (src y) (hd y) ∧
          cost (cutLo r) (hd r)≤cost (cutLo r) (hd y)))

def RelayClosure (D : Pat→Prop) :=
  ∀ Z r, Valid Z → Valid (Z++[r]) → Clean (Z++[r]) → D (Z++[r]) →
    3≤hd r → Raw.case (Z++[r])=.M → RelayJump D Z r → Ranked Z → Ranked (Z++[r])

theorem clean_iff_relayClosure (cl : Closed D) :
    (∀ P, Valid P → Clean P → D P → Ranked P) ↔ RelayClosure D

theorem pair_two {a b c d n : ℕ} (ab : a<b) (bc : b<c) (cd : c<d) (_dn : d<n)
    (eq : r=([a,b,c,d,n,n+1],2)) (ht : hd t=a) (st : src t=b) :
    act r (hd t)=cutLo r ∧ act r (src t)=d
```

### Six.lean

`LogicUnity.Lanes.AstraA8`

```lean
def Width (P : Pat) := ∀ r∈P,r.1.length≤6

def Six (P : Pat) := Valid P ∧ Clean P ∧ Width P

theorem six_closed : Closed Six

def OldBand (Z : Pat) (r t : R) :=
  let p := act r (src t)
  ∀ y∈Z.drop (p-1), ∀ x∈y.1, act r (hd t)≤x → x<p →
    x≤cutLo r ∧ ∃ z∈t.1,z<src t ∧ act r z=x

theorem old_band {D : Pat→Prop} (v : Valid (Z++[r])) (h : 3≤hd r)
    (one : OnlyLate r (act r (src t))) (lt : src t<cutLo r)
    (jump : cutLo r<act r (src t)) (high : 3≤hd t)
    (f : Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r)
      (src t) (hd t) (stamp t)) : OldBand Z r t

def SixGap (Z : Pat) (r : R) :=
  r.1.length=6 ∧ ∃ t∈spanRows Z r, src t<cutLo r ∧ cutLo r<act r (src t) ∧
    Follow Six (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r) (src t) (hd t) (stamp t) ∧
    let p := act r (src t)
    (t.1.length=6 ∧ 3≤hd t ∧ OldBand Z r t ∨
      ∃ y∈Z.drop (p-1), cutLo r≤src y ∧ src y<p ∧ Bad Six (src y) (hd y)) ∧
    (t.1.length=4 → act r (hd t)=cutLo r ∧ ClearAt (cutLo r) p Z ∧
      ∃ y∈Z.drop (p-1), src y=cutLo r ∧ Bad Six (src y) (hd y) ∧
        cost (cutLo r) (hd r)≤cost (cutLo r) (hd y))

theorem six_gap (u : Six (Z++[r])) (h : 3≤hd r) (go : Raw.case (Z++[r])=.M)
    (j : RelayJump Six Z r) : SixGap Z r

theorem six_iff :
    (∀ P, Valid P → Clean P → Width P → Ranked P) ↔
      ∀ Z r, Six (Z++[r]) → 3≤hd r → Raw.case (Z++[r])=.M →
        SixGap Z r → Ranked Z → Ranked (Z++[r])


```

`LogicUnity.Lanes.AstraA8.Tests`

```lean
def initial : Pat := base++[nodeRow 0 3,nodeRow 0 4,([3,4,5,6],1)]

def old := initial++[([3,5,6,7],1),([5,7,8],1)]

def return0 := old++[([3,4,5,6,8,9],2)]

def return1 := old++[([5,6,8,9],1)]

def return2 := old++[([3,6,8,9],1),([6,9,10],1)]

def return3 := old++[([3,6,8,9],1),([3,5,9,10],1),([5,10,11],1),([3,9,11,12],1)]

theorem old_return :
    Valid return0 ∧ Clean return0 ∧ Ranked return0 ∧
    rawStep return0 0=some return1 ∧ rawStep return1 0=some return2 ∧
    rawStep return2 0=some return3

def wide := initial++[([3,6,7],1),nodeRow 0 7,([3,5,6,7,8,9],3)]

def block0 := wide++[([3,4,5,6,9,10],2)]

def block1 := wide++[([5,6,9,10],1)]

def block2 := block3++[([3,6,9,10,11,12],3)]

def block3 := block4++[nodeRow 0 10]

def block4 := wide++[([3,9,10],1)]

theorem blocked_second :
    Valid block0 ∧ Clean block0 ∧ Ranked block0 ∧
    rawStep block0 0=some block1 ∧ rawStep block1 0=some block2 ∧
    Raw.case block2=.del ∧ rawStep block2 0=some block3 ∧ rawStep block3 0=some block4
```

### Loose.lean

`LogicUnity.Lanes.AstraA8.Loose`

```lean
def Good (P : Pat) := ∀ j (hj : j<P.length), RowAt (j+1) P[j] ∧ P[j].1.length≤5

def body (Z : Pat) (r : R) := (spanRows Z r).map (mapRow (act r))

def Move (Q P : Pat) :=
  ∃ Z r, P=Z++[r] ∧ (Q=Z ∨ (1≤cutLo r ∧ Fits r (spanRows Z r) ∧ Q=Z++body Z r))

abbrev Ok := Acc Move

abbrev Reach (P Q : Pat) := ReflTransGen Move Q P

def Mark (n : ℕ) (S : ℕ→Prop) (E : ℕ→ℕ→ℕ→Prop) (V : Pat) :=
  OnRows S V ∧ ∀ t∈V, cutLo t≤n → E (cutLo t) (hd t) t.1.length

def Exit (H K V : Pat) (S : ℕ→Prop) (f : ℕ→ℕ) (p b n : ℕ) :=
  ∃ B t, cutLo t=p ∧ hd t=b ∧ t.1.length=n ∧ OnRows S (B++[t]) ∧
    Reach (H++V) (H++B++[t]) ∧ Good (H++B++[t]) ∧ Ok (H++B++[t]) ∧
    let W := K++B.map (mapRow f)
    let q := mapRow f t
    cutLo q=f p ∧ hd q=f b ∧ Reach (K++V.map (mapRow f)) (W++[q]) ∧
    Good (W++[q]) ∧ Ok W ∧ ¬Ok (W++[q])

theorem attach (F : Ren H.length K.length S f) (ak : Ok K)
    (g : Good (H++V)) (a : Ok (H++V)) (m : Mark H.length S E V)
    (w : Good (K++V.map (mapRow f)))
    (safe : ∀ p b n, E p b n → ¬Exit H K V S f p b n) :
    Ok (K++V.map (mapRow f))

def Link (Z : Pat) (r t : R) := Exit (Z.take (cutLo r-1)) Z (spanRows Z r)
  (Dom r) (act r) (cutLo t) (hd t) t.1.length

theorem exit_of_failure (g : Good (Z++[r])) (a : Ok Z) (fail : ¬Ok (Z++[r])) :
    1≤cutLo r ∧ Fits r (spanRows Z r) ∧ ∃ t∈spanRows Z r, cutLo t<cutLo r ∧ Link Z r t
```

### FiveFrontier.lean

`LogicUnity.Lanes.AstraA8.Loose`

```lean
def Bad (P : Pat) (p b : ℕ) :=
  ∃ Z r, Reach P (Z++[r]) ∧ Good (Z++[r]) ∧ Ok Z ∧ ¬Ok (Z++[r]) ∧ cutLo r=p ∧ hd r=b

def Gap (P Z : Pat) (r : R) :=
  r.1.length=5 ∧ hd r<cutLo r ∧ Fits r (spanRows Z r) ∧
  (∃ t∈spanRows Z r,t.1.length=3 ∧ hd t=hd r ∧ cutLo t=hd r ∧
    act r (cutLo t)=cutHi r ∧ Link Z r t) ∧
  (∃ y∈Z.drop (cutHi r-1),hd r≤hd y ∧ hd r<cutLo y ∧ cutLo y<cutHi r ∧
    Bad P (cutLo y) (hd y))

theorem obstruction (g : Good P) (no : ¬Ok P) :
    ∃ Z r, Reach P (Z++[r]) ∧ Good (Z++[r]) ∧ Ok Z ∧ ¬Ok (Z++[r]) ∧ Gap P Z r

theorem iff_gap (g : Good P) :
    Ok P ↔ ∀ Z r, Reach P (Z++[r]) → Good (Z++[r]) → Ok Z → Gap P Z r → Ok (Z++[r])

theorem raw_ranked (v : Valid P) (g : Good P) (dry : Five.Dry P) (a : Ok P) : Ranked P

theorem dry_obstruction (v : Valid P) (small : ∀ r∈P,r.1.length≤5) (dry : Five.Dry P)
    (no : ¬Ranked P) :
    ∃ Z r, Reach P (Z++[r]) ∧ Good (Z++[r]) ∧ Ok Z ∧ ¬Ok (Z++[r]) ∧ Gap P Z r


```

`LogicUnity.Lanes.AstraA8.Five`

```lean
theorem scheduled {Z Q : Pat} {t : R} (v : Valid (Z++[t])) (st : Stable Z)
    (cp : copied (Z++[t])=some Q)
    (clear : ∀ r∈spanRows Z t, suitable r.1=true → Band.moved t (gapHi r) →
      ∀ w, remap t r=some w → inserted Z (gapLo w) (gapHi w)=[]) :
    M (Z++[t])=some Q


```

`LogicUnity.Lanes.AstraA8.Loose`

```lean
def ValidMove (Q P : Pat) := Move Q P ∧ Valid Q ∧ Valid P

theorem valid_dry_obstruction (v : Valid P) (small : ∀ r∈P,r.1.length≤5) (dry : Five.Dry P)
    (no : ¬Ranked P) :
    ∃ Z r, ReflTransGen ValidMove (Z++[r]) P ∧ Valid (Z++[r]) ∧ Good (Z++[r]) ∧
      Ok Z ∧ ¬Ok (Z++[r]) ∧ Gap P Z r
```
