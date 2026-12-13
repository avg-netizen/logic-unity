# I1-wide, run 9

**Stationary is closed.** [Stationary](../../../lean/LogicUnity/Lanes/AstraA8/Stationary.lean)
proves the stronger result that every Stationary edge has an accessible
later output. On valid outputs this is equivalent to rank existence.

```lean
theorem Stationary.paid (e : Stationary y x) : A y.output
theorem stationary_wf : WellFounded Stationary
theorem after_stationary : LateClosure Six ↔
    (∀ i, WellFounded (MovingName i)) ∧ WellFounded Remote
```

**MovingName and LateClosure Six remain open.** I did not take up
Remote. The strongest reduction separates two remaining MovingName
tests in [MovingSides](../../../lean/LogicUnity/Lanes/AstraA8/MovingSides.lean).

```lean
theorem split_ninth : LateClosure Six ↔
    (∀ i, WellFounded (MovingSide .early i) ∧ WellFounded (MovingSide .split i)) ∧
    WellFounded Remote
```

The same split holds inside each run-8 region over a ranked strict
prefix (`split_relative`). The moving tests require a repeat and a
second call, both with their prefixes inside the later K. They have
no unranked endpoint premise. The negative rank statements below
are consequences *conditional* on an unranked output. No unranked
pattern has been exhibited.

I write x.K, x.H and x.f for x.op.K, x.op.H and x.op.f. Row addresses
are one-based. Prefix lengths and Lean indices start at zero.

## Why the comparison survives protection

Freeze k = |x.K|. Compare the sets of names ≤ k occurring in two rows.
The largest differing name belongs to the larger row. This uses the
support idea of the protected boundary budget, with one common cutoff
for every later position and all entries retained. There are no
nontrivial completions in Six. [FrozenSupport](../../../lean/LogicUnity/Lanes/AstraA8/FrozenSupport.lean)
proves that a strict upper bound on **each** row beyond k propagates to
every unranked Below descendant. The old K is ranked, so no passage
through K or shorter is possible. Prefix extraction just removes rows.

* M starting at or below k loses the caller's head. Every old image
  at least that head is strictly larger and occurs in the caller.
  All copied rows are therefore strictly smaller than the caller.
* M starting above k copies rows already in the bounded tail and can
  only keep a subset of each donor's old names.
* A limit uses the same split with the node's source as lost name.
  Block zero is retained. The comparison applies to every later block.

Now take the terminal q responsible for the last switch producing y.
`Growth.caller` gives the two Below paths through that terminal. For a
copy let a be its head, for a repeat its source. Then a occurs in q and
a ≤ |y.H|+1. All external images of y at least a are strictly larger
than a and occur in q. On a FixedCut the old argument is nonempty and
its input fits inside x.K, so a ≤ k. If the maps agree on the external
names actually used by x, every tail row of x.output is strictly below
q. Internal names map above k. An unranked y.output would thus force q
strictly below itself. This proves `FixedCut.changed`.

The proof also covers direct last-row failures under `Stationary.insert`.
The comparison is uniform over all possible first differences. Once
a row enters a longer protected K it keeps its bound, and the same
bound still applies to the next live row. No assumption that a failure
projects directly is needed.

[FirstDifference](../../../lean/LogicUnity/Lanes/AstraA8/FirstDifference.lean)
proves the position comparison itself. On any Below path from Six,
either the result is a prefix or at the first differing position the
budget has strictly decreased. This is transitive even across prefix
extractions. `Spaced.first` records the position in y.K with persistence
through **every** extension, and `Stationary.direct` combines the
comparison with insertion and exclusion of direct last-row failure.
The position may increase at a later edge. The uniform row bound above
is what closes Stationary.

## MovingName and the old image

[MovingRead](../../../lean/LogicUnity/Lanes/AstraA8/MovingRead.lean)
compiles. Let p be the old image of i. For any moving edge to an
unranked output, i must actually occur in the old argument and p lies
in the old K. Compare every tail row with the caller of the later
switch, this time on names strictly below p. The initial bound holds
because the only exceptional image is omitted. The caller itself
breaks this bound. `MovingName.read` locates an intervening raw call
with source exactly p and head low or equal to p. Its child breaks
the bound. A second use of frozen support excludes all sources strictly
between p and the end of the old K. No ranked-prefix assumption on
this intermediate call has been made. MovingName remains open.

[MovingCaller](../../../lean/LogicUnity/Lanes/AstraA8/MovingCaller.lean)
compiles. The later caller is a six-entry failure directly over y.K,
with i immediately before the source and with the later argument a
prefix of its actual span. For each horizon k from |H|+1 through p−1,
a row of x.K after k must meet or exceed the caller on names through k.
The donor can depend on k.

## The retained read

Select the **last** loss on the finite Below witness. `BoundedFrom.last_loss`
preserves the prefix T immediately before that call. A later return
to T or any shorter prefix restores the bound. The selected T is thus
a prefix of y.K, itself ranked. [RetainedRead](../../../lean/LogicUnity/Lanes/AstraA8/RetainedRead.lean)
proves that this is a failure over T, and that its actual child repeats
T from p with a dyadic block count. A triple gives two blocks. Both
Flex and Light at p fail on T.

Freeze at |T| with comparison row [p]. Every row added by the repeat
is strictly below [p] on these names. Thus no row beyond T can use a
name from [p,|T|] on the way to the new caller or its output. Since
the new image occurs in the caller, it lies strictly beyond all of T.
The saved intervals of successive reads are disjoint.

## A strict moving comparison

[MovingDistance](../../../lean/LogicUnity/Lanes/AstraA8/MovingDistance.lean)
compiles. Use |K|+1−p, the number of rows of K from p inclusive.
If the next caller occurs anywhere in the retained repeat, this
number strictly decreases. Its source row before the shift agrees on
all names below p. Thus it cannot be one of the extra rows of T beyond
K, which have the strict bound through p−1. The later image is past
T and must come from an address at least p, translated by the same
amount as the caller's own address. The donor ends at or before |K|,
and the caller ends at |y.K|+1. This accounts for the strict unit.

## Exact moving residual

[MovingTest](../../../lean/LogicUnity/Lanes/AstraA8/MovingTest.lean)
compiles, including `moving_iff`, `ninth_iff` and `ninth_relative`.
Distance can be sampled nondecreasing. Then a second retained call
after the repeat is mandatory. Its child supplies a six-entry row with
support at least that of the later caller below p, third-last entry at
least p, and distance from that entry to its owner at least the old
distance, on a passage to the caller. The selection retains the prefix
by taking the last transition from absence to presence of such a row.
The source of that call is either below p, with strictly larger support
than the new row below p, or above |T|, splitting the donor's third-last
entry from its owner. This last comparison has not been closed.

## What remains of MovingName

Let q be the later caller, p the old image, T the prefix at the
retained read, and d = |x.K|+1−p. Call a row long in this paragraph if
it has six entries, is not strictly below q on names less than p,
its third-last entry is at least p and the difference between its
owner and that entry is at least d. The third-last entry of q is
the new image (`WideCaller.third`). Thus q is long on any sampled
edge with nondecreasing distance.

[MovingBirth](../../../lean/LogicUnity/Lanes/AstraA8/MovingBirth.lean)
proves there is no long row above T in the repeated child. The proof
pulls back any proposed long row to a donor in T. Its distance is
unchanged and its support through p−1 is unchanged, which violates
either the old distance bound or the strict bound on the extra rows
in T. [MovingLoss](../../../lean/LogicUnity/Lanes/AstraA8/MovingLoss.lean)
takes the last loss of this absence. The prefix W of that call extends T
and lies inside y.K. In the failure direction, `NewLong.ranked` makes
this a literal one-row failure over a ranked W. A long row in the child
need not itself be q.

[MovingCrossing](../../../lean/LogicUnity/Lanes/AstraA8/MovingCrossing.lean)
gives two cases for that call with terminal s.

1. **early** has src s < p. The new long row is strictly below s on
   names below p. The call must spend a larger support than q has
   there. The strict comparison uses the head for M and the source
   for a limit.
2. **split** has src s > |T|. An actual six-entry donor in W from
   src s onwards is at least q on names below p. Its third-last entry
   is strictly below src s. Otherwise this entry and the owner are
   translated together, and the donor would already be long by
   `LongRow.pull`. Thus the copied interval separates that entry from
   the owner. This includes an affine repeat leaving an external
   parameter fixed.

The gap [p,|T|] is excluded by the repeat bound. Neither case above
has been eliminated. `moving_region` samples nondecreasing distance
inside any endpoint predicate. On an infinite sampled chain all
outputs are unranked. Every comparison between two samples then
again admits the reduction to a repeat and one of the two cases.
`two_sides` proves that testing them separately suffices. If the early
relation is well-founded, every tail has some point with only split
comparisons to later points. Iterating this contradicts
well-foundedness of the split relation. This is a subsequence
argument, with no homogeneity claim for intervening calls.

## Failed approaches and single next step

The strict physical budget at the first difference persists but
the next difference can be farther right. For Stationary I bypassed
that issue with the common support bound. For MovingName the old p
can exceed every name below the cutoff in the new caller, so the
Stationary comparison on all names through x.K no longer follows.
Omitting p works up to the retained read. The distance comparison
then pays the literal repeat and internal transport, but an external
third-last entry can stay put while its owner moves arbitrarily far
in a repeat. The rank of the new history alone gives no comparison
with the rank of the old history.

I conjecture that the split case admits a descent on the **ranked
source of the interval containing the donor**. The donor and its
third-last entry have just been separated. The supporting evidence
is the strict distance result when they travel together and the
retained ranked W when they separate. The next step is to pull the
piece beginning at the donor's third-last entry back through the
split call, comparing it to the strict prefix of W before the donor.
Account for the extra part of W between that entry and the copy
source, including the possibility that the entry stays fixed. The
`Piece` bound for a transported suffix by itself does not pay that
part. No descent on the changing ranked contexts has been proved.

## Verification

On `work/i1-recovery-20261212`, Lean 4.32.0-rc1 compiled all 12
new modules in order without warnings. All 78 theorem names matched
their individual `#print axioms` outputs. The only reported axioms
were `propext`, `Classical.choice` and `Quot.sound`. No proof
placeholders, `native_decide`, bounded search, shared gate, commit
or push. Only new lane files were written. This is a focused check
using the existing compiled dependencies.

Reproduce from the repository root with the cached imports available.

```bash
cd lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for n in FrozenSupport Stationary FirstDifference MovingRead MovingCaller RetainedRead \
    MovingDistance MovingBirth MovingCrossing MovingLoss MovingTest MovingSides
do
  f="LogicUnity/Lanes/AstraA8/$n"
  lean "$f.lean" -o ".lake/build/lib/lean/$f.olean" || exit 1
done
```

## Exact theorem statements

The headers below are copied from the new files in namespace
`LogicUnity.Lanes.AstraA8.Transform`. Proofs are omitted. The linked
modules give the definitions and imports.

### [FrozenSupport](../../../lean/LogicUnity/Lanes/AstraA8/FrozenSupport.lean)

```lean
variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

theorem Lower.irrefl : ¬Lower k q q

theorem Lower.sub (h : Lower k t q) (s : ∀ x∈r.1, x≤k → x∈t.1) : Lower k r q

theorem Lower.trans (g : Lower k r t) (h : Lower k t q) : Lower k r q

theorem act_old (u : RowAt i r) (low : j<cutLo r) (hi : hd r≤act r j) (pos : 0<hd r) :
    hd r<act r j ∧ act r j∈r.1

theorem BoundedFrom.pre (h : BoundedFrom n k q P) (p : Q<+:P) : BoundedFrom n k q Q

theorem BoundedFrom.append (h : BoundedFrom n k q W) (l : n≤W.length)
    (a : ∀ r∈B, Lower k r q) : BoundedFrom n k q (W++B)

theorem BoundedFrom.last (h : BoundedFrom n k q (W++[r])) (l : n≤W.length) : Lower k r q

theorem BoundedFrom.copy (h : BoundedFrom n k q (W++[r])) (l : n≤W.length)
    (kn : k≤n) (safe : ¬ReadsGap n k (W++[r]))
    (u : RowAt (W.length+1) r) (hi : 3≤hd r) (fit : Fits r (spanRows W r)) :
    BoundedFrom n k q (W++(spanRows W r).map (mapRow (act r)))

theorem BoundedFrom.repeat (h : BoundedFrom n k q (W++[([0,1,2,p,i,j],3)]))
    (kn : k≤n) (safe : ¬ReadsGap n k (W++[([0,1,2,p,i,j],3)]))
    (l : n≤W.length) (pos : 3≤p) (le : p≤W.length) (m : ℕ) :
    BoundedFrom n k q (W.take (p-1)++RawTransientClosure.copies p (W.drop (p-1)) m)

theorem BoundedFrom.step (h : BoundedFrom n k q P) (s : Six P) (l : n<P.length)
    (kn : k≤n) (safe : ¬ReadsGap n k P) (go : StepR rawStep Q P) : BoundedFrom n k q Q

theorem BoundedTail.step (h : BoundedTail k q P) (s : Six P) (l : k<P.length)
    (go : StepR rawStep Q P) : BoundedTail k q Q

theorem BoundedTail.below (h : BoundedTail K.length q P) (s : Six P)
    (pre : K<+:P) (a : A K) (d : Below P Q) (bad : ¬A Q) : BoundedTail K.length q Q
```

### [Stationary](../../../lean/LogicUnity/Lanes/AstraA8/Stationary.lean)

```lean
variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

theorem CutEdge.caller (e : CutEdge y x) (nd : ¬TransGen (StepR rawStep) y.input x.input) :
    ∃ W q, Below x.output (W++[q]) ∧ Below (W++[q]) y.output ∧
      ∃ a∈q.1, a≤y.op.H.length+1 ∧
        ∀ j, j≤y.op.H.length → a≤y.op.f j → a<y.op.f j ∧ y.op.f j∈q.1

theorem Switch.caller (e : Switch y x) :
    ∃ W q, Below x.output (W++[q]) ∧ Below (W++[q]) y.output ∧
      ∃ a∈q.1, a≤y.op.H.length+1 ∧
        ∀ j, j≤y.op.H.length → a≤y.op.f j → a<y.op.f j ∧ y.op.f j∈q.1

theorem Growth.caller (e : Growth y x) :
    ∃ W q, Below x.output (W++[q]) ∧ Below (W++[q]) y.output ∧
      ∃ a∈q.1, a≤y.op.H.length+1 ∧
        ∀ j, j≤y.op.H.length → a≤y.op.f j → a<y.op.f j ∧ y.op.f j∈q.1

theorem Checked.frozen (a : n∈q.1) (le : n≤x.op.K.length)
    (cap : ∀ i, i≤x.op.H.length → Uses x i → n≤x.op.f i →
      n<x.op.f i ∧ x.op.f i∈q.1) : BoundedTail x.op.K.length q x.output

theorem Checked.break_bound (bad : ¬A y.output)
    (d : Below x.output (W++[q])) (v : Below (W++[q]) y.output) :
    ¬BoundedTail x.op.K.length q x.output

theorem FixedCut.changed (e : FixedCut y x) (bad : ¬A y.output) :
    ∃ i, i≤x.op.H.length ∧ Uses x i ∧ x.op.f i≠y.op.f i

theorem Stationary.paid (e : Stationary y x) : A y.output

theorem stationary_wf : WellFounded Stationary

theorem after_stationary : LateClosure Six ↔
    (∀ i, WellFounded (MovingName i)) ∧ WellFounded Remote
```

### [FirstDifference](../../../lean/LogicUnity/Lanes/AstraA8/FirstDifference.lean)

```lean
variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

open RawBoundaryCore RawBoundaryCompletion RawProtectedBoundary RawRelativeClosure

theorem budget_take (a : j<P.length) :
    atBudget (P.take (j+1)) j=atBudget P j

theorem FirstDrop.ne (d : FirstDrop P Q j) : P.take (j+1)≠Q.take (j+1)

theorem FirstDrop.left (d : FirstDrop P Q j) (e : W.take (j+1)=P.take (j+1)) :
    FirstDrop W Q j

theorem FirstDrop.right (d : FirstDrop P Q j) (e : W.take (j+1)=Q.take (j+1)) :
    FirstDrop P W j

theorem take_short (e : P.take i=Q.take i) (le : j ≤ i) : P.take j=Q.take j

theorem take_keep (p : Q<+:P) (le : j≤Q.length) : P.take j=Q.take j

theorem BudgetOrder.trans (a : BudgetOrder P W) (b : BudgetOrder W Q) : BudgetOrder P Q

theorem budget_order_step (s : Six P) (go : StepR rawStep Q P) : BudgetOrder P Q

theorem Below.budgets (s : Six P) (d : Below P Q) : BudgetOrder P Q

theorem Growth.below (e : Growth y x) : Below x.output y.output

theorem Spaced.first (e : Spaced y x) :
    ∃ j, x.op.K.length≤j ∧ FirstDrop x.output y.op.K j ∧
      ∀ Z, y.op.K<+:Z → FirstDrop x.output Z j

theorem Stationary.direct (e : Stationary y x) (endRow : x.arg=B++[t]) :
    Insert (x.op.K.length+1) x.output (y.op.K.length-x.op.K.length) (y.op.out x.arg) ∧
    (∃ j, x.op.K.length≤j ∧ FirstDrop x.output y.op.K j ∧
      FirstDrop x.output (y.op.out x.arg) j) ∧
    ¬Failure (y.op.out B) (mapRow y.op.f t)
```

### [MovingRead](../../../lean/LogicUnity/Lanes/AstraA8/MovingRead.lean)

```lean
variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

theorem BoundedFrom.survives (h : BoundedFrom n k q P) (lost : ¬BoundedFrom n k q Q)
    (sub : P<+:W) (next : Q<+:W) : P<+:Q ∧ P.length<Q.length

theorem BoundedFrom.last_loss (h : BoundedFrom K.length k q P)
    (s : Six P) (pre : K<+:P) (a : A K) (le : k≤K.length)
    (d : Below P Q) (bad : ¬A Q) (lost : ¬BoundedFrom K.length k q Q) :
    ∃ U V, Below P U ∧ StepR rawStep V U ∧ Below V Q ∧ ReadsGap K.length k U ∧
      BoundedFrom K.length k q U ∧ ¬BoundedFrom K.length k q V ∧
      U.dropLast<+:Q ∧ U.dropLast.length<Q.length

theorem MovingName.used (e : MovingName i y x) (bad : ¬A y.output) :
    Uses x i ∧ x.op.f i≤x.op.K.length

theorem MovingName.cap (e : MovingName i y x) {j : ℕ} (l : j≤x.op.H.length) :
    x.op.f j≤x.op.H.length+1 ∨ j=i

theorem MovingName.ceiling (e : MovingName i y x) (d : Below x.output (W++[q]))
    (bad : ¬A (W++[q])) (le : src q≤x.op.K.length) : src q≤x.op.f i

theorem MovingName.initial (e : MovingName i y x) (l : k<x.op.f i) (b : k≤x.op.K.length)
    (m : n∈q.1) (sm : n≤x.op.H.length+1) (lo : x.op.H.length+1≤k)
    (h : ∀ j, j≤y.op.H.length → n≤y.op.f j → n<y.op.f j ∧ y.op.f j∈q.1) :
    BoundedFrom x.op.K.length k q x.output

theorem MovingName.read (e : MovingName i y x) (bad : ¬A y.output)
    (d : Below x.output (W++[q])) (v : Below (W++[q]) y.output)
    (m : n∈q.1) (sm : n≤x.op.H.length+1)
    (h : ∀ j, j≤y.op.H.length → n≤y.op.f j → n<y.op.f j ∧ y.op.f j∈q.1) :
    SimpleRead x.output (W++[q]) x.op.K (x.op.f i) q
```

### [MovingCaller](../../../lean/LogicUnity/Lanes/AstraA8/MovingCaller.lean)

```lean
variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

theorem Switch.late_caller (e : Switch y x) (li : i≤y.op.H.length)
    (high : y.op.H.length+1<y.op.f i) :
    ∃ q, Below x.output (y.op.K++[q]) ∧ Below (y.op.K++[q]) y.output ∧
      3≤hd q ∧ y.op.f=act q ∧ y.op.H.length+1=cutLo q ∧ y.arg<+:spanRows y.op.K q

theorem Growth.late_caller (e : Growth y x) (li : i≤y.op.H.length)
    (high : y.op.H.length+1<y.op.f i) :
    ∃ q, Below x.output (y.op.K++[q]) ∧ Below (y.op.K++[q]) y.output ∧
      3≤hd q ∧ y.op.f=act q ∧ y.op.H.length+1=cutLo q ∧ y.arg<+:spanRows y.op.K q

theorem MovingName.donors (e : MovingName i y x) (bad : ¬A y.output)
    (d : Below x.output (y.op.K++[q])) (v : Below (y.op.K++[q]) y.output)
    (m : n∈q.1) (sm : n≤x.op.H.length+1)
    (h : ∀ j, j≤y.op.H.length → n≤y.op.f j → n<y.op.f j ∧ y.op.f j∈q.1) :
    Donors x i q

theorem MovingName.wide (e : MovingName i y x) (bad : ¬A y.output) :
    ∃ q, WideCaller i y q ∧ Failure y.op.K q ∧ Below (y.op.K++[q]) y.output ∧
      SimpleRead x.output (y.op.K++[q]) x.op.K (x.op.f i) q ∧ Donors x i q
```

### [RetainedRead](../../../lean/LogicUnity/Lanes/AstraA8/RetainedRead.lean)

```lean
variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

theorem Failure.simple_child (f : Failure W r) (lo : 3≤p) (eq : src r=p)
    (kind : hd r<3 ∨ hd r=p) (go : StepR rawStep Q (W++[r])) :
    ∃ k, Q=W.take (p-1)++RawTransientClosure.copies p (W.drop (p-1)) (2^(k+1))

theorem repeated_barrier (lo : 3≤p) (le : p≤W.length) (n : ℕ) :
    BoundedTail W.length ([p],0)
      (W.take (p-1)++RawTransientClosure.copies p (W.drop (p-1)) (n+1))

theorem Lower.singleton (h : Lower n r ([p],0)) (m : k∈r.1) (b : p≤k) : n<k

theorem MovingName.retain (e : MovingName i y x) (bad : ¬A y.output)
    (w : WideCaller i y q) (f : Failure y.op.K q)
    (read : SimpleRead x.output (y.op.K++[q]) x.op.K (x.op.f i) q)
    (after : Below (y.op.K++[q]) y.output) :
    Retained x y i q ∧ ∃ T r, x.op.K<+:T ∧ T<+:y.op.K ∧ T.length<y.op.f i ∧
      Failure T r ∧ src r=x.op.f i ∧ (hd r<3 ∨ hd r=x.op.f i) ∧
      ¬Flex (x.op.f i) T ∧ ¬Light (x.op.f i) T
```

### [MovingDistance](../../../lean/LogicUnity/Lanes/AstraA8/MovingDistance.lean)

```lean
variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

theorem WideCaller.image (w : WideCaller i y q) (l : i≤y.op.H.length)
    (late : y.op.H.length+1<y.op.f i) : y.op.f i∈q.1

theorem copies_origin (m : r∈RawTransientClosure.copies p B n) :
    ∃ t∈B, ∃ d, r=mapRow (sh p d) t

theorem shift_not_lower (lo : 3≤p) (d : ℕ) : ¬Lower (p-1) t (mapRow (sh p d) t)

theorem moving_distance {T : Pat} (kt : x.op.K<+:T)
    (v : Valid T) (u : RowAt (y.op.K.length+1) q)
    (lo : 3≤x.op.f i) (le : x.op.f i≤x.op.K.length)
    (far : T.length<y.op.f i) (hit : y.op.f i∈q.1)
    (h : BoundedFrom x.op.K.length (x.op.f i-1) q T)
    (m : q∈T.take (x.op.f i-1)++
      RawTransientClosure.copies (x.op.f i) (T.drop (x.op.f i-1)) n) :
    y.distance i<x.distance i

theorem MovingName.literal (e : MovingName i y x) (w : WideCaller i y q)
    (le : x.op.f i≤x.op.K.length) {T : Pat}
    (kt : x.op.K<+:T) (ty : T<+:y.op.K) (far : T.length<y.op.f i)
    (h : BoundedFrom x.op.K.length (x.op.f i-1) q T)
    (m : q∈T.take (x.op.f i-1)++
      RawTransientClosure.copies (x.op.f i) (T.drop (x.op.f i-1)) n) :
    y.distance i<x.distance i
```

### [MovingBirth](../../../lean/LogicUnity/Lanes/AstraA8/MovingBirth.lean)

```lean
variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

theorem late_third (u : RowAt n q) (sz : q.1.length=6)
    (dom : Dom q i) (lt : i<cutLo q) (jump : cutLo q<act q i) :
    act q i=fromEnd q.1 3

theorem WideCaller.third (w : WideCaller i y q) (li : i≤y.op.H.length)
    (high : y.op.H.length+1<y.op.f i) : y.op.f i=fromEnd q.1 3

theorem LongRow.pull {f : ℕ→ℕ} {S : ℕ→Prop} {d : ℕ} (l : LongRow p d q (mapRow f t))
    (g : Ren k n S f) (sup : ∀ a∈t.1, S a)
    (low : ∀ a, S a → f a<p → f a=a) (pos : 3≤p) (cut : p≤k+1)
    (big : k<fromEnd t.1 3) (u : RowAt j t) : LongRow p d q t

theorem no_long_repeat {T : Pat} {d : ℕ} (kt : K<+:T) (v : Valid T)
    (lo : 3≤p) (le : p≤K.length) (dist : d=K.length+1-p)
    (h : BoundedFrom K.length (p-1) q T)
    (m : r∈(T.take (p-1)++RawTransientClosure.copies p (T.drop (p-1)) n).drop T.length) :
    ¬LongRow p d q r
```

### [MovingCrossing](../../../lean/LogicUnity/Lanes/AstraA8/MovingCrossing.lean)

```lean
variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

variable {d : ℕ}

theorem ShortTail.pre (h : ShortTail n p d q P) (sub : Q<+:P) :
    ShortTail n p d q Q

theorem ShortTail.cross {f : ℕ→ℕ} {S : ℕ→Prop} {s : R}
    (v : Valid W) (h : ShortTail n p d q W) (pos : 3≤p)
    (high : n<src s) (le : p≤n) (m : t∈W.drop (src s-1))
    (g : Ren (src s-1) j S f) (sup : ∀ a∈t.1, S a)
    (low : ∀ a, S a → f a<p → f a=a)
    (l : LongRow p d q (mapRow f t)) (kind : f=act s ∨ ∃ b,f=sh (src s) b) :
    Crossing n p q s (mapRow f t) W

theorem ShortTail.expand {s : R} (h : ShortTail n p d q W) (v : Valid W)
    (pos : 3≤p) (le : p≤n) (size : n≤W.length)
    (lo : 3 ≤ i) (fit : i ≤ W.length) (se : src s=i) (gap : i<p ∨ n< i)
    (m : r∈(W.take (i-1)++RawTransientClosure.copies i (W.drop (i-1)) (k+1)).drop n)
    (l : LongRow p d q r) (u : RowAt (W.length+1) s) :
    Crossing n p q s r W

theorem ShortTail.copy {s : R} (h : ShortTail n p d q W) (v : Valid W)
    (pos : 3≤p) (le : p≤n) (size : n≤W.length)
    (u : RowAt (W.length+1) s) (hi : 3≤hd s) (fit : Fits s (spanRows W s))
    (gap : src s<p ∨ n<src s) (m : t∈spanRows W s)
    (l : LongRow p d q (mapRow (act s) t)) :
    Crossing n p q s (mapRow (act s) t) W
```

### [MovingLoss](../../../lean/LogicUnity/Lanes/AstraA8/MovingLoss.lean)

```lean
variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

variable {d : ℕ}

theorem ShortTail.step (h : ShortTail n p d q P) (s : Six P)
    (size : n<P.length) (pos : 3≤p) (le : p≤n) (bar : BoundedTail n ([p],0) P)
    (go : StepR rawStep Q P) (m : r∈Q.drop n) (l : LongRow p d q r) :
    ∃ W t, P=W++[t] ∧ Crossing n p q t r W

theorem ShortTail.survives (h : ShortTail n p d q P) (lost : ¬ShortTail n p d q Q)
    (sub : P<+:W) (next : Q<+:W) : P<+:Q ∧ P.length<Q.length

theorem ShortTail.loss (h : ShortTail K.length p d q P)
    (s : Six P) (pre : K<+:P) (a : A K) (pos : 3≤p) (le : p≤K.length)
    (bar : BoundedTail K.length ([p],0) P)
    (path : Below P Q) (bad : ¬A Q) (lost : ¬ShortTail K.length p d q Q) :
    NewLong K P Q p d q
```

### [MovingTest](../../../lean/LogicUnity/Lanes/AstraA8/MovingTest.lean)

```lean
variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

variable {T : Pat} {d : ℕ}

theorem NewLong.ranked (h : NewLong T P (K++[q]) p d q)
    (s : Six P) (f : Failure K q) :
    ∃ W t V r, T<+:W ∧ W<+:K ∧ Failure W t ∧
      Below P (W++[t]) ∧ StepR rawStep V (W++[t]) ∧ Below V (K++[q]) ∧
      LongRow p d q r ∧ Crossing T.length p q t r W

theorem MovingName.test (e : MovingName i y x) (bad : ¬A y.output)
    (grow : x.distance i≤y.distance i) : MovingTest i y x

theorem moving_growth (path : TransGen (MovingName i) y x) : Growth y x

theorem MovingName.chain (path : TransGen (MovingName i) y x) (bad : ¬A y.output) :
    MovingName i y x

theorem moving_region (D : Checked → Prop) (i : ℕ) :
    WellFounded (InRegion D (MovingName i)) ↔ WellFounded (InRegion D (MovingTest i))

theorem moving_iff (i : ℕ) : WellFounded (MovingName i) ↔ WellFounded (MovingTest i)

theorem ninth_iff : LateClosure Six ↔
    (∀ i, WellFounded (MovingTest i)) ∧ WellFounded Remote

theorem ninth_relative : LateClosure Six ↔
    ∀ X, Six X → Raw.case X=.M → Ranked X.dropLast →
      (∀ i, WellFounded (LocalCut X (MovingTest i))) ∧ WellFounded (LocalCut X Remote)
```

### [MovingSides](../../../lean/LogicUnity/Lanes/AstraA8/MovingSides.lean)

```lean
variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

theorem MovingTest.choose (e : MovingTest i y x) :
    MovingSide .early i y x ∨ MovingSide .split i y x

theorem two_sides {α : Type} {L R : α → α → Prop} (a : WellFounded L)
    (b : WellFounded R) (v : ℕ → α)
    (all : ∀ j k, j<k → L (v k) (v j) ∨ R (v k) (v j)) : False

theorem moving_sides (D : Checked → Prop) (i : ℕ) :
    WellFounded (InRegion D (MovingName i)) ↔
      WellFounded (InRegion D (MovingSide .early i)) ∧
      WellFounded (InRegion D (MovingSide .split i))

theorem split_moving (i : ℕ) : WellFounded (MovingName i) ↔
    WellFounded (MovingSide .early i) ∧ WellFounded (MovingSide .split i)

theorem split_ninth : LateClosure Six ↔
    (∀ i, WellFounded (MovingSide .early i) ∧ WellFounded (MovingSide .split i)) ∧
    WellFounded Remote

theorem split_relative : LateClosure Six ↔
    ∀ X, Six X → Raw.case X=.M → Ranked X.dropLast →
      (∀ i, WellFounded (LocalCut X (MovingSide .early i)) ∧
        WellFounded (LocalCut X (MovingSide .split i))) ∧ WellFounded (LocalCut X Remote)
```
