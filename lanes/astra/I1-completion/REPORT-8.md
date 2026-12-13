# I1-completion, eighth run

**The retained face now acts on the whole earlier interval, even
after arbitrarily many shifts. The two-pair rank and BO remain open.**
There is an exact reduction past all the run-7 returns to the read
at address 3. That read moves the 3 in the seven-entry cap. Its next
copy uses the whole earlier history starting at row 2. I have a
literal formula for that copy and no descent through it.

All results below are in
`LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform`.
I worked on `work/i1-recovery-20261212` and added only the report
and new Lean sources. There was no search, shared gate, commit or push.

## What can be assumed about the history

Adding `Ranked X.dropLast` just to the old `CofinalTest` has a
circularity. The prefix of **every** one of its actual terminals
contains `Floor.F`. All frame transitions keep that prefix. Thus
`prefix_bo` gives BO from the added hypothesis alone, by prefix
accessibility and `Floor.floor_bo`. In particular, if BO has no rank,
the weakened test holds vacuously.

```lean
theorem assumed_bo_iff (N) :
    (Assumed N → Ranked AstraA.Named.bo) ↔ Ranked AstraA.Named.bo
```

The relative frontier of A-R790 is still useful. It supplies ranked
history at **all** the transient cases below a selected child,
including the cases reached by prefix passages. The exact reduction
below uses it there. The second use of ranked histories is internal
to the face calculation. When a read saves several blocks, we can
rank each successive prefix and use that rank as an input to the next
one.

## Closure at the retained face

The entry points are [UniformArchive](../../../lean/LogicUnity/Lanes/AstraA7/UniformArchive.lean),
[UniformClosure](../../../lean/LogicUnity/Lanes/AstraA7/UniformClosure.lean)
and [UniformReplay](../../../lean/LogicUnity/Lanes/AstraA7/UniformReplay.lean).

Let the earlier interval D begin at b, end just before c and use
external name h, with 3 < h < b. Let X be the pattern consisting of
U, D, the face at c, any run-7 archive of segments, any run-7
history at c, then the bare child at c. The prefix before D is U.

* `terminal_stem` proves that the suffix beginning at the face
  acts on **every** mobile D. The same suffix shifted past previous
  segments acts on the enlarged D. `source_good` proves mobility
  of the entire interval from b through X for every literal
  `Source` and `Restored` pair, including every multiplicity in
  `CofinalTest`.
* `terminal_iff` assumes mobility and `Ranked (U++D)`. It reduces
  `Ranked X` exactly to `BaseRead X U h`. This asks only for the
  rank of Y extended by a single limit pointer to h, for ranked Y
  built by saving whole mobile blocks over U, when that extension
  is valid, stable and in `Under X`. In `source_iff` we may assume
  the whole strict prefix ranked and discard all such reads already
  in that prefix. Its only remaining test is `Exits X U h`.
* `accessible_interval` provides an alternative for arbitrary
  earlier intervals. Give the raw rank of U with D and a local
  simulation `Replay` on a class of residuals containing D. At a
  transported step the untransported residual need only be a
  prefix of a strict descendant. This is enough for accessibility
  induction by `complete_prefix_reached`. Replay has no rank
  hypothesis. I do not know how to get this simulation from raw
  rank alone. For the actual run-7 family mobility is already
  proved directly and replay is unnecessary.
* `history_iff` gives the exact version for the old test without
  assuming ranks at its terminals. It asks for the older U to be
  ranked and for the ranked-history reads in `BaseRead`.
* `terminal_ranked` gives raw rank outright if the block beginning
  at h and ending before b preserves rank under shifts over all
  ranked contexts (`Strong`). This yields a ranked class with
  arbitrary archives and histories. A plain root at h > 3 is
  strong, and any strong block absorbs arbitrary mobile children.
  The concrete `group_ranked` takes any number of translated
  pointers to the translated root above such a root. Validity
  and stability are hypotheses throughout these rank applications.

### How the induction handles an enlarged interval

`Live` is an intersection of predicates closed under two rules. A
single pointer to the external name is terminal. Otherwise a
literal strict branch in each valid stable context may yield any
positive number of copies of a smaller mobile block. The branch
includes the reverse rank implication. `Good` requires positive
length, safety and liveness under every map fixing 0 through 3,
moving the external name to an allowed address and translating
the internal addresses forward. This stronger induction hypothesis
is needed when the interval becomes someone else's child.

| Predicate | What its block can do |
| --- | --- |
| `Good h b D` | Absorb a mobile child pointing to b |
| `Uniform.Stem h b c S` | Extend every mobile D ending just before c |
| `Layer h b c i T` | Extend every such stem ending just before i |

The child rule is proved at all three levels by induction on
`Live`. At the terminal pointer a read repeats the parent. At the
stem level, iterate the action of the stem on D. At the layer
level, iterate the action of the layer on the stem. In each case
the next copy receives the whole result so far. An internal child
step can save many smaller children, handled by the same induction.

The face itself acts by copying D as its own child. A translated
root substitutes the current D with h moved to c. It is a layer
because any preceding stem can absorb this child. A translated
pointer to i uses the same argument one level higher. The raw
identities used here are `face_branch`, `root_copy` and
`point_copy`. The safety condition prevents insertions. To connect to
run 7, `shape_good` and `segment_layer` induct on `Acc Fall` and
interpret the old stopping cases by the new rules.

## Exact remaining test

[UniformReturn](../../../lean/LogicUnity/Lanes/AstraA7/UniformReturn.lean)
and [UniformTest](../../../lean/LogicUnity/Lanes/AstraA7/UniformTest.lean)
give the reduction. One N suffices, however large.

```lean
theorem two_frontier (N) : Ranked (Stages.startTape 2) ↔ FrontierTest N
theorem cofinal_frontier (k N) : CofinalTest k ↔ FrontierTest N
theorem frontier_bo (t : FrontierTest N) : Ranked AstraA.Named.bo
```

The first limit of the two-pair pattern is `Floor.limit2`.
Its m-th child consists of `head5` and a mobile block at 7
pointing to 5. The cell has a translated root and 2^(m+1)
pointers to that root. The low block at 5 starts with a pointer
to 3 and a cap. More generally a `Lower` block at i starts with

```text
(0,1,2,3,i,i+1)/3
(0,1,2,3,i,i+1,i+2)/3
```

and carries zero or more mobile children pointing to i.
`cap_branch` reduces the isolated cap to a pointer to i by two
M moves. `onLower` processes every mobile child, using the
accessibility induction above. On the first read at i it can
require at least N earlier copies by increasing the selected
limit index. The same is possible at the exposed cap. Selection
uses classical logic and `RawLimitCofinal.child_mono`. It gives
a path and a reverse rank implication for that path. No effective
choice of an unranked branch is claimed.

`stock_pick` supplies a literal endpoint for **each** first-limit
child and N. The exact family `Stock N V n` requires a path from
the two-pair pattern. Its layout is as follows.

1. Begin with `Stages.startTape 1`, the base, root at 3 and pair
   (2,3,4,5)/1.
2. Save at least N shifted copies of a single `Lower` block at 5,
   then a ledger of whole lower blocks. Call the result V.
3. Append 2^(n+1) pointers to 3, n ≥ N. This gives `lastRun V n`.
   Write U = `front V n` for its strict prefix.
4. Reading the last pointer gives `shifted V n m`, the base and
   2^(m+1) shifted copies of U without the base. It suffices to
   consider m ≥ N.

`RunTest` asks for the ranks at step 3 and `ShiftTest` at step 4.
`FrontierTest` asks, for each output of step 4, that every valid
stable transient X in its `Under` class be ranked when its strict
prefix is ranked. All three tests are equivalent. This is an
equivalence with the two-pair rank and a sufficient condition
for BO. I have no converse from BO to the two-pair rank.

## What changes at 3

For N positive, the first shifted copy after U begins at
a = U.length+1. The following literal prefix is proved by
[UniformShift](../../../lean/LogicUnity/Lanes/AstraA7/UniformShift.lean)
to occur under every such shifted child.

```text
U
(0,1,2,a,a+1)/2
(2,a,a+1,a+2)/1
(0,1,2,a,a+2,a+3)/3
(0,1,2,a,a+2,a+3,a+4)/3
```

The last row is the shifted cap. `restart_call` proves it is a
transient and computes the exact M child. It replaces that row by
the image of U starting at row 2, with 0 sent to a, 1 to a+2
and x ≥ 2 to a+3+(x−2). For a moved eight-entry face
(0,1,2,a,h,b,c,c+1)/4 the same interval [2,a) is used, with
0 sent to h, 1 to b and x ≥ 2 to c+(x−2). `big_copy` proves
both formulas. No suitable row can have its upper gap endpoint
below 2, so no completion is performed by these copies.

This is a failure of the fixed-3 simulation. It does **not**
show a failure of rank closure for either row. I found no literal
counterexample and no infinite path. In particular the displayed
prefix already contains `Floor.F`. A rank assumption on its strict
prefix already gives BO, just as at the old terminal. The full
relative frontier also includes prefixes and their descendants
that have lost this initial segment.

**Most promising next step.** Prove the analogue of `Layer.child`
for the two moved base names in `big_copy`. The interval beginning
at 2 must act with both 0 and 1 supplied by the receiving context.
A cap returns it with names a,a+2, while a face can return it with
names h,b inside a later block. A comparison on this action would
have to handle the image of the old row 2, the leading pair
(h,b,c,c+1)/1. The copiable interval is now explicit and the
completion check for this substitution is settled. I conjecture
that simultaneous substitution is the next needed closure rule.

## Verification

I compiled all 13 new modules in dependency order using the existing
Lean build. The final run had no warnings or errors. All 128 named
theorems have explicit `#print axioms` commands. I compared each
file's theorem names with the corresponding output and checked
each list against `propext`, `Classical.choice`, `Quot.sound`.
There are no proof placeholders or uses of `native_decide`.

To repeat these local checks from `lean/`, use

```sh
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
d=LogicUnity/Lanes/AstraA7
for n in UniformBlock UniformStem UniformLayer UniformPoint \
    UniformFloor UniformReturn UniformTest UniformRank UniformArchive \
    UniformClosure UniformShift UniformHistory UniformReplay
do
  lean -j3 -o ".lake/build/lib/lean/$d/$n.olean" "$d/$n.lean" || exit 1
done
```

## Exact checked statements

These are the theorem headers in source order, omitting proof
terms. Implicit variables and open namespaces are as in the
linked files.

### [UniformBlock.lean](../../../lean/LogicUnity/Lanes/AstraA7/UniformBlock.lean)

```lean
@[simp] theorem tr_id (D : Pat) : tr id D=D

@[simp] theorem tr_len (f D) : (tr f D).length=D.length

@[simp] theorem tr_add (f D E) : tr f (D++E)=tr f D++tr f E

theorem tr_comp (f g D) : tr g (tr f D)=tr (g ∘ f) D

theorem Move.after (a : Move b f) (le : b≤c) : Move c f

theorem Move.add (a : Move b f) (k) : f (b+k)=f b+k

theorem Move.comp (a : Move b f) (r : Move (f b) g) : Move b (g ∘ f)

theorem Move.shift (hb : 3<b) (d) : Move b (sh b d)

theorem At.shift (hh : 3<h) (hb : h<b) (d) : At h b (sh b d)

theorem At.refl (hh : 3<h) (hb : h<b) : At h b id

theorem At.comp (a : At h b f) (r : At (f h) (f b) g) : At h b (g ∘ f)

theorem At.inner (a : At h b f) (z : b<c) : At b c f

theorem Next.mono (x : Next R h b D) (f : ∀ h b D,R h b D → A h b D) : Next A h b D

theorem Live.step (x : Next Live h b D) : Live h b D

theorem Live.done (h b) : Live h b [pt h b]

theorem Live.ind (x : Live h b D) (R : Test) (done : ∀ h b,R h b [pt h b])
    (step : ∀ h b D, Next (fun a c E=>Live a c E ∧ R a c E) h b D → R h b D) :
    R h b D

theorem Mobile.map (x : Mobile R h b D) (a : At h b f) : Mobile R (f h) (f b) (tr f D)

theorem Mobile.get (x : Mobile R h b D) (hh : 3<h) (hb : h<b) : Safe h b D ∧ R h b D

theorem Mobile.weak (x : Mobile (fun a c E=>Live a c E ∧ R a c E) h b D) : Good h b D

theorem pointer (h b) : Good h b [pt h b]

theorem combine (x : Safe h b D) (y : Safe c i E) (bc : b≤c) (bi : b≤ i) :
    Safe h b (D++E)

theorem read (hb : 3<b) (ad : U.length+1=b) (v : Valid (U++(D++[pt b i]))) :
    Branch (U++(D++[pt b i])) (fun m=>U++copies b D (2^(m+1)))

theorem slide (x : Mobile R h b D) (hh : 3<h) (hb : h<b) (d) :
    Mobile R h (b+d) (tr (sh b d) D)

theorem live_one (q : ℕ → Pat) (a : Branch (U++D) q)
    (y : ∀ m,∃ E, q m=U++E ∧ Good h b E) :
    ∃ q, Branch (U++D) q ∧ ∀ m,∃ E n, q m=U++copies b E (n+1) ∧ Good h b E

theorem extend (x : Good h b D) (y : Mobile Parent b i E) (ad : b+D.length=i) :
    Good h b (D++E)

theorem extendMany (x : Good h b D) (y : Mobile Parent b i E) (ad : b+D.length=i)
    (hb : 3<b) (n) : Good h b (D++copies i E n)

theorem parent (x : Live b i E) : Parent b i E

theorem child (x : Good h b D) (y : Good b i E) (ad : b+D.length=i) :
    Good h b (D++E)
```

### [UniformStem.lean](../../../lean/LogicUnity/Lanes/AstraA7/UniformStem.lean)

```lean
theorem Over.refl (hh : 3<h) (hb : h<b) (bc : b<c) : Over h b c id

theorem Over.shift (hh : 3<h) (hb : h<b) (bc : b<c) (d) : Over h b c (sh c d)

theorem Over.comp (a : Over h b c f) (r : Over (f h) (f b) (f c) g) : Over h b c (g ∘ f)

theorem Over.inner (a : Over h b c f) (z : c< i) : At c i f

theorem At.over (a : At h b f) (z : b<c) : Over h b c f

theorem Stem.map (x : Stem h b c S) (a : Over h b c f) : Stem (f h) (f b) (f c) (tr f S)

theorem Stem.slide (x : Stem h b c S) (hh : 3<h) (hb : h<b) (bc : b<c) (d) :
    Stem h b (c+d) (tr (sh c d) S)

theorem Stem.get (x : Stem h b c S) (z : Good h b D) (ad : b+D.length=c) :
    Good h b (D++S)

theorem Stem.iterate (x : Stem h b c S) (z : Good h b D) (ad : b+D.length=c)
    (hh : 3<h) (hb : h<b) (n) : Good h b (D++copies c S n)

theorem Stem.extend (x : Stem h b c S) (y : Mobile OnStem c i E) (ad : c+S.length=i) :
    Stem h b c (S++E)

theorem Stem.many (x : Stem h b c S) (y : Mobile OnStem c i E) (ad : c+S.length=i)
    (hc : 3<c) (n) : Stem h b c (S++copies i E n)

theorem onStem (x : Live c i E) : OnStem c i E

theorem Stem.child (x : Stem h b c S) (y : Good c i E) (ad : c+S.length=i) :
    Stem h b c (S++E)

theorem key (h b c) : Stem h b c [face h b c]
```

### [UniformLayer.lean](../../../lean/LogicUnity/Lanes/AstraA7/UniformLayer.lean)

```lean
theorem Above.comp (a : Above h b c i f) (r : Above (f h) (f b) (f c) (f i) g) :
    Above h b c i (g ∘ f)

theorem Above.inner (a : Above h b c i f) (z : i<j) : At i j f

theorem Over.above (a : Over h b c f) (z : c< i) : Above h b c i f

theorem Layer.map (x : Layer h b c i T) (a : Above h b c i f) :
    Layer (f h) (f b) (f c) (f i) (tr f T)

theorem Layer.slide (x : Layer h b c i T) (hh : 3<h) (hb : h<b) (bc : b<c) (ci : c< i) (d) :
    Layer h b c (i+d) (tr (sh i d) T)

theorem Layer.get (x : Layer h b c i T) (t : Stem h b c S) (ad : c+S.length=i) :
    Stem h b c (S++T)

theorem Layer.iterate (x : Layer h b c i T) (t : Stem h b c S) (ad : c+S.length=i)
    (hh : 3<h) (hb : h<b) (bc : b<c) (n) : Stem h b c (S++copies i T n)

theorem Layer.extend (x : Layer h b c i T) (y : Mobile OnLayer i j E) (ad : i+T.length=j) :
    Layer h b c i (T++E)

theorem Layer.many (x : Layer h b c i T) (y : Mobile OnLayer i j E) (ad : i+T.length=j)
    (hi : 3< i) (n) : Layer h b c i (T++copies j E n)

theorem onLayer (x : Live i j E) : OnLayer i j E

theorem Layer.child (x : Layer h b c i T) (y : Good i j E) (ad : i+T.length=j) :
    Layer h b c i (T++E)

theorem acted (x : Good h b D) (hh : 3<h) (hb : h<b) (bp : b≤p) (pj : p<j) :
    Good p j (tr (action h b j p) D)

theorem root (h b c i) : Layer h b c i [translated h b c i]
```

### [UniformPoint.lean](../../../lean/LogicUnity/Lanes/AstraA7/UniformPoint.lean)

```lean
theorem point_copy {j : ℕ} {Z : Pat} (a : Safe h b D) (hh : 3<h) (hb : h<b)
    (ad : U.length+1=b) (cut : b+D.length=c) (pre : U++D <+: Z)
    (v : Valid (Z++[pointRow h b c i j])) (s : Stable (Z++[pointRow h b c i j])) :
    Branch (Z++[pointRow h b c i j]) (fun _=>Z++D.map (mapRow (action h b j i)))

theorem Layer.point (x : Layer h b c i T) (ad : i+T.length=j) :
    Layer h b c i (T++[pointRow h b c i j])

theorem group_layer (h b c k) : Layer h b c (c+1) (groupRows h b c k)

theorem group_stem (h b c k) : Stem h b c (cell h b c (groupWord k))

theorem initial_good (h b k) : Good h b (initialRows h b k)

theorem first_turn (m) : turn [.root,.ptr 3] 4 m=groupWord (2^(m+1))

theorem start_branch : Branch Floor.limit2 first

theorem first_path (m) : Valid (first m) ∧ Stable (first m) ∧ Calls (first m) (Stages.startTape 2)
```

### [UniformFloor.lean](../../../lean/LogicUnity/Lanes/AstraA7/UniformFloor.lean)

```lean
theorem cap_branch (hi : 3< i) (ad : U.length+1=i)
    (v : Valid (U++pair i)) (s : Stable (U++pair i)) :
    Branch (U++pair i) (fun _=>U++([pt 3 i]++[pt i (i+1)]))

theorem Lower.pos (x : Lower i D) : 0<D.length

theorem Lower.shift (x : Lower i D) (hi : 3< i) (d) : Lower (i+d) (tr (sh i d) D)

theorem Ledger.trans (x : Ledger U V) (y : Ledger V W) : Ledger U W

theorem Ledger.copies (ad : U.length+1=i) (hi : 3< i) (x : Lower i D) (n) :
    Ledger U (U++RawTransientClosure.copies i D n)
```

### [UniformReturn.lean](../../../lean/LogicUnity/Lanes/AstraA7/UniformReturn.lean)

```lean
theorem End.pre (x : End N V Q) (l : Ledger U V) (e : Pick P Q) : End N U P

theorem long_read (hi : 3< i) (ad : U.length+1=i)
    (v : Valid (U++(D++[pt i j]))) (s : Stable (U++(D++[pt i j]))) (N : ℕ) :
    ∃ n,N≤n ∧ N≤count n ∧ Pick (U++(D++[pt i j])) (U++copies i D (2^(n+1))) ∧
      Valid (U++copies i D (2^(n+1))) ∧ Stable (U++copies i D (2^(n+1)))

theorem bottom (N) (hi : 3< i) : Returns N i (pair i)

theorem FirstRead.endAt (x : FirstRead N U i P) (hi : 3< i) (ad : U.length+1=i) : End N U P

theorem FirstRead.pre (x : FirstRead N U i Q) (e : Pick P Q) : FirstRead N U i P

theorem Returns.child (x : Returns N i D)
    (y : Mobile (fun a b F=>Live a b F ∧ OnLower N a b F) i j E)
    (hi : 3< i) (ad : i+D.length=j) : Returns N i (D++E)

theorem Returns.many (x : Returns N i D)
    (y : Mobile (fun a b F=>Live a b F ∧ OnLower N a b F) i j E)
    (hi : 3< i) (ad : i+D.length=j) (n) : Returns N i (D++copies j E n)

theorem onLower (x : Live i j E) (N) : OnLower N i j E

theorem firstRead (N m) : FirstRead N (Stages.startTape 1) 5 (first m)
```

### [UniformTest.lean](../../../lean/LogicUnity/Lanes/AstraA7/UniformTest.lean)

```lean
theorem stock_pick (N m) :
    ∃ V n,Stock N V n ∧ Pick (first m) (lastRun V n)

theorem run_iff (N) : Ranked (Stages.startTape 2) ↔ RunTest N

theorem stock_path (x : Stock N V n) : Valid (lastRun V n) ∧ Stable (lastRun V n)

theorem ledger_pre (l : Ledger U V) : U <+: V

theorem stock_eq (x : Stock N V n) :
    lastRun V n=front V n++[pt 3 ((front V n).length+1)]

theorem shift_step (x : Stock N V n) (m) : rawStep (lastRun V n) m=some (shifted V n m)

theorem shift_iff (N) : RunTest N ↔ ShiftTest N

theorem under_rank {P Q : Pat} (v : Valid P) (s : Stable P) (r : Ranked P)
    (a : Under P Q) : Valid Q ∧ Stable Q ∧ Ranked Q

theorem frontier_iff (N) : ShiftTest N ↔ FrontierTest N

theorem two_frontier (N) : Ranked (Stages.startTape 2) ↔ FrontierTest N

theorem cofinal_frontier (k N) : CofinalTest k ↔ FrontierTest N

theorem frontier_bo (t : FrontierTest N) : Ranked AstraA.Named.bo
```

### [UniformRank.lean](../../../lean/LogicUnity/Lanes/AstraA7/UniformRank.lean)

```lean
theorem Strong.apply (x : Strong i D) (ad : U.length+1=i)
    (v : Valid (U++D)) (s : Stable (U++D)) (r : Ranked U) : Ranked (U++D)

theorem Strong.shift (x : Strong i D) (d) : Strong (i+d) (tr (sh i d) D)

theorem Strong.repeat (x : Strong i D) (ad : U.length+1=i) (hi : 3< i) (n)
    (v : Valid (U++copies i D n)) (s : Stable (U++copies i D n)) (r : Ranked U) :
    Ranked (U++copies i D n)

theorem Strong.extend (x : Strong i D) (y : Mobile Acts i j E)
    (hi : 3< i) (ad : i+D.length=j) : Strong i (D++E)

theorem Strong.many (x : Strong i D) (y : Mobile Acts i j E)
    (hi : 3< i) (ad : i+D.length=j) (n) : Strong i (D++copies j E n)

theorem acts (x : Live i j E) : Acts i j E

theorem Strong.child (x : Strong i D) (y : Good i j E) (hi : 3< i) (ad : i+D.length=j) :
    Strong i (D++E)

theorem strong_root (hi : 3< i) : Strong i [rt i]

theorem group_ranked (k : ℕ) (hi : 3< i) (ad : U.length+1=i)
    (r : Ranked U) (v : Valid (U++[rt i]++initialRows i (i+1) k))
    (s : Stable (U++[rt i]++initialRows i (i+1) k)) :
    Ranked (U++[rt i]++initialRows i (i+1) k)
```

### [UniformArchive.lean](../../../lean/LogicUnity/Lanes/AstraA7/UniformArchive.lean)

```lean
theorem shape_good (x : Shape t h b b D) : Good h b D

theorem segment_map (x : Segment h b c t i T) (hi : 8≤ i) (a : Above h b c i f) :
    Segment (f h) (f b) (f c) t (f i) (tr f T)

theorem segment_safe (x : Segment h b c t i T) (bc : b<c) (ci : c< i) (hi : 8≤ i) :
    Safe h b T

theorem segment_layer (x : Segment h b c t i T) (hi : 8≤ i) : Layer h b c i T

theorem archive_stem (ad : U.length+1=c) (hc : 7≤c)
    (x : Archive h b c (U++[face h b c]) V) : ∃ S,Stem h b c S ∧ V=U++S

theorem history_stem (ad : U.length+1=c) (z : Stem h b c S) (x : History c (U++S) V) :
    ∃ E,Stem h b c E ∧ V=U++E

theorem terminal_stem (ad : U.length+1=c) (hc : 7≤c)
    (x : Archive h b c (U++[face h b c]) V) (r : History c V W) :
    ∃ S,Stem h b c S ∧ showAt W c (W.length+1) []=U++S

theorem terminal_good (ad : U.length+1=b) (hc : 7≤c) (cut : b+D.length=c)
    (z : Good h b D) (x : Archive h b c (U++D++[face h b c]) V) (r : History c V W) :
    ∃ E,Good h b E ∧ showAt W c (W.length+1) []=U++E

theorem source_good (x : Source U h b V) (r : Restored V (b+4) (recallOutput V b m) W) :
    ∃ E,Good h b E ∧ showAt W (b+4) (W.length+1) []=U++E
```

### [UniformClosure.lean](../../../lean/LogicUnity/Lanes/AstraA7/UniformClosure.lean)

```lean
theorem SavedAt.pre (x : SavedAt h U V) : U <+: V

theorem pass (P U : Pat) (x : Live h b D) : Pass P U h b D

theorem exits_iff (x : Good h b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++D)) (s : Stable (U++D)) (r : Ranked U) :
    Ranked (U++D) ↔ BaseRead (U++D) U h

theorem fresh_iff (x : Good h b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (eq : P=U++D) (v : Valid P) (s : Stable P) (r : Ranked P.dropLast) :
    Ranked P ↔ Exits P U h

theorem terminal_iff (ad : U.length+1=b) (hh : 3<h) (hb : h<b) (hc : 7≤c)
    (cut : b+D.length=c) (z : Good h b D)
    (x : Archive h b c (U++D++[face h b c]) V) (a : History c V W)
    (v : Valid (showAt W c (W.length+1) [])) (s : Stable (showAt W c (W.length+1) []))
    (r : Ranked (U++D)) :
    Ranked (showAt W c (W.length+1) []) ↔ BaseRead (showAt W c (W.length+1) []) U h

theorem source_iff (x : Source U h b V) (a : Restored V (b+4) (recallOutput V b m) W)
    (r : Ranked (showAt W (b+4) (W.length+1) []).dropLast) :
    Ranked (showAt W (b+4) (W.length+1) []) ↔ Exits (showAt W (b+4) (W.length+1) []) U h
```

### [UniformShift.lean](../../../lean/LogicUnity/Lanes/AstraA7/UniformShift.lean)

```lean
theorem gap_two {r : R} (u : RowAt i r) (s : suitable r.1=true) : 2≤gapHi r

theorem big_copy {t : R} (ad : U.length+1=a) (pre : U <+: V) (sz : V.length+1=c)
    (v : Valid (V++[t])) (s : Stable (V++[t]))
    (shape : (t=largeCap h b ∧ a=h ∧ c=b+1) ∨ t=largeFace a h b c) :
    Raw.case (V++[t])=.M ∧
    M (V++[t])=some (V++tr (rename h b c) (U.drop 1))

theorem lower_pair (x : Lower i D) : pair i <+: D

theorem head_pre (x : Stock (N+1) V n) : head5 <+: front V n

theorem stock_rank_bo (x : Stock (N+1) V n) (r : Ranked (front V n)) :
    Ranked AstraA.Named.bo

theorem restart_pre (x : Stock (N+1) V n) (m) :
    front V n++restart ((front V n).length+1) <+: shifted V n m

theorem restart_call (x : Stock (N+1) V n) (m) :
    let U := front V n
    let a := U.length+1
    let P := U++restart a
    Under (shifted V n m) P ∧ Valid P ∧ Stable P ∧ Raw.case P=.M ∧
      M P=some (P.dropLast++tr (rename a (a+2) (a+3)) (U.drop 1))
```

### [UniformHistory.lean](../../../lean/LogicUnity/Lanes/AstraA7/UniformHistory.lean)

```lean
theorem seen_floor {X : Frames.State} (x : Seen X) : Floor.F <+: X.U

theorem source_floor (x : Source U h b V) (a : Restored V (b+4) (recallOutput V b m) W) :
    Floor.F <+: (showAt W (b+4) (W.length+1) []).dropLast

theorem prefix_bo (x : Source U h b V) (a : Restored V (b+4) (recallOutput V b m) W)
    (r : Ranked (showAt W (b+4) (W.length+1) []).dropLast) : Ranked AstraA.Named.bo

theorem assumed_bo_iff (N) :
    (Assumed N → Ranked AstraA.Named.bo) ↔ Ranked AstraA.Named.bo

theorem history_iff (N) : CofinalTest N ↔ HistoryTest N

theorem terminal_ranked (hh : 3<h) (ad : U.length+1=h) (len : h+P.length=b)
    (hc : 7≤c) (cut : b+D.length=c) (parent : Strong h P)
    (z : Good h b D) (x : Archive h b c (U++P++D++[face h b c]) V) (a : History c V W)
    (v : Valid (showAt W c (W.length+1) [])) (s : Stable (showAt W c (W.length+1) []))
    (r : Ranked U) : Ranked (showAt W c (W.length+1) [])
```

### [UniformReplay.lean](../../../lean/LogicUnity/Lanes/AstraA7/UniformReplay.lean)

```lean
theorem replay_good (z : Replay U h b K) (d : K D) (baseU : base <+: U)
    (v : Valid (U++D)) (s : Stable (U++D)) (r : Ranked (U++D)) : Good h b D

theorem accessible_interval (ad : U.length+1=b) (hh : 3<h) (hb : h<b) (hc : 7≤c)
    (cut : b+D.length=c) (z : Replay U h b K) (d : K D)
    (x : Archive h b c (U++D++[face h b c]) V) (a : History c V W)
    (v : Valid (showAt W c (W.length+1) [])) (s : Stable (showAt W c (W.length+1) []))
    (r : Ranked (U++D)) :
    Ranked (showAt W c (W.length+1) []) ↔ BaseRead (showAt W c (W.length+1) []) U h
```
