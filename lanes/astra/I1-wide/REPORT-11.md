# I1-wide, run 11

**Proved `Ranked AstraA.Named.bo`**, jointly with A7 run 11. The proof
in `LogicUnity.Lanes.AstraA8.OverFrame` uses A7's `ParamPairs` for
`Param.bare_acts`. It does not import A7's final BO proof. All names
below are in `LogicUnity.Lanes.AstraA8.Transform`.

```lean
theorem bo_ranked : Ranked AstraA.Named.bo :=
  bo_frame_tests.mpr ⟨long_frame,over_frame⟩
```

This establishes literal rank existence and ranks every history under
BO by `under_bo_ranked`. The exact ordinal and general I-1 remain open
in this work. The separate unrestricted Six result is an equivalence.

## LongFrame

`RootLayer` and `LongFrame` use the run 10 tools. In
`PairStage.read_rank`, the current `Carries` at j gives `Local` for the
earlier translated body S. Keep V, h and b fixed. Let c be the start
of S after the receiver D, and i the start of the last W5 after S.
`RootLayer` allows both c and i to vary, subject to the length
equalities. The proof of `root_layer` applies `root_copy` and
`local_action` at every allowed placement of that W5.

`RootLayer.repeat` retains S in front of all copies starting at i.
`RootLayer.extend` and `RootLayer.many` also admit the intervening
blocks produced by the induction on D. In `RootLayer.action_rank` the
external name h moves to i and the receiver starts its image at j,
the end of the layer. This proves the whole W6 output ranked for any
receiver length. `PairStage.frame_rank` recovers the preceding frame.
`bo_over_frame` leaves only OverFrame.

## Exact comparison with A7 run 10

`Need.inner` supplies descent on the old history for each plain
repetition. Its conclusion gives no arbitrary intervening G. Here
`PairStage` and the carried history suffice with the local action
argument above. The proof of `long_frame` does not invoke the general
interior Local property or assume any insertion theorem.

* `FrameInsertions` takes U = bare (j+1) followed by its next root,
  with p = 5+2j. For j<n the bare (j+2) call supplies the old pointer.
  `PairStage.ready` obtains A7's `ReadyAt` via `carries_roots`. The
  split has H = pairHead at j and B = [W5] at i.
  `PairStage.insertion_iff` uses `mixed_action` and the plain
  repetitions to give equivalence with `Mixed`. Once readFrame ranks,
  `PairStage.insertions` gives every such append under that output,
  even without a `Sequence` premise.
* `LiveInsertion` keeps A7's final exclusions in `AtRoot`.
  `oldRoot_output` computes both translated addresses, the history
  and the W6. `PairStage.atRoot_iff` discharges the split case via
  `mixed_of_split` and the pointer descendants via `ReadyAt.pointer`.
  Hence `long_frame_iff_atRoot` identifies LongFrame exactly with
  the restriction of Insertions to these histories and receivers.
  `long_frame_of_insertions` is direct specialization.
* For all histories, `over_frame_insertions` identifies the full
  quantified A7 test with OverFrame by combining `floor_insertions`
  and `bo_over_frame`. The completed BO proof yields
  `all_floor_insertions`.

## OverFrame

The first attempt to treat the transferred W6 as a fresh ordinary
enclosed receiver fails. At the new level, the initial row would have
to be pt i (i+1), with lower entries 0,1,2. The actual row is w6 h b c i
(i+1). Its lower names also violate the usual Safe restriction at i.

`UniversalCall` interprets A7's `Param.Block` over a fixed prefix P.
The world `archive P` fixes every name through max 3 |P| and admits
histories extending P. `Relative P i T` tests every forward shift after
every ranked extension W of P of the right size, subject to the output
occurring under F. `relative_rules` handles the pointer by repeating T
and handles branches to smaller blocks by `Relative.many`.

`UniversalPair` sends ordinary Good to Block in any world. Use
`Param.bare_acts k` in the archive world, `Param.root` for the final W5,
and `Param.bare_acts n` over the W6 supplied by `Param.node` in the
pushed world. `Layer.child` and `Layer.get` put the bodies together.
`twin_rank` allows independent pair counts k and n. In `OverFrame` take
k=n=j+1. The first receiver is Good by `enclosed_good`. The actual
output comes from `PairStage.lift`. This proves `PairStage.over` without
using the frame rank as a premise.

## Unrestricted Six

Import `LogicUnity.Lanes.AstraA8.TwoDonors` independently of BO.

```lean
theorem eleventh_iff : LateClosure Six ↔ Squares ∧ TwoDonors
theorem remote_iff_donors (cross : AllCrossings) :
    WellFounded RemoteCopy ↔ TwoDonors
```

`squares_iff` replaces AllCrossings with one full shifted duplicate
of any suffix after a prefix of length at least two. For a partial
repeat, write K as H followed by V and a remainder. The partial copy
is a prefix of the square of this larger suffix.

Under AllCrossings, `Failure.moving` eliminates low and affine
failures. Minimize the pair (head, source) lexicographically.
By `Failure.donor` the first caller must be [a,b,c,d,n,n+1] step 2
with a donor t in [c,d) of head a and source b. The linked failure
has head c and source d. Both t and its linked row have length 4
step 1 or length 6 step 3, since no intervening name can fit
strictly between a and b.

The next link must lower the head. Its donor y has head in [a,c),
so cannot come from the appended copy by `Link.old_head`. It must
occur in Z from d onward. If its source is below c, minimality forces
its head strictly above a. Otherwise its source is c and t has length
6, since a length 4 row would tie at d, forbidden by `Failure.untied`.
Thus `TwoDonors` tests only original rows over a ranked prefix. Both
unrestricted tests remain unproved.

## Conjecture and next step

I conjecture the suffix duplication statement `Squares`. The evidence
is structural. `base_concat` already gives it over the base, and
`closed_attach` handles tails whose external sources stay in the base.
The partial-repeat reduction shows that a failure must involve a
non-affine crossing. No bounded search was used here.

The most promising next step is to take a failed square with shortest
prefix H and apply `Replica.active`. Its smaller or equal cut p must
equal |H|+1, since a smaller partial repeat would already be a prefix
of a square over a shorter prefix. Analyze the resulting crossing at
that fixed cut, where the original and shifted donor rows are directly
comparable.

## Verification

Branch `work/i1-recovery-20261212`. Ten new Lean modules, 58 theorem
names checked against their `#print axioms` output in order. All passed
without warnings, sorry or native_decide. Every axiom set is contained
in `propext`, `Classical.choice`, `Quot.sound`. In particular bo_ranked
uses exactly those three. Only archive_per and Link.slot use fewer.
The three entry modules also imported together successfully. No
commit or push. The integrating collaborator should include A7's
ParamPairs and its dependencies.

Reproduce from the checkout with the imported lane modules built.

```bash
cd lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
d=LogicUnity/Lanes/AstraA8
for mod in RootLayer LongFrame FrameInsertions LiveInsertion UniversalCall UniversalPair OverFrame Squares DoubleCaller TwoDonors; do
  lean -o ".lake/build/lib/lean/$d/$mod.olean" "$d/$mod.lean" || exit 1
done
lean --stdin <<'EOF'
import LogicUnity.Lanes.AstraA8.OverFrame
import LogicUnity.Lanes.AstraA8.LiveInsertion
import LogicUnity.Lanes.AstraA8.TwoDonors
open LogicUnity.Lanes.AstraA8.Transform
#print axioms bo_ranked
#print axioms long_frame_iff_atRoot
#print axioms eleventh_iff
EOF
```

## Declaration appendix

The statements below use the variables and open namespaces of each source file. Proof terms are omitted.

### RootLayer.lean

```lean
def RootLayer (V : Pat) (h b c i : ℕ) (T : Pat) :=
  0<T.length ∧ ∀ f, Above h b c i f → f h=h → f b=b →
    (∀ r∈tr f T, Inside h b r) ∧
    ∀ D S : Pat, b+D.length=f c → f c+S.length=f i →
      Enclosed h b D → Ranked (V++D) → Local V h b (f c) S →
      Under Floor.F (V++D++S++tr f T) → Ranked (V++D++S++tr f T)

theorem RootLayer.map (a : RootLayer V h b c i T) (u : Above h b c i f)
    (l : f h=h) (r : f b=b) : RootLayer V h b (f c) (f i) (tr f T)

theorem RootLayer.get (a : RootLayer V h b c i T) (hh : 3<h) (hb : h<b) (bc : b<c)
    (s : Local V h b c S) (eq : c+S.length=i) : Local V h b c (S++T)

theorem RootLayer.repeat (a : RootLayer V h b c i T) (hh : 3<h) (hb : h<b) (bc : b<c)
    (s : Local V h b c S) (eq : c+S.length=i) (n) :
    Local V h b c (S++copies i T n)

def AfterRoot (i j : ℕ) (E : Pat) :=
  ∀ (V D S T : Pat) h b c, 3<h → h<b → V.length+1=b → b+D.length=c →
    c+S.length=i → i+T.length=j → Enclosed h b D → Ranked (V++D) →
    Local V h b c S → RootLayer V h b c i T →
    Under Floor.F (V++D++S++T++E) → Ranked (V++D++S++T++E)

theorem RootLayer.extend (a : RootLayer V h b c i T) (ad : V.length+1=b)
    (eq : i+T.length=j) (y : Mobile (Bound AfterRoot) i j E) :
    RootLayer V h b c i (T++E)

theorem RootLayer.many (a : RootLayer V h b c i T) (ad : V.length+1=b)
    (hi : 3< i) (eq : i+T.length=j) (y : Mobile (Bound AfterRoot) i j E) (n) :
    RootLayer V h b c i (T++copies j E n)

theorem after_done (i j) : AfterRoot i j [pt i j]

theorem after_step (i j E) (e : Next (Bound AfterRoot) i j E) : AfterRoot i j E
```

### LongFrame.lean

```lean
theorem root_layer (ad : V.length+1=b) (c i) : RootLayer V h b c i [w5 h b c i]

theorem RootLayer.action_rank (a : RootLayer V h b c i T)
    (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (sz : b+D.length=c) (z : Enclosed h b D) (rd : Ranked (V++D))
    (s : Local V h b c S) (eq : c+S.length=i) (len : i+T.length=j)
    (u : Under Floor.F (V++D++S++T++tr (action h b j i) D)) :
    Ranked (V++D++S++T++tr (action h b j i) D)

theorem PairStage.read_under (s : PairStage P h j D c) :
    Under Floor.F (readFrame P h D c j)

theorem PairStage.read_rank (s : PairStage P h j D c) :
    Ranked (readFrame P h D c j)

theorem PairStage.frame_rank (s : PairStage P h j D c) :
    Ranked (newFrame P h D c j)

theorem long_frame : LongFrame

theorem bo_over_frame : Ranked Named.bo ↔ OverFrame
```

### FrameInsertions.lean

```lean
def oldRoot (j : ℕ) := Floor.bare (j+1)++[rt (5+2*j)]

theorem old_pointer (lt : j<n) :
    Under (Floor.bare (n+1)) (oldRoot j++[pt (5+2*j) ((oldRoot j).length+1)])

theorem PairStage.ready (s : PairStage (Floor.bare (n+1)) (5+2*n) j D c) (lt : j<n) :
    ReadyAt (Floor.bare (n+1)) (5+2*n) (oldRoot j) (5+2*j)

theorem PairStage.insertion_iff (s : PairStage P h j D c) :
    let i := c+(3+2*j)
    let Z := pairHead P h D c j++[w5 h (h+1) c i]
    Ranked (readFrame P h D c j) ↔ Mixed (readFrame P h D c j) Z i

theorem PairStage.insertions (s : PairStage P h j D c) :
    let i := c+(3+2*j)
    let H := pairHead P h D c j
    let B := [w5 h (h+1) c i]
    ∀ G : Pat, Under (readFrame P h D c j) (H++G++tr (sh i G.length) B) →
      Ranked (H++G++tr (sh i G.length) B)

theorem over_frame_insertions : OverFrame ↔
    ∀ n,Ranked (Floor.bare (n+1)) → Insertions (Floor.bare (n+1)) (5+2*n)
```

### LiveInsertion.lean

```lean
def AtRoot (P : Pat) (h j : ℕ) (D : Pat) (c : ℕ) :=
  let S := body h (h+1) c (oldRoot j)
  let i := c+S.length
  let k := c+(5+2*j-2)
  let Z := host P h++D++S
  let X := Z++tr (action h (h+1) i k) D
  let H := Z.take (k-1)
  let B := Z.drop (k-1)
  Ranked Z → Under Floor.F (Z++[pointRow h (h+1) c k i]) →
  ¬ Split h c k S → AstraA9.Live Z (.aim k) → Under X (ask Z k) → Ranked (ask Z k) →
  ∀ G : Pat,Sequence k B G → (∀ n,G≠copies k B n) → Ranked (H++G) →
    let Y := H++G++tr (sh k G.length) B
    Under X Y → ¬ Under (ask Z k) Y → Ranked Y

theorem oldRoot_output (P : Pat) (h j : ℕ) (D : Pat) (c : ℕ) :
    let S := body h (h+1) c (oldRoot j)
    let i := c+(3+2*j)
    let Z := host P h++D++S
    c+S.length=i+1 ∧ c+(5+2*j-2)=i ∧
    Z=pairHead P h D c j++[w5 h (h+1) c i] ∧
    Z++[pointRow h (h+1) c i (i+1)]=newFrame P h D c j

theorem PairStage.atRoot_iff (s : PairStage P h j D c)
    (a : ReadyAt P h (oldRoot j) (5+2*j)) :
    Ranked (readFrame P h D c j) ↔ AtRoot P h j D c

theorem long_frame_iff_atRoot : LongFrame ↔
    ∀ n j,j<n → ∀ D c,PairStage (Floor.bare (n+1)) (5+2*n) j D c →
      1<D.length → AtRoot (Floor.bare (n+1)) (5+2*n) j D c

theorem long_frame_of_insertions
    (ins : ∀ n,Ranked (Floor.bare (n+1)) → Insertions (Floor.bare (n+1)) (5+2*n)) :
    LongFrame
```

### UniversalCall.lean

```lean
def archive (P : Pat) : World where
  Ctx := Unit
  top _ := max 3 P.length
  real _ W := P <+: W
  mor _ _ f := ∀ a, a≤max 3 P.length → f a=a
  high _ := le_max_left _ _
  fix := fun e=>e
  comp := fun a b i hi=>by simp [a i hi,b i hi]

theorem archive_per (P : Pat) : Persistent (archive P)

def Relative (P : Pat) (i : ℕ) (T : Pat) :=
  0<T.length ∧ ∀ d (W : Pat), P <+: W → W.length+1=i+d → Ranked W →
    Under Floor.F (W++tr (sh i d) T) → Ranked (W++tr (sh i d) T)

theorem Relative.shift (a : Relative P i T) (d) : Relative P (i+d) (tr (sh i d) T)

theorem Relative.apply (a : Relative P i T) (p : P <+: W) (ad : W.length+1=i)
    (r : Ranked W) (u : Under Floor.F (W++T)) : Ranked (W++T)

theorem Relative.repeat (a : Relative P i T) (p : P <+: W) (ad : W.length+1=i)
    (hi : 3< i) (r : Ranked W) (n) (u : Under Floor.F (W++copies i T n)) :
    Ranked (W++copies i T n)

def OnRelative (P : Pat) : Param.Check (archive P) := fun _ i j E=>
  ∀ W T : Pat, max 3 P.length< i → P <+: W → W.length+1=i → i+T.length=j →
    Relative P i T → Ranked W → Under Floor.F (W++T++E) → Ranked (W++T++E)

theorem Relative.extend (a : Relative P i T) (hi : max 3 P.length< i)
    (eq : i+T.length=j) (y : Param.Moves (archive P) (OnRelative P) () i j E) :
    Relative P i (T++E)

theorem Relative.many (a : Relative P i T) (hi : max 3 P.length< i)
    (eq : i+T.length=j) (y : Param.Moves (archive P) (OnRelative P) () i j E) (n) :
    Relative P i (T++copies j E n)

theorem relative_rules (P : Pat) : Param.Rules (archive P) (OnRelative P)

theorem Relative.block (a : Relative P i T) (hi : max 3 P.length< i)
    (eq : i+T.length=j) (y : Block (archive P) () i j E) :
    Relative P i (T++E)
```

### UniversalPair.lean

```lean
def AtWorld (w : World) : Test :=
  fun h b E=>∀ x,w.top x<h → Param.Red w x h b E

theorem in_world (a : Mobile (AtWorld w) h b D) (x : w.Ctx) :
    Block w x h b D

theorem world_closed (w : World) : AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Closed (AtWorld w)

theorem good_block (a : Good h b D) (w : World) (x : w.Ctx) :
    Block w x h b D

theorem relative_root (hi : 3< i) (P : Pat) : Relative P i [rt i]

def twinBody (h b c k n : ℕ) :=
  let i := c+(1+2*k)
  body h b c (Floor.bare k)++([w5 h b c i]++
    ([w6 h b c i (i+1)]++body i (i+1) (i+2) (Floor.bare n)))

theorem twin_stem (per : Persistent w) (l : Level w) (k n) :
    Param.Stem w l.prev l.h l.b l.c (twinBody l.h l.b l.c k n)

theorem Relative.twin (a : Relative P h T) (hi : max 3 P.length<h)
    (ad : h+T.length=b) (sz : b+D.length=c) (d : Block (archive P) () h b D) (k n) :
    Relative P h (T++(D++twinBody h b c k n))

theorem twin_rank (hh : 3<h) (ad : P.length+1=h) (sz : h+1+D.length=c)
    (d : Good h (h+1) D) (r : Ranked P) (k n)
    (u : Under Floor.F (host P h++D++twinBody h (h+1) c k n)) :
    Ranked (host P h++D++twinBody h (h+1) c k n)
```

### OverFrame.lean

```lean
theorem PairStage.over (s : PairStage P h j D c) :
    let i := c+(3+2*j)
    Ranked (newFrame P h D c j++body i (i+1) (i+2) (Floor.bare (j+1)))

theorem over_frame : OverFrame

theorem bo_ranked : Ranked AstraA.Named.bo

theorem all_floor_insertions (n : ℕ) :
    Ranked (Floor.bare (n+1)) → Insertions (Floor.bare (n+1)) (5+2*n)

theorem under_bo_ranked (u : Under AstraA.Named.bo X) : Ranked X
```

### Squares.lean

```lean
def Squares :=
  ∀ H U : Pat, 2≤H.length → Six (H++U) → Ranked (H++U) →
    Ranked (H++U++U.map (mapRow (sh (H.length+1) U.length)))

theorem square_six (lo : 2≤H.length) (s : Six (H++V)) :
    Six (H++V++V.map (mapRow (sh (H.length+1) V.length)))

theorem squares_iff : AllCrossings ↔ Squares
```

### DoubleCaller.lean

```lean
theorem Failure.moving (f : Failure W q) (cross : AllCrossings) :
    3≤hd q ∧ hd q<src q ∧ ¬Affine (W++[q])

theorem in_caller (u : RowAt i q) (d : Dom q a) (h : hd q≤a) (l : a<cutLo q) :
    a∈q.1

theorem two_moved (u : RowAt i q) (sz : q.1.length≤6)
    (da : Dom q a) (db : Dom q b) (h : hd q≤a) (ab : a<b) (l : b<cutLo q) :
    ∃ c d, q=([a,b,c,d,i,i+1],2) ∧ act q a=c ∧ act q b=d ∧
      ∀ z, Dom q z → a≤z → z<c → z=a ∨ z=b

def SingleSlot (t : R) := (t.1.length=4 ∧ t.2=1) ∨ (t.1.length=6 ∧ t.2=3)

theorem single_donor (u : RowAt i t) (h : 3≤hd t) (lt : hd t<src t)
    (w : t.1.length≤6) (nice : Nice t)
    (gap : ∀ z∈t.1, hd t<z → z<src t → False) : SingleSlot t

theorem Link.slot (l : Link (copyOp Z q) (spanRows Z q) t W r)
    (slot : SingleSlot t) : SingleSlot r

theorem Failure.donor (f : Failure Z q) (cross : AllCrossings) :
    ∃ t W r, Link (copyOp Z q) (spanRows Z q) t W r ∧ Failure W r ∧
      hd t<src t ∧ src t<cutLo q ∧ (hd r<hd q ∨
        ∃ c d, q=([hd t,src t,c,d,Z.length+1,Z.length+2],2) ∧
          hd r=c ∧ src r=d ∧ SingleSlot t ∧ SingleSlot r)
```

### TwoDonors.lean

```lean
theorem Link.old_head (f : Failure Z q)
    (l : Link (copyOp Z q) (spanRows Z q) t W r)
    (m : y∈W.drop i) (lo : hd q≤hd y) (up : hd y<cutLo q) :
    y∈Z.drop i

theorem Failure.untied (g : Failure W r) (cross : AllCrossings)
    (l : Link (copyOp W r) (spanRows W r) y P v) (b : Failure P v)
    (low : src y<cutLo r) : src v≠cutLo r

def FirstFailure (Z : Pat) (q : R) :=
  Failure Z q ∧ ∀ P v, Failure P v → hd q≤hd v ∧ (hd q=hd v → src q≤src v)

theorem FirstFailure.second (first : FirstFailure Z q) (cross : AllCrossings)
    (l : Link (copyOp Z q) (spanRows Z q) t W r) (g : Failure W r)
    (he : hd r=cutLo q) (slot : SingleSlot r) :
    ∃ y∈Z.drop (src r-1), hd q≤hd y ∧ hd y<cutLo q ∧ hd y<src y ∧
      ((src y<cutLo q ∧ hd q<hd y) ∨ (src y=cutLo q ∧ r.1.length=6))

def TwoDonors :=
  ∀ (Z : Pat) (a b c d n : ℕ),
    let q : R := ([a,b,c,d,n,n+1],2)
    Six (Z++[q]) → Ranked Z → 3≤a → Raw.case (Z++[q])=.M →
    ∀ t∈spanRows Z q, hd t=a → src t=b → SingleSlot t →
    ∀ y∈Z.drop (d-1), a≤hd y → hd y<c → hd y<src y →
      ((src y<c ∧ a<hd y) ∨ (src y=c ∧ t.1.length=6)) → Ranked (Z++[q])

theorem FirstFailure.excluded (first : FirstFailure Z q) (cross : AllCrossings)
    (h : TwoDonors) : False

theorem first_failure (f : Failure Z q) : ∃ W r, FirstFailure W r

theorem eleventh_iff : LateClosure Six ↔ Squares ∧ TwoDonors

theorem remote_iff_donors (cross : AllCrossings) :
    WellFounded RemoteCopy ↔ TwoDonors
```
