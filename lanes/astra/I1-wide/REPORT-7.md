# I1-wide, run 7

**Width six remains open.** The strongest reduction is in
[CutAlternatives](../../../lean/LogicUnity/Lanes/AstraA8/CutAlternatives.lean).

```lean
theorem alternatives_iff : LateClosure Six ↔ WellFounded FixedCut ∧ WellFounded FreshCut
```

The two tests concern successive copies or repeats whose sources come back
to the old context. In one test the starting prefix stays fixed. In the
other, each tested interval begins strictly beyond the whole previous
context. Both require explicit obstructions from the external suppliers
of the tested rows. Neither well-foundedness proof is in hand.

There is a new unconditional ranking result for six-entry rows
`[3,c,d,p,n,n+1]/3` over ranked histories, a literal ranked counterexample
to the structural high-head inference, and a weaker certificate at the
one-row reentry root. I found no unranked pattern. All statements with a
`Failure` hypothesis remain conditional.

## Where the proposed iteration breaks

1. **Flexibility at the moved cut.** `Settled X` means that every
   six-clean test whose input is a strict literal descendant of X has
   accessible output. This is the full induction hypothesis on a ranked
   input. `Settled.beyond` pays every insertion beyond the old context.
   `Settled.at_link` handles earlier cuts given flexibility of the old
   context there. `Settled.inner_flex` gives `Flex (j+e) Y` when both
   the preceding input and the relocated input are settled. These are
   independent hypotheses. The local supplier result below obtains
   this Flex directly for a subfamily.
2. **Earlier and head.** If an original failure survives at source c,
   `Failure.no_later` rules out `Earlier p` for every p greater than c.
   The original failure itself violates the quantifier. Using
   `Earlier (j+e)` would already eliminate that failure. A literal low
   exit is given below. `Failure.inner_descent` avoids both requirements
   on the next exit and also avoids Flex there. The failed successor test
   has input strictly below either the preceding test input or the actual
   relocated input. The latter already lies strictly below W. The argument
   uses `Settled.simple` for low exits, including limits, and
   `Settled.context` for high copies. There is no common decreasing
   source bound in this argument.
3. **Suffix starting in the context.** `Checked.descend` splits the
   *actual* child of either kind at the preceding K. It preserves the
   exact crop even when the entire span ends inside K. This solves the
   bookkeeping issue. The context has its own rank, and that rank has
   no general strict comparison to the tested input's rank in the proof.

A second exact formulation, `context_iff`, minimizes just the ranked
input over all tests. It suffices to treat a direct terminal external
exit under `Settled`. A low exit requires Flex at its source in K. A
high exit requires accessibility of the actual image of `spanRows K q`
over the ranked output prefix when the result is Six. This is another
way to see the independent context obligation.

## Literal low exit

Use base followed by roots at 3 through 7, donor
`[3,4,6,7,8,9]/3` at 8, a root at 9, and `nodeRow 3 10` at 10.
Call this prefix P and let M be P followed by roots at 11 and 12.
`LowReturn.low_exit` and `LowReturn.literal_links` check both raw steps,
the two actual copy tests and their links.

```text
P ++ [[4,6,9,10,11,12]/3]
  → M ++ [[3,10,11,12,13,14]/3]
  → M ++ [[0,1,2,12,13,14]/3]
```

The first context ends at 10, strictly before the second upper cut 11.
The second row moves source 3 to the only late destination 12.
`Earlier 4`, `Flex 10 M` and `Flex 12 M` hold. The next head is zero
and the case is limit. This refutes a high-head inference from the
structural data alone. The initial pattern is proved ranked, so the
example cannot refute an implication that also assumes failure, or
identify a witness selected by that implication.

## A ranked subclass and the actual inner step

`Light p W` inspects only rows in `W.drop (p-1)` whose source is below p.
Each must have source below 4, or source 4 and either low head or length
different from six. The length in the stamp matters at 4. Other entries
may mention the gap. `Light.flex` proves the insertion property on a
ranked Six prefix. `small_exit_rank` applies to an arbitrary tested
renaming with a flexible destination above 4. The external images must
pass `SmallExit`, which also permits the designated destination for a
low head, a tied head, or a four-entry row of head at most 4.

`three_jump_flex` ranks the indicated /3 row given Flex at p, and
`three_jump_light` obtains this from Light. In `GapExample.occupied`
the row `[5,9,10,11]/1` mentions 5 in the gap. The extension by
`[3,6,7,9,11,12]/3` is noncolored and fails `ClearAt 4 9`. Its first
M call exposes a limit. This is an unconditional source-based criterion.

`Failure.light_inner` uses `Earlier 4` throughout. Assume a high
six-entry /3 failure of head at most 4, lower cut above 4, Flex there,
and Light at every eligible only-late destination j. Its head must be
4. The actual inner witness has both Flex conclusions, Light at j+e,
and successor `[3,j+e,d,k,n,n+1]/3`. Here k lies beyond the inserted
context L. Both Light and Flex must fail at k. `BrokenShift` retains
an actual failed insertion and an inaccessible trial with strict source
bound, first the relocated input and then W by rebasing. This excludes
a second light destination. It leaves heavy suffixes and general /2
steps outside this particular argument.

## The uniform iteration and the two tests

A `Checked` point x consists of an operator, an argument, its Test, and
Six on the output. Write H, K and B for its source prefix, target context
and argument. Input is H ++ B. Both the input and K are ranked.
`Checked.descend` takes any failed point to another failed point by
`CutEdge`. The edge records a Link, an actual Part a with argument D,
a raw step and prefix witnesses. The context contribution uses

```lean
  y.arg=D.take (x.op.K.length-a.H.length)
  y.input=x.op.K.take (a.H.length+D.length)
```

If this crop succeeds, the remainder is an image of a strict piece
of x.input. Testing it over the successful crop gives the full failed
output on a strictly smaller input. Otherwise the crop itself is the
next failed test. In both cases K persists as a prefix of the next
context. A zeroth repeat could not fail because it reconstructs the
ranked input. This explains the repeat case of `Part.extends_context`.

`Switch` compresses any finite stretch of edges with strict literal
input descent followed by one edge without that descent. The last edge
must use the crop. Its input is a prefix of the immediately preceding
context, hence of its own context. `Checked.switch_iff` proves
`Acc Switch x ↔ A x.output`. The forward proof nests induction on
ranked inputs. For the converse, `CutEdge.bound` obtains strict literal
output descent **under accessibility of the parent output**. I use the
recorded Below witness and prefix accessibility there. No unconditional
literal path through arbitrary prefix extractions is asserted.

`rising_wf` minimizes a natural statistic among reachable inaccessible
points and repeats after one strict step. Applied to H length and
argument length, it gives the exact reduction `growth_iff`. The literal
prefix comparisons follow because both inputs sit inside nested contexts.

```lean
def Growth (y x : Checked) :=
  TransGen Switch y x ∧ x.input<+:x.op.K ∧ y.input<+:y.op.K ∧
  x.op.K<+:y.op.K ∧ x.op.H<+:y.op.H ∧ x.input<+:y.input ∧ x.arg.length ≤ y.arg.length

def Exposed (x : Checked) :=
  (∃ t∈x.arg, src t≤x.op.H.length ∧
    ¬LowSource (x.op.f (src t)) (x.op.f (hd t)) t.1.length) ∧
  ∀ p, 4<p → p≤x.op.K.length → Light p x.op.K →
    ∃ t∈x.arg, src t≤x.op.H.length ∧
      ¬SmallExit p (x.op.f (src t)) (x.op.f (hd t)) t.1.length

def FixedCut (y x : Checked) :=
  Growth y x ∧ Exposed x ∧ Exposed y ∧ x.op.H=y.op.H ∧ x.arg<+:y.arg

def FreshCut (y x : Checked) :=
  Growth y x ∧ Exposed x ∧ Exposed y ∧ x.op.K<+:y.op.H ∧ x.op.K.length<y.op.H.length
```

`Checked.exposed` supplies the two local supplier obstructions at every
inaccessible Growth point. `growth_far` shows that well-foundedness of
FixedCut would give arbitrarily large H at inaccessible successors of
any inaccessible point. Choose H longer than the whole old K. This
gives FreshCut, proving `alternatives_iff`. These are subsequence tests.
Intermediate edges need not satisfy their endpoint comparisons. Equality
is allowed in FixedCut. There is no inference from the ranks of all
finite K prefixes to a rank of their union.

## Reentry through the one-row root

[HistoryStock](../../../lean/LogicUnity/Lanes/AstraA8/HistoryStock.lean)
uses A7's same-run [ActivationReturn](../../../lean/LogicUnity/Lanes/AstraA7/ActivationReturn.lean).
Keep an earlier parsing prefix U and lower parameter g separately from
the current cut h and saved context K.

```lean
structure Accepts (g : ℕ) (U : Pat) (h : ℕ) (K : Pat) : Prop where
  pos : 3<g
  lower : g<U.length+1
  cut : U.length+1≤h
  extend : ∀ V, History h K V →
    ∃ t D, Shape t g (U.length+1) (U.length+1) D ∧ V=U++D

def HistoryStock (x : Config) := ∃ g U, Accepts g U x.h x.U
```

At a terminal, the one retained face can absorb a further history as
children. Save that result after the preceding full shape at the earlier
cut. `terminal_stock` proves this for every Terminal witness. On OK
configurations TreeStock implies HistoryStock. `stock_strict` supplies a
literal reachable OK witness from `Stages.startTape 2` with HistoryStock
and without TreeStock. `accepts_route` preserves the same g and U across
all saved routes, including a push that changes h. No Local 3 restriction
is needed. `accepts_finish` gives the exact lower bare-root rank test.

`tree_request_stock` gives a conditional next-cut rule for treeEvaluate.
It needs Accepts at the prefix before the saved interval, with parameter
strictly below g. `Layers` iterates this rule. `layered_evaluator`
still requires rank for the bottom family's OK bare roots over History
extensions. I have not derived this from First, identified the terminal
witness with an evaluator output, or proved FourTest or p_BO.

## Conjecture and next step

I expect FixedCut to be the more tractable half. The original tested
rows persist literally at a fixed H, and the external source addresses
there range over a fixed finite set. The images of those addresses can
still move as K grows. The occupied-gap theorem gives evidence that the
relevant distinction is which sources supply an exit, even with other
mentions in the gap. The low example shows why an argument based only
on the next head fails.

**Single next step.** Prove a restriction lemma for FixedCut paths
tracking the images of the external suppliers in the first argument
through later tests. The intended use is to project a repeated supplier
back to a strict test below that first ranked input, and to separate
exits first introduced by the growing argument. The current prefix
comparisons do not imply agreement of the two renamings. That is the
specific missing comparison. FreshCut would remain a separate problem.

## Local verification

On `work/i1-recovery-20261212`, Lean 4.32.0-rc1, all eight new modules
compiled in order with zero warnings. All 72 named theorems have individual
`#print axioms` checks. I matched those names to the elaborator output.
Only `propext`, `Classical.choice` and `Quot.sound` occur. There are no
`sorry`, `admit` or `native_decide` uses. The literal checks are in the
Lean proofs. No bounded search is used. The main Lean project has the
cached dependencies. The separate verification project lacked a local
Mathlib checkout. The integration gate and publication are left to the
integrating collaborator.

With the imported modules built, including A7 ActivationReturn, reproduce
from the repository root with

```bash
cd lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for n in ContextCut LowReturn SupplierCut InnerLight CutIteration GrowingCuts CutAlternatives HistoryStock
do
  f="LogicUnity/Lanes/AstraA8/$n"
  lean "$f.lean" -o ".lake/build/lib/lean/$f.olean" || exit 1
done
```

## Exact theorem statements

The following headers are copied from the sources with proofs omitted.
The links give the imports, open namespaces and local definitions.

### [ContextCut](../../../lean/LogicUnity/Lanes/AstraA8/ContextCut.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P U T V W K B X Y : Pat} {r t q : R} {p d n c e : ℕ} {o a : Op}

theorem Settled.pay (s : Settled X) (h : Piece X K.length V)
    (k : A K) (six : Six (K++V)) : A (K++V)

theorem Failure.no_later (f : Failure W q) (h : src q<p) : ¬Earlier p

theorem Settled.extend (s : Settled X) (piece : Piece X K.length V)
    (lo : 3≤p) (le : p≤K.length) (fl : Flex p K) : Flex p (K++V)

theorem Settled.beyond (s : Settled (o.H++V)) (v : Test o V) (l : Link o V t W q)
    (lt : o.K.length<p) (le : p≤W.length) : Flex p W

theorem Settled.at_link (s : Settled (o.H++V)) (v : Test o V) (l : Link o V t W q)
    (lo : 3≤p) (le : p≤W.length) (old : p≤o.K.length → Flex p o.K) : Flex p W

theorem Settled.inner_flex {L D : Pat} {z u : R} {j : ℕ}
    (s : Settled (o.H++B)) (v : Test o B) (l : Link o B t W q)
    (pos : 3≤c) (cut : c≤j) (cross : o.K.length<j) (bound : j≤W.length)
    (i : Insert c W e L)
    (pay : Settled (a.H++D)) (test : Test a D) (next : Link a D z Y u)
    (ctx : a.K=L) : Flex (j+e) Y

theorem Link.source_bound (v : Test o V) (l : Link o V t W q) :
    src q≤o.K.length

theorem Settled.context (s : Settled (o.H++V)) (v : Test o V) (l : Link o V t W q)
    (f : Failure W q) (hi : 3≤hd q) :
    let E := spanRows o.K q
    Six (W++E.map (mapRow (act q))) ∧ ¬A (W++E.map (mapRow (act q)))

theorem Settled.simple (s : Settled (o.H++V)) (v : Test o V) (l : Link o V t W q)
    (f : Failure W q) (kind : hd q=src q ∨ hd q<3) : ¬Flex (src q) o.K

theorem Settled.exclude (s : Settled (o.H++V)) (v : Test o V) (l : Link o V t W q)
    (f : Failure W q) (old : Settled X)
    (pc : Piece X (src q-1) (o.K.drop (src q-1))) : False

theorem Failure.two_bounds (f : Failure W q) (v : Test o V) (l : Link o V t W q)
    (pc : Piece X (src q-1) (o.K.drop (src q-1))) :
    ∃ a D, Test a D ∧ Six (a.out D) ∧ ¬A (a.out D) ∧
      (TransGen (StepR rawStep) (a.H++D) X ∨
       TransGen (StepR rawStep) (a.H++D) (o.H++V))

theorem Failure.inner_descent (f : Failure W q) (hi : 3≤hd q)
    (size : q.1.length=6) (early : Earlier c) (head : hd q≤c)
    (low : c<cutLo q) (flex : Flex (cutLo q) W)
    (v : Test o B) (l : Link o B t W q) (up : o.K.length<cutHi q) :
    ∃ j e L D z Y u, cutHi q≤j ∧ j≤W.length ∧
      Insert (cutLo q) W e L ∧
      let a := relocate (copyOp W q) (cutLo q) e L
      Test a D ∧ Link a D z Y u ∧ src u=j+e ∧ Failure Y u ∧
      TransGen (StepR rawStep) (a.H++D) W ∧
      ∃ b C, Test b C ∧ Six (b.out C) ∧ ¬A (b.out C) ∧
        (TransGen (StepR rawStep) (b.H++C) (o.H++B) ∨
         TransGen (StepR rawStep) (b.H++C) (a.H++D))

theorem ContextTest.pays (h : ContextTest) (v : Test o V) (six : Six (o.out V)) :
    A (o.out V)

theorem context_iff : LateClosure Six ↔ ContextTest
end LogicUnity.Lanes.AstraA8.Transform
```

### [LowReturn](../../../lean/LogicUnity/Lanes/AstraA8/LowReturn.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P U T V W K B X Y : Pat} {r t q : R} {p d n c e : ℕ} {o a : Op}

theorem flex_of_suppliers (s : Six W) (a : A W) (lo : 3≤p) (le : p≤W.length)
    (safe : ∀ y∈W.drop (p-1), src y<p → ¬Bad Six (src y) (hd y)) : Flex p W
namespace LowReturn

theorem low_exit :
    Six (prefix10++[first]) ∧ Ranked (prefix10++[first]) ∧
    rawStep (prefix10++[first]) 0=some (middle++[second]) ∧
    rawStep (middle++[second]) 0=some (middle++[lastRow]) ∧
    Six (middle++[second]) ∧ Earlier 4 ∧ 3≤hd second ∧ hd second≤4 ∧
    second.1.length=6 ∧ 4<cutLo second ∧ Flex (cutLo second) middle ∧
    cutHi second≤src lastRow ∧ src lastRow≤middle.length ∧ hd lastRow=0 ∧
    Raw.case (middle++[lastRow])=.limit ∧ Flex (src lastRow) middle

theorem last_link (v : Test o (B++[t])) (ext : src t≤o.H.length) (a : A (o.out B)) :
    Link o (B++[t]) t (o.out B) (mapRow o.f t)

theorem literal_links :
    let o := copyOp prefix10 first
    let a := copyOp middle second
    Test o (spanRows prefix10 first) ∧ Link o (spanRows prefix10 first) donor middle second ∧
    o.K.length<cutHi second ∧ Test a (spanRows middle second) ∧
    Link a (spanRows middle second) (nodeRow 3 10) middle lastRow ∧
    OnlyLate second (src lastRow) ∧ act second (src (nodeRow 3 10))=src lastRow ∧
    hd lastRow=0
end LowReturn
end LogicUnity.Lanes.AstraA8.Transform
```

### [SupplierCut](../../../lean/LogicUnity/Lanes/AstraA8/SupplierCut.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P U T V W K B X Y : Pat} {r t q : R} {p d n c e : ℕ} {o a : Op}

theorem Failure.not_low (f : Failure W q) :
    ¬LowSource (src q) (hd q) q.1.length

theorem Light.flex (h : Light p W) (s : Six W) (a : A W) (lo : 3≤p) (le : p≤W.length) :
    Flex p W

theorem Flex.no_small (g : Flex p W) (lo : 3≤p) (f : Failure W q)
    (kind : SmallExit p (src q) (hd q) q.1.length) : False

theorem SmallExit.shift {x b : ℕ} (h : SmallExit p x b n) (lo : 4<p) (d : ℕ) :
    SmallExit (p+d) (sh p d x) (sh p d b) n

theorem small_exit_rank (v : Test o V) (s : Six (o.out V))
    (lo : 4<p) (le : p≤o.K.length) (g : Flex p o.K)
    (small : ∀ t∈V,src t≤o.H.length → SmallExit p (o.f (src t)) (o.f (hd t)) t.1.length) :
    Ranked (o.out V)

theorem light_copy_rank (s : Six (W++[q])) (r : Ranked W) (hi : 3≤hd q)
    (lo : 4<p) (le : p≤W.length) (g : Light p W)
    (small : ∀ t∈spanRows W q,src t<cutLo q →
      SmallExit p (act q (src t)) (act q (hd t)) t.1.length) :
    Ranked (W++[q])

theorem three_jump_flex (eq : q=([3,c,d,p,n,n+1],3)) (s : Six (W++[q]))
    (r : Ranked W) (h : Flex p W) : Ranked (W++[q])

theorem three_jump_light (eq : q=([3,c,d,p,n,n+1],3)) (s : Six (W++[q]))
    (r : Ranked W) (h : Light p W) : Ranked (W++[q])
namespace GapExample

theorem occupied :
    Six (start++[top]) ∧ Light 9 start ∧ ¬ClearAt 4 9 start ∧
    ¬Colored (start++[top]) ∧ Ranked (start++[top]) ∧
    rawStep (start++[top]) 0=some (start++[nodeRow 9 11]) ∧
    Raw.case (start++[nodeRow 9 11])=.limit
end GapExample
end LogicUnity.Lanes.AstraA8.Transform
```

### [InnerLight](../../../lean/LogicUnity/Lanes/AstraA8/InnerLight.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P U T V W K B X Y : Pat} {r t q : R} {p d n c e : ℕ} {o a : Op}
variable {j : ℕ}

theorem Light.insert (h : Light j W) (v : Valid W) (lo : 4<c) (l : c≤j)
    (i : Insert c W e K) : Light (j+e) K

theorem Light.link (h : Light p o.K) (v : Test o V) (l : Link o V t W q)
    (le : p≤o.K.length) (gap : ∀ x,o.S x → o.f x<p → o.f x<4) : Light p W

theorem three_gap (v : Valid (W++[q])) (sz : q.1.length=6) (st : q.2=3)
    (hi : 3≤hd q) (one : OnlyLate q j) (jump : cutLo q<j)
    (ds : Dom q p) (low : p<cutLo q) (eq : act q p=j)
    {x : ℕ} (d : Dom q x) (lt : x<cutLo q) : act q x<hd q ∨ act q x=j

theorem Link.rigid_shift (v : Test o V) (l : Link o V t W q)
    (cross : o.K.length<p) (le : p≤W.length) (n : ¬Flex p W) :
    BrokenShift (o.H++V) W p

theorem Failure.light_inner (f : Failure W q) (hi : 3≤hd q)
    (size : q.1.length=6) (st : q.2=3) (head : hd q≤4) (low : 4<cutLo q)
    (flex : Flex (cutLo q) W)
    (light : ∀ j, OnlyLate q j → cutHi q≤j → j≤W.length → Light j W) :
    hd q=4 ∧ ∃ j e L D z Y u, OnlyLate q j ∧ cutHi q≤j ∧ j≤W.length ∧
      Insert (cutLo q) W e L ∧
      let a := relocate (copyOp W q) (cutLo q) e L
      Test a D ∧ Link a D z Y u ∧ src u=j+e ∧ Failure Y u ∧
      Flex (cutLo q+e) Y ∧ Light (j+e) Y ∧ Flex (j+e) Y ∧
      hd u=3 ∧ u.1.length=6 ∧ 4<cutLo u ∧ L.length<cutHi u ∧
      TransGen (StepR rawStep) (a.H++D) W ∧
      ∃ d k n, u=([3,j+e,d,k,n,n+1],3) ∧ ¬Light k Y ∧ ¬Flex k Y ∧
        BrokenShift (a.H++D) Y k ∧ BrokenShift W Y k
end LogicUnity.Lanes.AstraA8.Transform
```

### [CutIteration](../../../lean/LogicUnity/Lanes/AstraA8/CutIteration.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P U T V W K B X Y : Pat} {r t q : R} {p d n c e : ℕ} {o a : Op}
namespace Checked
end Checked
variable {x y : Checked}

theorem Part.interval (part : Part W q a) (test : Test a B) (f : Failure W q)
    (le : src q≤K.length) : a.H.length≤K.length ∧ a.H++B<+:W

theorem cut_split (h : a.H++B<+:K++V) (le : a.H.length≤K.length) :
    a.H++B.take (K.length-a.H.length)=K.take (a.H.length+B.length) ∧
    B.drop (K.length-a.H.length)<+:V

theorem cut_trial (test : Test a B) (six : Six (a.out B)) (K : Pat) :
    ∃ y : Checked, y.op.H=a.H ∧ y.op.K=a.K ∧ y.op.f=a.f ∧
      y.arg=B.take (K.length-a.H.length) ∧
      y.output=a.out (B.take (K.length-a.H.length)) ∧ y.output<+:a.out B

theorem piece_remainder (piece : Piece X K.length V) (test : Test a B)
    (le : a.H.length≤K.length) (h : B.drop (K.length-a.H.length)<+:V)
    (big : K.length≤a.H.length+B.length) :
    Piece X (a.out (B.take (K.length-a.H.length))).length
      ((B.drop (K.length-a.H.length)).map (mapRow a.f))

theorem Part.extends_context (part : Part W q a) (test : Test a B)
    (no : ¬A (a.out B)) : W<+:a.K

theorem Checked.descend (bad : ¬A x.output) : ∃ y, CutEdge y x ∧ ¬A y.output

theorem join_literal (a : TransGen (StepR rawStep) P U)
    (b : ReflTransGen (StepR rawStep) U W) : TransGen (StepR rawStep) P W

theorem literal_acc (b : ReflTransGen (StepR rawStep) U W) (a : A W) : A U

theorem CutEdge.bound (r : CutEdge y x) (ok : A x.output) :
    TransGen (StepR rawStep) y.output x.output

theorem Switch.source (r : Switch y x) :
    ∃ z, ReflTransGen CutEdge z x ∧
      ReflTransGen (StepR rawStep) z.input x.input ∧
      y.input<+:z.op.K ∧ ¬TransGen (StepR rawStep) y.input z.input

theorem Checked.switch_iff : Acc Switch x ↔ A x.output

theorem switches_iff : LateClosure Six ↔ WellFounded Switch
end LogicUnity.Lanes.AstraA8.Transform
```

### [GrowingCuts](../../../lean/LogicUnity/Lanes/AstraA8/GrowingCuts.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {α : Type} {r : α → α → Prop} {x y : Checked}

theorem rising_wf (size : α → ℕ) (w : WellFounded (Rising r size)) : WellFounded r

theorem CutEdge.keep (e : CutEdge y x) : x.op.K<+:y.op.K

theorem Switch.keep (e : Switch y x) : x.op.K<+:y.op.K ∧ y.input<+:y.op.K

theorem switch_path (e : TransGen Switch y x) : x.op.K<+:y.op.K ∧ y.input<+:y.op.K

theorem growth_iff : LateClosure Six ↔ WellFounded Growth
end LogicUnity.Lanes.AstraA8.Transform
```

### [CutAlternatives](../../../lean/LogicUnity/Lanes/AstraA8/CutAlternatives.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {x y z : Checked}

theorem Growth.trans (d : Growth z y) (e : Growth y x) : Growth z x

theorem Checked.exposed (bad : ¬Acc Growth x) : Exposed x

theorem growth_far (w : WellFounded FixedCut) (n : ℕ) (b : ¬Acc Growth x) :
    ∃ y, Growth y x ∧ ¬Acc Growth y ∧ x.op.H.length+n<y.op.H.length

theorem alternatives_iff : LateClosure Six ↔ WellFounded FixedCut ∧ WellFounded FreshCut
end LogicUnity.Lanes.AstraA8.Transform
```

### [HistoryStock](../../../lean/LogicUnity/Lanes/AstraA8/HistoryStock.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Joint.Reentry
variable {g h b c : ℕ} {U V W D E K : Pat} {x y : Config} {t : Plan}

theorem Accepts.lt (a : Accepts g U h K) : g<h

theorem Accepts.keep (a : Accepts g U h K) (r : History h K V) : Accepts g U h V

theorem Accepts.full (z : Shape t g b b D) (hg : 3<g) (gb : g<b) (ad : U.length+1=b) :
    Accepts g U b (U++D)

theorem Accepts.face (z : Shape t g b b D) (hg : 3<g) (gb : g<b) (ad : U.length+1=b)
    (atK : K=U++D) :
    Accepts g U (K.length+1) (K++[Frames.face g b (K.length+1)])

theorem tree_accepts (f : OK x) (a : TreeAt g x) :
    Accepts g (x.U.take (x.h-1)) x.h x.U

theorem tree_stock_weaker (f : OK x) (a : TreeStock x) : HistoryStock x

theorem terminal_stock (a : Terminal U g b V W E) :
    Accepts g U (stemRoot g b W).h (stemRoot g b W).U ∧
    ¬TreeStock (stemRoot g b W)

theorem stock_strict :
    ∃ x : Config, OK x ∧ Calls (code x) (Stages.startTape 2) ∧
      HistoryStock x ∧ ¬TreeStock x

theorem Accepts.push (a : Accepts g U h K) (hb : h<b) (ad : K.length+1=b)
    (z : Shape t h b b D) : Accepts g U b (K++D)

theorem accepts_step (a : Accepts g U x.h x.U) (f : OK x) (r : Next y x) :
    Accepts g U y.h y.U

theorem accepts_route (a : Accepts g U x.h x.U) (f : OK x) (r : Route y x) :
    Accepts g U y.h y.U

theorem accepts_finish (a : Accepts g U x.h x.U) (f : OK x) :
    (∃ V, Restored U g (code x) V) ∧
    (Ranked (code x) ↔ ∀ V, Restored U g (code x) V → Ranked (code (treeRoot g V)))

theorem forest_history (f : Forest g U V) : History g U V

theorem tree_next (p : Accepts h K g (x.U.take (x.h-1))) (t : TreeTerminal g x V) :
    Accepts h K (treeRoot g V).h (treeRoot g V).U

theorem tree_request_stock (g : ℕ) (D : Config → Prop) (stock : ∀ x, D x → TreeAt g x)
    (parent : ∀ x, D x → Accepts h K g (x.U.take (x.h-1)))
    {j : Job} (r : Request j (treeEvaluate g D stock)) :
    ∃ V, ∃ f : OK (treeRoot g V), h<g ∧ Accepts h K g V ∧
      ∀ P, Produces (openedRoot (treeRoot g V) f rfl) P ↔ Produces j.run P
variable {R : ℕ → Pat → Prop}

theorem Layers.keep (a : Layers R h K) (closed : ∀ g U V, R g U → History g U V → R g V)
    (r : History h K W) : Layers R h W

theorem Layers.bare (a : Layers R h K)
    (pay : ∀ g U V, R g U → History g U V → OK (treeRoot g V) → Ranked (code (treeRoot g V)))
    (r : History h K W) (f : OK (treeRoot h W)) : Ranked (code (treeRoot h W))

theorem layers_rank (a : Accepts g U x.h x.U) (p : Layers R g U)
    (pay : ∀ h K V, R h K → History h K V → OK (treeRoot h V) → Ranked (code (treeRoot h V)))
    (f : OK x) : Ranked (code x)

theorem layered_evaluator (i : Config) (f : First i) (g : ℕ)
    (stock : ∀ x, ResumeAt i x → TreeAt g x)
    (parent : Layers R g (i.U.take (i.h-1)))
    (pay : ∀ h K V, R h K → History h K V → OK (treeRoot h V) → Ranked (code (treeRoot h V))) :
    Acc Request (treeEvaluate g (ResumeAt i) stock)
end LogicUnity.Lanes.AstraA8.Joint.Reentry
```
