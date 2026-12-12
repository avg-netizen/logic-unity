# I1-wide, third run

**The return reaches its donor and forces a further jump beyond the old prefix.**
Clean width six remains open. I proved a sharper exact reduction and a
reducibility candidate for clean attachments at arbitrary width. The
candidate closes the late pair, triple and limit cases under a common
condition on the old suffix. Two unconditional applications are
`move_four` and `three_jump`. These results concern rank existence.

## Candidate for the completion lane

In [Operators.lean](../../../lean/LogicUnity/Lanes/AstraA8/Operators.lean),
namespace `LogicUnity.Lanes.AstraA8.Transform`, the definitions are

```lean
structure Op where
  H : Pat
  K : Pat
  S : ℕ → Prop
  f : ℕ → ℕ
  accept : Pat → Prop

def Op.out (o : Op) (V : Pat) := o.K ++ V.map (mapRow o.f)

structure Test (o : Op) (V : Pat) : Prop where
  ren : Ren o.H.length o.K.length o.S o.f
  left : base<+:o.H
  right : base<+:o.K
  start : A o.K
  allowed : o.accept V
  supported : OnRows o.S V
  valid : Valid (o.H++V)
  clean : Clean (o.H++V)
  ranked : A (o.H++V)
  target : Valid (o.out V)
  pure : Clean (o.out V)

def Red (o : Op) := ∀ V, Test o V → A (o.out V)
```

`A` is raw accessibility, equivalent to rank existence on valid inputs.
H is the source prefix, K the target prefix, S the supported names,
f the partial increasing renaming fixing 0,1,2 and translating internal
addresses. K may be unrelated to H beyond the length inequality.
The predicate `accept` allows a family of ranked continuations. The
copy and repeat requests below each specialize it to one tail.

**The checked result is `Red o ↔ Acc JumpRequest o`.** Both the
uncompressed and compressed operator relations have only positive
rank premises. They can be used before proving the target ranked.

The completion lane's [third report](../I1-completion/REPORT-3.md)
now reduces k = 2 to `Frames.FourTest`. Its `Red` allows arbitrary
transformations of test environments. Here the ranked input is H·V,
and the transformation is restricted to K·f(V). One possible transfer
is to let a trial request another operator only
when **every** test output of that operator fits under a single child
of a linked exit. This permits induction even if different input
continuations need different successor operators. For a history
interpretation such as `attach8`, one would need a replacement for
the external-exit extraction theorem `test_exit` and an output bound
such as `request_bound`. In particular, the two triples after the
second E in `return_copy` would require a new operator that admits
them, and the history V of `FourTest` is not assumed ranked. The
present renaming does not interpret a root as a translated five. No completion or p_BO result is claimed.

## How the induction works

1. In a test on V, a `Link` keeps the external donor t in V, a ranked
   source continuation H·B·u reached from H·V, its stamp through the
   source, and the actual target W·q, where W=K·f(B) is ranked and
   q=f(u). It keeps `Below` from the output of the test to W·q.
   Unlike `Follow`, it makes no negative assertion about W·q. By
   `attach_exact`, a failed test has a link whose W·q fails.
2. A `Request a o` takes one raw child X of that exit. For M, a is the
   operator copying the actual interval over W. For a limit it appends
   one further shifted suffix to a partial repeat. For every test U of
   a, its output must be a prefix of X. In the failure direction the
   first failing block exists because the whole repeat fails and its
   first block gives W. The proof works for every limit index.
3. `reducible` is induction on `Acc Request o`. Every failed test would
   request a nonreducible operator. Conversely, if o is reducible, all
   tests of one requested operator are bounded by a **single** test of
   o in strict raw descent. In this direction `Below` becomes literal
   reachability because the output is ranked and clean. Prefix passages
   use the complete-prefix theorem. The raw call at the exit gives
   strictness even when a prefix passage changes nothing. Induction on
   this bound proves `accessible`, giving `red_iff`.
4. In [Active.lean](../../../lean/LogicUnity/Lanes/AstraA8/Active.lean),
   an operator is active if some request from it uses a target source
   above |H|+1. A `JumpRequest` predecessor is a strict request descendant
   that is active. Every such predecessor is a copy of width above four
   (`active_wide` applied at the last edge). Between active operators
   every consecutive pair of requests lowers the source, or ties it
   with lower cost. A repeat always lowers it. `jump_red` inducts on
   accessibility of active operators, using the numerical induction
   `between` only on the intervening stretches. This proves
   `jump_iff`. The compression gives no bound on the number of jumps.

## The linked pair return

Write c for the initial lower cut, p for the image of the jumping
source, Z for the initial ranked prefix. For the /2 pair case,
p=d. Assume the minimality hypotheses of run 2. The full chain is in
[PairLift.lean](../../../lean/LogicUnity/Lanes/AstraA8/PairLift.lean)
and [Echo.lean](../../../lean/LogicUnity/Lanes/AstraA8/Echo.lean).

* The transported bad pair q=(c,p) is over W extending Z. A failure
  forces the open interval (c,p) clear from p onwards. An exit strictly
  below p in the pair copy has image strictly below c. The tied exit
  must be a triple or limit at p by `stopped`. Its prefix U extends W.
  All names newly appended after W are below c or at least p.
* The triple gives exactly two blocks. A limit gives a dyadic number
  of blocks. In either case `Echo` records a linked exit inside a
  particular further block, with k ≥ 1 whole blocks already present.
  Give this repetition the support x ≤ c or x ≥ p. This restriction is
  important. A stamp through the source alone says nothing about the
  upper cut. With this support every parameter above c in the returning
  terminal u lies beyond **all of U**, because the repeat translates
  from p onwards. The source of u must be c. A failure at the least
  source must be a high six by `Failure.wide`.
* The actual donor y is in U from p onwards. It cannot have been
  appended after W, since that part has no c. In W beyond Z its
  head would have lower cost at c by the original copy descent.
  Thus y lies in Z from p onwards, has six entries, source c and the
  same head as u, at least the initial head and strictly below c.
  With i the owner of y, Lean gives p ≤ i < cutHi(u) and y in the
  new span. In fact U from c onwards is a prefix of that span.
* [Next.lean](../../../lean/LogicUnity/Lanes/AstraA8/Next.lean)
  strengthens the result. Every image strictly above the cut is at
  least the upper cut, since the two cut entries are consecutive.
  Hence even for a wide initial copy, a tied high exit reaches its
  original supplier. A nonempty moved band would omit the supplier's
  moved source and fail clearance. This is `stopped_any`. At the
  least failing source a tied failure is now impossible, so
  `Failure.beyond` forces another linked failure, at a source at
  least cutHi(u), strictly past U. This last step needs source
  minimality only.

The target links use raw steps and prefix passages. Only the source
paths in the links are asserted to be literal raw paths without an
extra rank hypothesis. The old row y itself sits in a ranked prefix.

## Exact residual and ranked classes

[Residual.lean](../../../lean/LogicUnity/Lanes/AstraA8/Residual.lean)
gives two formulations. `linked_iff` adds the full `PairChain` to
`SixGap`, including both subsequent failures. `operator_iff` removes
all negative rank premises from the test `Ready`. It asks for
`Acc JumpRequest (copyOp Z r)` over ranked Z for just the six-entry
transients passing this test. In the pair case the two links, old
position, head bound, clearance, reach through the donor and further
jump remain. The other alternatives retain the old suffix test for a
wide donor or a source in the old gap. `Ready` quantifies over paths
and ranked inputs, so it is not a finite syntax test.

[Closure.lean](../../../lean/LogicUnity/Lanes/AstraA8/Closure.lean)
gives a way to prove operator accessibility. In `Gate o c p`, lower
sources below c are safe, external images are at most c or equal to p,
and images at c have safe heads. The old suffix from p is clear of
(c,p) and contains no dangerous high six at c. The tests have width at
most six on output. `Gate.close` leaves only accessibility at a linked
high six with source p. In particular `Gate.short` proves accessibility
if all late donors are triples, pairs or nodes, allowing arbitrary
internal calls. The key fact is `narrow_back`. A failed narrow exit
needs an actual high six at c in the suffix. The appended part cannot
supply a bad such row by the image condition.

Two applications discharge the global safety assumptions.

* `move_four` proves operator accessibility when |H|=4, 3 maps to 4
  and 4 maps to any p>4 in K. From p onwards in K omit names strictly
  between 4 and p and high sixes of source 4 with head below 4.
  Only the source-4 donors in V must be narrow or nodes. A pair
  (3,4) can move to (4,p). Old pairs at 4 are allowed.
  `ranked_move_four` gives the single-continuation version.
* [ThreeJump.lean](../../../lean/LogicUnity/Lanes/AstraA8/ThreeJump.lean)
  proves `three_jump`. Append (3,c,d,p,n,n+1)/3 to **any ranked**
  history with the same two old suffix restrictions, provided the
  resulting pattern is Six. In a successful copy the only supported
  external name above 2 is 3, which goes to p. A high donor with
  source 3 must be a triple. The blocked case also ranks.
  `Example.over_return` takes run 2's `return0`, then limit 3 at 9,
  triple 3 at 10, pair (3,4) at 11, and (3,9,10,11,12,13)/3.
  The history is uncolorable. The last row copies just the limit and
  the child is literally a limit at 11. The proof covers all indices.

## Where the argument stops

The proposed shorter-interval branch of run 2 disappears in the
minimal pair failure. The return necessarily copies its own donor.
This does not contradict copyability. Its reference to c is at the
lower cut and is translated internally. The obstruction used for
a tied exit requires a missing name strictly below that cut. Also,
the next jump lies farther right, so its position alone cannot
supply a descending natural number. I found no infinite path.

I still conjecture rank existence at clean width six. The support of
the affine repeat confines every new parameter above c to one
translated continuation. This gives a possible source of descent,
but the return can read the entire older history as well. Neither
the general wide-to-wide case nor a limit or triple with an
unrestricted old gap is settled.

**Single next step.** In `Echo`, pull the interval from the next
jump source back through the block shift. Prove that its contribution
to the next active operator is bounded by a strict descendant of the
ranked source continuation in that link. The difficulty is the extra
copy of U from c onwards, absent on the source side. One must justify
reattaching that part before using the descendant bound. A proof for
two consecutive pair returns would test this proposal.

## Build and audit

From the repository root run

```sh
cd lean
lake build LogicUnity.Lanes.AstraA8.ThreeJump
```

The targeted build passed (3,621 jobs including dependencies). The
eight new files form one import chain. I also imported ThreeJump with
`lean --stdin` and printed the axioms of all 54 theorem declarations
in the eight files. All use only propext, Classical.choice and
Quot.sound or a subset. No sorry, admit, added axiom or native_decide.
No bounded searches were used. The control is kernel-checked. All
earlier lane files are unchanged.

## Exact Lean declarations

Copied from the eight modules, omitting proof terms. The common
namespace is LogicUnity.Lanes.AstraA8.Transform. The last control uses
the subnamespace Example. R abbreviates Row × ℕ.

### Operators.lean

```lean
def Link (o : Op) (V : Pat) (t : R) (W : Pat) (q : R) :=
  t∈V ∧ src t≤o.H.length ∧ ∃ B u,
    src u=src t ∧ hd u=hd t ∧ stamp u=stamp t ∧ OnRows o.S (B++[u]) ∧
    RawLiteralReach.Reaches (o.H++V) (o.H++B++[u]) ∧
    Valid (o.H++B++[u]) ∧ Clean (o.H++B++[u]) ∧ A (o.H++B++[u]) ∧
    W=o.out B ∧ q=mapRow o.f u ∧
    src q=o.f (src t) ∧ hd q=o.f (hd t) ∧
    Valid W ∧ Valid (W++[q]) ∧ Clean (W++[q]) ∧
    Below (o.out V) (W++[q]) ∧ A W

variable {o a : Op} {H K B V Z W P Q : Pat} {q t : R} {p : ℕ}

def copyOp (W : Pat) (q : R) : Op :=
  ⟨W.take (cutLo q-1), W, Dom q, act q, fun V=>V=spanRows W q⟩

def repOp (H B : Pat) (S : ℕ→Prop) (k : ℕ) : Op :=
  ⟨H, H++RawTransientClosure.copies (H.length+1) B k, S,
    sh (H.length+1) (B.length*k), fun V=>V=B⟩

inductive Part (W : Pat) (q : R) : Op → Prop
  | copy (h : 3≤hd q) : Part W q (copyOp W q)
  | rep {p i j k : ℕ} {S : ℕ→Prop} (lo : 3≤p) (eq : q=([0,1,2,p,i,j],3)) :
      Part W q (repOp (W.take (p-1)) (W.drop (p-1)) S k)

def Request (a o : Op) :=
  ∃ V t W q X, Test o V ∧ Link o V t W q ∧ Part W q a ∧
    StepR rawStep X (W++[q]) ∧ ∀ U, Test a U → a.out U <+: X

theorem test_exit {D : Pat→Prop} (cl : Closed D) (v : Test o V) (d : D (o.out V))
    (no : ¬A (o.out V)) :
    ∃ t W q, Link o V t W q ∧ D (W++[q]) ∧ ¬A (W++[q])

theorem copy_test (vw : Valid W) (v : Valid (W++[q])) (c : Clean (W++[q])) (a : A W)
    (h : 3≤hd q) (fit : Fits q (spanRows W q)) :
    Test (copyOp W q) (spanRows W q) ∧
    StepR rawStep ((copyOp W q).out (spanRows W q)) (W++[q])

def Blocks (H B : Pat) (k : ℕ) := H++RawTransientClosure.copies (H.length+1) B k

theorem rep_out {S : ℕ→Prop} {k : ℕ} :
    (repOp H B S k).out B = Blocks H B (k+1)

theorem rep_first : Blocks H B 1=H++B

theorem rep_test {S : ℕ→Prop} {k : ℕ} (b : base<+:H)
    (v : Valid (H++B)) (c : Clean (H++B)) (a : A (H++B))
    (s : OnRows S B) (sm : ∀ x,x≤2→S x) (hi : ∀ x,H.length<x→S x)
    (ak : A (Blocks H B k)) (w : Valid (Blocks H B (k+1))) :
    Test (repOp H B S k) B

theorem rep_split {S : ℕ→Prop} {k : ℕ} (b : base<+:H)
    (v : Valid (H++B)) (c : Clean (H++B)) (a : A (H++B))
    (s : OnRows S B) (sm : ∀ x,x≤2→S x) (hi : ∀ x,H.length<x→S x)
    (w : Valid (Blocks H B k)) (no : ¬A (Blocks H B k)) :
    ∃ j, 1≤j ∧ Test (repOp H B S j) B ∧ (repOp H B S j).out B <+: Blocks H B k ∧
      ¬A ((repOp H B S j).out B)

theorem limit_split {S : ℕ→Prop} {i j : ℕ} (lo : 3≤p)
    (vw : Valid W) (v : Valid (W++[([0,1,2,p,i,j],3)]))
    (c : Clean W) (a : A W) (no : ¬A (W++[([0,1,2,p,i,j],3)]))
    (s : OnRows S (W.drop (p-1))) (sm : ∀ x,x≤2→S x) (hi : ∀ x,p≤x→S x) :
    ∃ k X, 1≤k ∧ StepR rawStep X (W++[([0,1,2,p,i,j],3)]) ∧
      let o := repOp (W.take (p-1)) (W.drop (p-1)) S k
      Test o (W.drop (p-1)) ∧ o.out (W.drop (p-1)) <+: X ∧ ¬A (o.out (W.drop (p-1)))

theorem request_failure (v : Test o V) (no : ¬A (o.out V)) :
    ∃ a, Request a o ∧ ¬Red a

theorem reducible (acc : Acc Request o) : Red o

theorem below_rank (v : Valid P) (c : Clean P) (a : A P) (b : Below P Q) :
    Valid Q ∧ Clean Q ∧ A Q ∧ ReflTransGen (StepR rawStep) Q P

theorem request_bound (edge : Request a o) (red : Red o) :
    ∃ V, Test o V ∧ ∀ U, Test a U → TransGen (StepR rawStep) (a.out U) (o.out V)

theorem accessible (red : Red o) : Acc Request o

theorem red_iff : Red o ↔ Acc Request o
```

### Echo.lean

```lean
variable {W Z T V H B : Pat} {r q t y : R} {c p i : ℕ} {o : Op}

structure Failure (W : Pat) (q : R) : Prop where
  pre : Valid W
  six : Six (W++[q])
  start : A W
  fail : ¬A (W++[q])

theorem Failure.bad (f : Failure W q) : Bad Six (src q) (hd q)

theorem Failure.nice (f : Failure W q) : Nice q

theorem Failure.copy (f : Failure W q) (hi : 3≤hd q) :
    let a := copyOp W q
    Test a (spanRows W q) ∧ Six (a.out (spanRows W q)) ∧ ¬A (a.out (spanRows W q))

theorem failed_link (v : Test o V) (d : Six (o.out V)) (no : ¬A (o.out V)) :
    ∃ t W q, Link o V t W q ∧ Failure W q

theorem Link.data (l : Link o V t W q) :
    o.K<+:W ∧ src q=o.f (src t) ∧ hd q=o.f (hd t) ∧ q.1.length=t.1.length

theorem head_cut_short (u : RowAt i q) (e : hd q=cutLo q) : q.1.length=3

def band (c p x : ℕ) := x≤c ∨ p≤x

def repeatAt (W : Pat) (c p k : ℕ) :=
  repOp (W.take (p-1)) (W.drop (p-1)) (band c p) k

theorem repeat_pre {k : ℕ} (pos : 1≤k) : W<+:(repeatAt W c p k).K

theorem triple_output (v : Valid (W++[q])) (h : 3≤hd q) (e : hd q=cutLo q) :
    (copyOp W q).out (spanRows W q) = (repeatAt W c (cutLo q) 1).out (W.drop (cutLo q-1))

def Echo (W : Pat) (c p : ℕ) (y : R) (T : Pat) (r : R) :=
  ∃ k, 1≤k ∧ Test (repeatAt W c p k) (W.drop (p-1)) ∧
    Link (repeatAt W c p k) (W.drop (p-1)) y T r

theorem echo_of_failure (f : Failure W q) (lo : 3≤c) (cp : c<p)
    (clear : ClearAt c p W) (se : src q=p) (kind : hd q=p ∨ hd q<3) :
    ∃ y T r, Echo W c p y T r ∧ Failure T r

def Earlier (c : ℕ) := ∀ x,x<c→∀ b,¬Bad Six x b

theorem Failure.wide (f : Failure T r) (small : Earlier (src r)) :
    3≤hd r ∧ hd r<src r ∧ r.1.length=6

theorem Echo.data (v : Valid W) (lo : 3≤c) (cp : c<p) (bound : p≤W.length)
    (clear : ClearAt c p W) (e : Echo W c p y T r) :
    W<+:T ∧ y∈W.drop (p-1) ∧ src y≤c ∧ src r=src y ∧ hd r=hd y ∧
    r.1.length=y.1.length ∧ (∀ x∈r.1,c<x → W.length<x)

theorem Echo.reaches (v : Valid W) (lo : 3≤c) (cp : c<p) (bound : p≤W.length)
    (clear : ClearAt c p W) (e : Echo W c p y T r) (bad : Failure T r) (early : Earlier c) :
    src y=c ∧ src r=c ∧ hd r=hd y ∧ y.1.length=6 ∧ r.1.length=6 ∧
    3≤hd r ∧ hd r<c ∧ W.length<cutHi r ∧ W.drop (c-1)<+:spanRows T r ∧
    p≤fromEnd y.1 2 ∧ fromEnd y.1 2<cutHi r ∧ y∈spanRows T r
```

### PairLift.lean

```lean
variable {W Z T V H B : Pat} {r q t y : R} {c p i : ℕ} {o : Op}

def Tie (W : Pat) (q : R) (U : Pat) (u : R) :=
  ∃ t, Link (copyOp W q) (spanRows W q) t U u ∧ src t<cutLo q ∧
    act q (src t)=cutLo q ∧ src u=cutLo q ∧ (hd u=cutLo q ∨ hd u<3)

theorem pair_tie (f : Failure W q) (hc : 3≤hd q) (len : q.1.length=4)
    (early : Earlier (hd q)) :
    ∃ U u, Tie W q U u ∧ Failure U u ∧ W<+:U ∧ ClearAt (hd q) (cutLo q) U ∧
      ∀ y∈U.drop (cutLo q-1),src y=hd q → y∈W.drop (cutLo q-1)

def ReturnAt (Z : Pat) (c p : ℕ) (W : Pat) (q : R) (y : R) (T : Pat) (r : R) :=
  ∃ U u, Tie W q U u ∧ W<+:U ∧ ClearAt c p U ∧ Echo U c p y T r ∧ U<+:T ∧
    y∈Z.drop (p-1) ∧ src y=c ∧ src r=c ∧ hd r=hd y ∧ y.1.length=6 ∧ r.1.length=6 ∧
    3≤hd r ∧ hd r<c ∧ U.length<cutHi r ∧ U.drop (c-1)<+:spanRows T r ∧
    p≤fromEnd y.1 2 ∧ fromEnd y.1 2<cutHi r ∧ y∈spanRows T r

theorem pair_lift (f : Failure W q) (hc : 3≤c) (cp : c<p)
    (eq : hd q=c) (sr : src q=p) (len : q.1.length=4)
    (early : Earlier c) (old : ∀ y∈W.drop (p-1),src y=c → Bad Six c (hd y) → y∈Z.drop (p-1)) :
    ∃ y T r, ReturnAt Z c p W q y T r ∧ Failure T r

theorem pair_follow (v : Valid (Z++[r])) (hi : 3≤hd r)
    (early : Earlier (cutLo r))
    (small : ∀ b,cost (cutLo r) b<cost (cutLo r) (hd r)→¬Bad Six (cutLo r) b)
    (m : t∈spanRows Z r) (l : src t<cutLo r) (jump : cutLo r<act r (src t))
    (len : t.1.length=4) (head : act r (hd t)=cutLo r)
    (follow : Follow Six (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r)
      (src t) (hd t) (stamp t)) :
    let p := act r (src t)
    ∃ W q y T u, Link (copyOp Z r) (spanRows Z r) t W q ∧ Failure W q ∧
      ReturnAt Z (cutLo r) p W q y T u ∧ Failure T u ∧ hd r≤hd y
```

### Active.lean

```lean
variable {a o : Op} {W Z V : Pat} {t q : R}

def AtRow (a o : Op) (W : Pat) (q : R) :=
  ∃ V t X, Test o V ∧ Link o V t W q ∧ Part W q a ∧
    StepR rawStep X (W++[q]) ∧ ∀ U, Test a U → a.out U <+: X

def Active (o : Op) := ∃ a W q, AtRow a o W q ∧ o.H.length+1<src q

def JumpRequest (a o : Op) := TransGen Request a o ∧ Active a

theorem at_iff : Request a o ↔ ∃ W q, AtRow a o W q

theorem AtRow.info (edge : AtRow a o W q) :
    Valid (W++[q]) ∧ Part W q a

theorem edge_drop {b : Op} {Y : Pat} {r : R}
    (first : AtRow a o W q) (second : AtRow b a Y r) (quiet : ¬Active a) :
    src r<src q ∨ (src r=src q ∧ cost (src q) (hd r)<cost (src q) (hd q))

theorem between (ih : ∀ a, JumpRequest a o → Acc Request a) :
    ∀ p k b a W q, ReflTransGen Request b o → AtRow a b W q →
      src q=p → cost p (hd q)=k → Acc Request a

theorem jump_red (acc : Acc JumpRequest o) : Red o

theorem jump_iff : Red o ↔ Acc JumpRequest o

theorem active_wide (row : AtRow a o W q) (live : Active a) :
    3≤hd q ∧ 4<q.1.length ∧ a=copyOp W q
```

### Closure.lean

```lean
variable {a o : Op} {W Z V : Pat} {t q : R} {c p : ℕ}

def WideAt (c : ℕ) (y : R) := src y=c ∧ 3≤hd y ∧ hd y<c ∧ y.1.length=6

theorem narrow_back (f : Failure W q) (lo : 3≤c) (cp : c<p) (bound : p≤W.length)
    (early : Earlier c) (clear : ClearAt c p W) (eq : src q=p) (cap : hd q≤c ∨ hd q=p)
    (narrow : hd q<3 ∨ q.1.length≤4) :
    ∃ y∈W.drop (p-1), WideAt c y ∧ Bad Six c (hd y)

structure Gate (o : Op) (c p : ℕ) : Prop where
  base : 3≤c
  gap : c<p
  bound : p≤o.K.length
  early : Earlier c
  external : ∀ x, o.S x → x≤o.H.length → o.f x≤c ∨ o.f x=p
  cheap : ∀ x z, o.S x → o.S z → z≤x → o.f x=c → ¬Bad Six c (o.f z)
  clear : ClearAt c p o.K
  old : ∀ y∈o.K.drop (p-1), WideAt c y → ¬Bad Six c (hd y)
  width : ∀ V, Test o V → Width (o.out V)

theorem Gate.link (g : Gate o c p) (v : Test o V) (l : Link o V t W q) (bad : Failure W q) :
    src q=p ∧ 3≤hd q ∧ q.1.length=6

theorem Gate.close (g : Gate o c p)
    (wide : ∀ V t W q, Test o V → Link o V t W q → src q=p → 3≤hd q → q.1.length=6 →
      Acc JumpRequest (copyOp W q)) : Acc JumpRequest o

theorem Gate.short (g : Gate o c p)
    (short : ∀ V, Test o V → ∀ t∈V,src t≤o.H.length → o.f (src t)=p →
      hd t<3 ∨ t.1.length≤4) : Acc JumpRequest o

theorem earlier_four : Earlier 4

theorem cheap_four {b : ℕ} (low : b<3 ∨ b=4) : ¬Bad Six 4 b

theorem move_four (n : o.H.length=4) (f3 : o.f 3=4) (f4 : o.f 4=p)
    (gap : 4<p) (bound : p≤o.K.length)
    (clear : ClearAt 4 p o.K)
    (old : ∀ y∈o.K.drop (p-1), ¬WideAt 4 y)
    (width : ∀ V, Test o V → Width (o.out V))
    (short : ∀ V, Test o V → ∀ t∈V,src t=4 → hd t<3 ∨ t.1.length≤4) :
    Acc JumpRequest o

theorem ranked_move_four {H K : Pat} {f : ℕ→ℕ} {S : ℕ→Prop}
    (n : H.length=4) (F : Ren H.length K.length S f) (f3 : f 3=4) (f4 : f 4=p)
    (gap : 4<p) (bound : p≤K.length) (clear : ClearAt 4 p K)
    (old : ∀ y∈K.drop (p-1), ¬WideAt 4 y) (bh : base<+:H) (vk : Valid K) (ak : Ranked K)
    (v : Valid (H++V)) (c : Clean (H++V)) (a : Ranked (H++V)) (s : OnRows S V)
    (short : ∀ t∈V,src t=4 → hd t<3 ∨ t.1.length≤4)
    (d : Six (K++V.map (mapRow f))) : Ranked (K++V.map (mapRow f))
```

### Next.lean

```lean
variable {W Z T V H B : Pat} {r q t y : R} {c p i : ℕ}

theorem past (u : RowAt i r) {x : ℕ} (d : Dom r x) (jump : cutLo r<act r x) :
    cutHi r≤act r x

theorem stopped_any {Qrow : R} (v : Valid (W++[r])) (h : 3≤hd r)
    (vw : Valid W) (m : t∈spanRows W r) (l : src t<cutLo r)
    (same : act r (src t)=cutLo r)
    (s : OnRows (Dom r) (B++[Qrow]))
    (w : Valid (W++B.map (mapRow (act r))++[mapRow (act r) Qrow]))
    (eq : cutLo (mapRow (act r) Qrow)=cutLo r)
    (ok : Fits (mapRow (act r) Qrow)
      (spanRows (W++B.map (mapRow (act r))) (mapRow (act r) Qrow))) :
    hd (mapRow (act r) Qrow)=cutLo r

def Beyond (Z : Pat) (r : R) :=
  ∃ t W q, Link (copyOp Z r) (spanRows Z r) t W q ∧
    cutHi r≤src q ∧ Failure W q

theorem Failure.beyond (f : Failure Z r) (early : Earlier (src r)) :
    Beyond Z r
```

### Residual.lean

```lean
variable {W Z T V H B : Pat} {r q t y : R} {c p i : ℕ}

def PairChain (Z : Pat) (r t : R) :=
  let p := act r (src t)
  ∃ W q y T u, Link (copyOp Z r) (spanRows Z r) t W q ∧ Failure W q ∧
    ReturnAt Z (cutLo r) p W q y T u ∧ Failure T u ∧ hd r≤hd y ∧
    W.length<cutHi u ∧ Beyond T u

def LinkedGap (Z : Pat) (r : R) :=
  SixGap Z r ∧
  ∀ t∈spanRows Z r, src t<cutLo r → cutLo r<act r (src t) →
    t.1.length=4 → act r (hd t)=cutLo r →
    Follow Six (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r)
      (src t) (hd t) (stamp t) → PairChain Z r t

theorem linked (f : Failure Z r) (early : Earlier (src r))
    (small : ∀ b,cost (src r) b<cost (src r) (hd r)→¬Bad Six (src r) b) :
    LinkedGap Z r

theorem linked_iff :
    (∀ P, Six P → Ranked P) ↔
      ∀ Z r, Six (Z++[r]) → 3≤hd r → Raw.case (Z++[r])=.M →
        LinkedGap Z r → Ranked Z → Ranked (Z++[r])

def Ready (Z : Pat) (r : R) :=
  r.1.length=6 ∧ ∃ t∈spanRows Z r, src t<cutLo r ∧ cutLo r<act r (src t) ∧
    let p := act r (src t)
    (t.1.length=6 ∧ 3≤hd t ∧ OldBand Z r t ∨
      ∃ y∈Z.drop (p-1),cutLo r≤src y ∧ src y<p) ∧
    (t.1.length=4 → act r (hd t)=cutLo r ∧ ClearAt (cutLo r) p Z ∧
      ∃ W q y T u, Link (copyOp Z r) (spanRows Z r) t W q ∧
        ReturnAt Z (cutLo r) p W q y T u ∧ hd r≤hd y ∧ W.length<cutHi u ∧
        ∃ z Y w, Link (copyOp T u) (spanRows T u) z Y w ∧ cutHi u≤src w)

theorem LinkedGap.ready (g : LinkedGap Z r) : Ready Z r

theorem operator_iff :
    (∀ P, Six P → Ranked P) ↔
      ∀ Z r, Six (Z++[r]) → 3≤hd r → Raw.case (Z++[r])=.M →
        Ready Z r → Ranked Z → Acc JumpRequest (copyOp Z r)
```

### ThreeJump.lean

```lean
variable {Z : Pat} {r : R} {c d p n : ℕ}

theorem three_external (a : 3<c) (b : c<d) (e : d<p) (h : p<n)
    (eq : r=([3,c,d,p,n,n+1],3)) {x : ℕ} (s : Dom r x) (l : x<c) :
    x≤3 ∧ (act r x≤2 ∨ act r x=p)

theorem three_jump (eq : r=([3,c,d,p,n,n+1],3)) (s : Six (Z++[r])) (a : Ranked Z)
    (clear : ClearAt 4 p Z) (old : ∀ y∈Z.drop (p-1), ¬WideAt 4 y) :
    Ranked (Z++[r])

namespace Example

theorem low_append {Z : Pat} {q : R} (v : Valid Z) (a : Ranked Z) (s : Six (Z++[q]))
    (lo : src q≤4) (short : hd q<3 ∨ q.1.length≤4) : Ranked (Z++[q])

def X := return0++[nodeRow 3 9]

def Y := X++[([3,10,11],1)]

def Z := Y++[([3,4,11,12],1)]

def start := Z++[([3,9,10,11,12,13],3)]

def moved := Z++[nodeRow 11 12]

theorem over_return :
    Six start ∧ ¬Colored Z ∧ Ranked start ∧ rawStep start 0=some moved ∧
      Raw.case moved=.limit
```
