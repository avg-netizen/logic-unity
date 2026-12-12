# I1-wide, fourth run

**Clean width six and FourTest remain open.** The new result on width six
is strict descent for the transported contribution to a later active
copy and an exact reduction to two kinds of requests. The joint result
is one operator relation with an actual handover back to the saved-frame
interpreter after a change of history. The final combined statement
is in [Higher.lean](../../../lean/LogicUnity/Lanes/AstraA8/Higher.lean).

```lean
theorem combined :
    (Transform.FrontsFor (fun a=>Paid (cleanProgram a)) ∧ TestsAtExit) ↔
    (LateClosure Six ∧ FourTest)
```

Here `Paid p` asks for accessibility under `Joint.Request` of every
implementation producing precisely the eligible outputs of p. Each
side on the left is a family of accessibility goals. This gives a
sufficient condition for rank existence for all Six and for Qi's
p_BO, and an equivalence for the two indicated closure tests.
It gives no ordinal notation or unconditional rank for p_BO.

## 1. What descends across two pair returns

Use one-based addresses. Write A for raw accessibility. Throughout
the failure argument c is a least failing source, expressed by
`Earlier c` together with a failure at c. A failure has a ranked
prefix. None of the conditional failure arguments asserts that such a
pattern exists.

### Reattaching the old interval

An insertion at p retains the prefix through p−1 and shifts the old
suffix by d, fixing references below p. `Flex p T` says that for **every**
such insertion, Six of the result and A of the prefix through p+d−1
suffice for A of the whole result. The inserted part can contain
arbitrarily many rows. Flex is a semantic condition.

The new lemma `peak` in [Insert.lean](../../../lean/LogicUnity/Lanes/AstraA8/Insert.lean)
takes a failed attachment over a flexible prefix. It gives a failed
link after some insertion whose **entire prefix before the failing
terminal** is flexible at p+d. The proof minimizes the ranked source
H ++ B under strict raw reach among failures allowing all insertions.
`terminal` specializes the internal cases of the filed `attach_exact`
argument to one step. Internal M and limit calls mirror on the source,
and deletion is covered by the strict complete-prefix lemma. Thus the
minimal failure ends at the actual external terminal t of B = C ++ [t].
The Mark invariant retains a row of the original input with the same
source, head and stamp (length, step and entries through the source).

For a further insertion of e rows in the linked prefix, split at
|K|+e. The first piece is ranked by composing insertions and applying
the initial Flex hypothesis. The rest is precisely the new translation
of C. A failure here contradicts minimality since H ++ C is a strict
raw descendant of H ++ B. This is the extra accessibility induction
needed to keep the additional rows from c onwards.

`Flex.block` handles all repetition counts over a ranked partial repeat.
`Flex.simple` rules out a triple or limit failure there. For the pair
(c,p), a tied failure requires an old occurrence of c. After shifting,
that occurrence is still present in the old suffix. A further high
exit at the shifted p with smaller head would reach the occurrence
and omit c from its list of allowed names. This contradicts fitting.
The remaining simple exits were just discharged. This proves
`Flex.pair` under Earlier c.

### The pullback and its scope

A `Slide c o` fixes names through c and admits no supported external
name above c. A `Slip c X` is a failed Six output of such a test on
the ranked source X. A failed link of a slide has source c and upper
cut strictly past |K|. Write its target prefix as T = K ++ f(B),
its source continuation as X ++ [u] with X = H ++ B, and its terminal
as r = f(u). For p past K put j = p − (|K| − |H|). Then

```text
T.drop (p−1) = map f (X.drop (j−1)).
```

If T from p onwards uses only names at most c or at least p, a further
insertion acts on the pulled-back interval by the sum of the two shifts.
Thus failure of Flex gives a Slip on X. `pull` shows X strictly below
both X ++ [u] and the original test input H ++ V by literal raw paths.
The continuation X ++ [u] is ranked and reached from H ++ V.

In `Echo.second` the original test input is U. A second failing pair
forces exactly the clearance needed for this calculation.
There is a dichotomy. Either the strict Slip is obtained, or a shifted
high six-entry exit survives with an original high six supplier
(`WidePeak`). The latter comes from `Failure.at_flex`. A tie at c
would reach its original supplier in the preserved interval and miss
the moved name. Pair, triple and limit exits are already excluded.
`NarrowAt` only checks potential six-entry suppliers that jump to p
in the actual span of T. Under that condition `consecutive` gives both
the second ReturnAt and the strict descent from the first Echo link.
`Flex.narrow` gives accessibility of the copy itself under its stated
hypotheses. These are universal implications for consecutive returns.

The connection to the next **active** operator is explicit in
[Contribution.lean](../../../lean/LogicUnity/Lanes/AstraA8/Contribution.lean).
Apply `Slip.active` to the descended X. It exhibits a slide o on X,
a JumpRequest from o to a failing active copy at source c, and the split

```lean
spanRows T r=o.K.drop (c-1)++C.map (mapRow o.f)
```

with A of o.H ++ C and strict raw descent of o.H ++ C from X. Here
T,r refer to the newly extracted copy. The first summand is all of
the retained interval. The strict comparison applies to the source
of the second summand. I cannot bound the whole expanded output by
the old ranked continuation. The new slide witnesses a failed
reattachment and need not be the literal second repeat selected by a
particular raw trace. The induction uses existence of such a failure.

### Exact remaining tests

`no_slip` iterates this argument by accessibility of the source under
`Residue`. `residue_iff` is the initial equivalence. The sharper
[Fronts.lean](../../../lean/LogicUnity/Lanes/AstraA8/Fronts.lean)
proves `fronts_iff`. It suffices and is necessary to pay these two
families in `FrontsFor` by Acc JumpRequest.

1. A reference to (c,p) occurs in the old suffix from p. Pay only
   a requested operator at a linked exit of source p which is a triple
   or a limit, with Six on all test outputs. For a high nonsimple exit
   the head is at most c and the upper cut passes the whole old prefix.
   The offending reference would have to be in the terminal, contrary
   to the image gap. Thus the operator here copies the triple span or
   attaches a block of a limit repeat.
2. The old suffix is clear. Pay the copy at a shifted high six-entry
   terminal q after insertion. Its source is p+d, head at most c,
   upper cut past K, and its whole prefix W is clear of (c,p+d)
   from p+d onwards and flexible there. The supplier has a matching
   stamp in the original span. The source test after insertion is
   reached from the original test. The hypotheses include positive
   accessibility assumptions and a syntactic negation of clearance
   in the first clause. Neither clause assumes a failure.

The unrestricted argument failed in two places. For an intermediate
name j₀ between c and j, the first shift may move j₀ while a single
shift starting at j would fix it. The pullback identity on rows still
holds, but the new slide with the required support has not been
justified. Also, knowing that one failed link used a pair does not
control which terminal survives minimization after insertion. The
original stamp is what permits the NarrowAt criterion.

## 2. One relation, including history changes

I used the completion lane's [third report](../I1-completion/REPORT-3.md)
and its concurrent [fourth report](../I1-completion/REPORT-4.md).
The saved-frame calculus, its branch simulations, the boundary and
spill characterizations, and the tower and stack reductions are
AstraA7 results. In particular I use its strengthened Entry with
Closed on the argument, and its `four_state`, `singleton`, `resume`,
`open_root`, `Tower.residual`, `Tower.four_donor`, `Tower.Stack.load`,
`stack_iff` and `four_return`. The new A8 modules supply the operator
relation, its instances and bounds, and an alternative flat argument
for the spill.

A program uses AstraA7's typed Tests and Red. An eligible index has
a ranked input. Its output may read arbitrary history and must be
valid. A Job specifies the programs it asks for, a proof of coverage
and a strict bound on **all** eligible outputs of each request under
**one** eligible parent output, conditional on parent reducibility.
A request can be answered by any Job producing the same set of
eligible outputs. Indices, inputs and the interpretation can change.
`literal` always supplies one implementation. `test_exit` follows from
coverage. `request_bound` transports the single bound across the change
of interpretation. Induction in the two directions gives `acc_iff`.
This interface requires concrete proofs of coverage and the bound
for a new interpreter. Validity of a history transformation alone
would give neither.

`attachment` uses run 3's requests, with `attachment_iff` linking them
to JumpRequest. For any closed D the theorem `shared` identifies
Copies D and accessibility of boundaryJob together with LateClosure D
and FourTest. `bo_of_acc` gives the application to Named.bo.

For an OK frame, the ranked input is the pair encoding of four
padding roots followed by the argument. `control_rank` derives the
relative address bounds from validity and legality. `translated_root`
and `render` send the root in slot 6 to
(h,b,b+1,b+2,b+3)/2 at the reserved frame position. This translation
changes 0,1,2 and is specific to that position. It cannot serve as a
clean Ren for an arbitrary suffix. `saved_exit` uses Acc Next to
extract a failing empty-argument frame and a failing opening index,
with strict descent of **every** opening from the initial code.
There is no rank premise on the saved history.

The checked chain in `Reentry.four_requests` is

```text
boundaryJob
  → interpret (ResumeAt firstSingleton)
  → Donors.evaluate (viewSpill ...)
  → Reentry.unwind ...
  → interpret (ResumeAt (restored y))
```

Arrows go from parent to requested implementation. The first handover
resumes the singleton key B(3,4) at every index. The second goes
through the singleton L(4) and a bare root to all spills for one
choice m. The third reads a whole family of terminal donor tapes
under one spill trial at k. The fourth uses the stack reduction on a
changed history. `decode` recovers an OK singleton at every stack exit.
The stack route can be empty, so passing the singleton directly would
lose strictness. `unwind` takes the resume branch first. Every resumed
output is then strictly below the same starting stack tape, even in
the empty-route case. `Again` asks for accessibility at these
restored families. It does not require the changed singleton to be
an original First. The equivalence `again_iff` and then `sharp` follow.

The completion lane's final [NextLevel.lean](../../../lean/LogicUnity/Lanes/AstraA7/NextLevel.lean)
takes a further step. A8's `Reentry.Again` is the accessibility goal
on resumed singleton families. A7's `Tower.Again z` selects a new
singleton pointer z after processing such a resumption. Its
`hierarchy` theorem shows that from every original boundary there is
a choice whose next donor excludes levels zero and one at the
designated address. A7 proves `four_higher` for exits of this next
tower. In A8, `Higher.six_requests` extends the displayed chain by
two more requests, first to `Donors.evaluate` with the new view,
then to **any** implementation of that higher exit family. Every
eligible output descends strictly from the same spill at z,m,k.
`Higher.exact_test` and `Higher.combined` use these families. No
bound from the first donor on the width or nesting of the higher
donor is assumed.

There is also a second implementation for the spill program.
`Flat.Stage` allows an absolute L/B word over history U with leading
L(h), h > 3, and all names equal to h or at least b = |U|+1.
`Flat.double_stage` covers the two triples of `outside` under validity,
stability and the address conditions. `Flat.accepts_escape` includes
the later `next_escape` on every Second. Internal limit and face
branches decrease the ordinary pair word padded with b−3 roots.
A failing word must reach a final L(h). Its raw children copy all
the way back through the nonempty old U interval starting at h.
`Flat.across_iff` is an alternative exact test on those children.
ExitAt allows any matching reachable stage, which suffices in both
directions. The tower and stack implementation processes more of
that remaining history.

## Status and next step

Neither the two families in FrontsFor nor the higher exit families in
TestsAtExit have been proved accessible in general. In particular, the
same interpreter can occur again with a changed saved frame. There
is no induction yet on that series of histories. No conclusion about
general I-1 follows.

My conjecture is that the shifted high six case admits a further
descent using the old supplier stamp. The evidence is the forced
reach past K, clearance on all of W and survival of the stamp through
the extra insertion. My **single next step** would be to apply peak
inside that high six copy at p+d and track the images of the one or
two external names through the next link. The goal is to prove that
a surviving jump either pulls back to a strict source descendant or
requires a strictly smaller external supplier, while retaining Flex
for the intervening prefix. Current Flex alone only controls
insertions fixing all earlier names.

## Build and audit

From `lean/` the targeted command was

```sh
lake build LogicUnity.Lanes.AstraA8.Higher
```

It passed, including all 19 new modules. I also ran Lean on standard
input importing Higher with a fully qualified `#print axioms` for
every new theorem, definition and structure. All 156 declarations
passed, including 98 theorems. Fifteen needed no axioms and the
others used subsets of propext, Classical.choice and Quot.sound.
The new files contain no sorry, admit, native_decide or added axiom.
No bounded search or trace evidence was used. No exploratory files
are needed. Only new files in I1-wide and AstraA8 were written.

## Exact statements

The following are copied headers in file order, with the local
parameters and definitions. Proof terms are omitted, including Job
coverage and bound fields and the proof fields of viewSpill and Higher.view. The links
give the complete Lean sources and open namespaces.

### [Terminal.lean](../../../lean/LogicUnity/Lanes/AstraA8/Terminal.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

theorem terminal {S : ℕ→Prop} {f : ℕ→ℕ} {E : ℕ→ℕ→Stamp→Prop}
    (F : Ren H.length K.length S f) (bh : base<+:H) (bk : base<+:K) (ak : A K)
    (v : Valid (H++V)) (c : Clean (H++V)) (ac : A (H++V)) (mark : Mark H.length S E V)
    (d : Six (K++V.map (mapRow f))) (no : ¬A (K++V.map (mapRow f)))
    (ih : ∀ U, TransGen (StepR rawStep) (H++U) (H++V) → Valid (H++U) →
      Clean (H++U) → Mark H.length S E U → Six (K++U.map (mapRow f)) →
      A (K++U.map (mapRow f))) :
    ∃ B t, V=B++[t] ∧ src t≤H.length ∧ A (K++B.map (mapRow f))

def Origin (V : Pat) (t : R) := ∃ y∈V, src y=src t ∧ hd y=hd t ∧ stamp y=stamp t

theorem direct {E : ℕ→ℕ→Stamp→Prop} (a : Test o V) (s : Six (o.out V))
    (bad : ¬A (o.out V)) (m : Mark o.H.length o.S E V)
    (ih : ∀ U, TransGen (StepR rawStep) (o.H++U) (o.H++V) → Valid (o.H++U) →
      Clean (o.H++U) → Mark o.H.length o.S E U → Six (o.out U) → A (o.out U)) :
    ∃ B t, V=B++[t] ∧ Link o V t (o.out B) (mapRow o.f t) ∧
      Failure (o.out B) (mapRow o.f t)

end LogicUnity.Lanes.AstraA8.Transform
```

### [Insert.lean](../../../lean/LogicUnity/Lanes/AstraA8/Insert.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

structure Insert (p : ℕ) (T : Pat) (d : ℕ) (K : Pat) : Prop where
  pre : T.take (p-1) <+: K
  len : K.length=T.length+d
  tailEq : K.drop (p+d-1)=(T.drop (p-1)).map (mapRow (sh p d))

def Flex (p : ℕ) (T : Pat) :=
  ∀ d K, Insert p T d K → Six K → A (K.take (p+d-1)) → A K

theorem Insert.zero (p : ℕ) (T : Pat) : Insert p T 0 T

theorem Insert.trans (a : Insert p T d K) (b : Insert (p+d) K e P)
    (pos : 3≤p) (le : p≤T.length) : Insert p T (d+e) P

theorem Flex.lift (a : Flex p T) (b : Insert p T d K) (pos : 3≤p) (le : p≤T.length) :
    Flex (p+d) K

theorem Link.strict (v : Test o V) (l : Link o V t W q) :
    ∃ B, W=o.out B ∧ OnRows o.S B ∧ Valid (o.H++B) ∧ Clean (o.H++B) ∧
      TransGen (StepR rawStep) (o.H++B) (o.H++V) ∧
      ∃ u, q=mapRow o.f u ∧ A (o.H++B++[u]) ∧
        RawLiteralReach.Reaches (o.H++V) (o.H++B++[u]) ∧
        TransGen (StepR rawStep) (o.H++B) (o.H++B++[u])

def relocate (o : Op) (p d : ℕ) (K : Pat) : Op :=
  ⟨o.H,K,o.S,sh p d ∘ o.f,fun _=>True⟩

theorem relocate_test (v : Test o V) (pos : 3≤p) (le : p≤o.K.length)
    (ins : Insert p o.K d K) (sk : Six K) (ak : A K)
    (s : OnRows o.S B) (x : Valid (o.H++B)) (g : Clean (o.H++B)) (a : A (o.H++B))
    (out : Six ((relocate o p d K).out B)) : Test (relocate o p d K) B

theorem peak (v : Test o V) (s : Six (o.out V)) (bad : ¬A (o.out V))
    (pos : 3≤p) (le : p≤o.K.length) (flex : Flex p o.K) :
    ∃ d K B t W q, Insert p o.K d K ∧ Test (relocate o p d K) B ∧
      RawLiteralReach.Reaches (o.H++V) (o.H++B) ∧
      Link (relocate o p d K) B t W q ∧ Failure W q ∧ Origin V t ∧ Flex (p+d) W

end LogicUnity.Lanes.AstraA8.Transform
```

### [Flexible.lean](../../../lean/LogicUnity/Lanes/AstraA8/Flexible.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

theorem Flex.block (g : Flex p W) (lo : 3≤p) (le : p≤W.length)
    {S : ℕ→Prop} {k : ℕ} (v : Test (repOp (W.take (p-1)) (W.drop (p-1)) S k) (W.drop (p-1)))
    (s : Six ((repOp (W.take (p-1)) (W.drop (p-1)) S k).out (W.drop (p-1)))) :
    A ((repOp (W.take (p-1)) (W.drop (p-1)) S k).out (W.drop (p-1)))

theorem Flex.simple (g : Flex p W) (lo : 3≤p) (eq : src q=p)
    (kind : hd q=p ∨ hd q<3) (f : Failure W q) : False

theorem Failure.blocked (f : Failure W q) (hi : 3≤hd q) {x : ℕ}
    (m : t∈W.drop (cutLo q-1)) (u : fromEnd t.1 2<cutHi q) (mx : x∈t.1)
    (l : hd q≤x) (b : x<cutLo q) (miss : x∉q.1) : False

theorem Link.image (l : Link o V t W q) {x : ℕ} (m : x∈q.1) :
    ∃ z, o.S z ∧ o.f z=x

theorem Flex.pair (g : Flex p W) (lo : 3≤c) (lt : c<p) (early : Earlier c)
    (eq : src q=p) (head : hd q=c) (len : q.1.length=4) (f : Failure W q) : False

end LogicUnity.Lanes.AstraA8.Transform
```

### [Second.lean](../../../lean/LogicUnity/Lanes/AstraA8/Second.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

def Supplier (T : Pat) (r : R) (p : ℕ) (t : R) :=
  Origin (spanRows T r) t ∧ 3≤hd t ∧ t.1.length=6 ∧ src t<cutLo r ∧ act r (src t)=p

def WidePeak (T : Pat) (r : R) (p : ℕ) :=
  ∃ d K B t W q, Insert p T d K ∧
    let o := relocate (copyOp T r) p d K
    Test o B ∧ RawLiteralReach.Reaches ((copyOp T r).H++spanRows T r) (o.H++B) ∧
    Link o B t W q ∧ src q=p+d ∧ 3≤hd q ∧ q.1.length=6 ∧ Supplier T r p t ∧ Flex (p+d) W ∧
    Failure W q

theorem Failure.at_flex (f : Failure T r) (early : Earlier (src r))
    (late : OnlyLate r p) (l : cutHi r≤p) (le : p≤T.length)
    (g : Flex p T) : WidePeak T r p

end LogicUnity.Lanes.AstraA8.Transform
```

### [Pull.lean](../../../lean/LogicUnity/Lanes/AstraA8/Pull.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

def Slide (c : ℕ) (o : Op) :=
  c≤o.H.length ∧ (∀ x,o.S x → x≤o.H.length → x≤c) ∧ ∀ x,x≤c → o.f x=x

def Slip (c : ℕ) (X : Pat) :=
  ∃ o V, Slide c o ∧ Test o V ∧ X=o.H++V ∧ Six (o.out V) ∧ ¬A (o.out V)

theorem slip_of_tail (lo : 3≤c) (lt : c<p) (le : p≤H.length+1)
    (v : Valid (H++B)) (g : Clean (H++B)) (a : A (H++B))
    (s : OnRows (band c (H.length+1)) B) (len : H.length≤K.length)
    (ak : A K) (out : Six (K++B.map (mapRow (sh (H.length+1) (K.length-H.length)))))
    (no : ¬A (K++B.map (mapRow (sh (H.length+1) (K.length-H.length))))) :
    Slip c (H++B)

theorem slip_of_rigid (lo : 3≤c) (lt : c<p) (le : p≤T.length)
    (x : Valid T) (g : Clean T) (a : A T) (s : ClearAt c p T) (n : ¬Flex p T) :
    Slip c T

theorem pull (lo : 3≤c) (sl : Slide c o) (v : Test o V) (l : Link o V t T r)
    (lt : o.K.length<p) (le : p≤T.length) (cl : ClearAt c p T) (n : ¬Flex p T) :
    ∃ X, TransGen (StepR rawStep) X (o.H++V) ∧ Slip c X ∧
      T.drop (p-1)=(X.drop (p-(o.K.length-o.H.length)-1)).map (mapRow o.f) ∧
      ∃ u, r=mapRow o.f u ∧ A (X++[u]) ∧ RawLiteralReach.Reaches (o.H++V) (X++[u]) ∧
        TransGen (StepR rawStep) X (X++[u])

end LogicUnity.Lanes.AstraA8.Transform
```

### [Descent.lean](../../../lean/LogicUnity/Lanes/AstraA8/Descent.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

theorem Failure.jump (f : Failure T r) (early : Earlier (src r)) :
    ∃ p, OnlyLate r p ∧ cutHi r≤p ∧ p≤T.length ∧
      ∃ t W q, Link (copyOp T r) (spanRows T r) t W q ∧ src q=p ∧ Failure W q

theorem Slide.next (s : Slide c o) (v : Test o V) (l : Link o V t T r)
    (f : Failure T r) (early : Earlier c) :
    src r=c ∧ o.K.length<cutHi r

theorem Echo.second {U : Pat} {y z : R} {a : ℕ}
    (e : Echo U c a y T r) (lo : 3≤c) (ca : c<a) (bound : a≤U.length)
    (f : Failure T r) (early : Earlier c)
    (l : Link (copyOp T r) (spanRows T r) z W q) (g : Failure W q)
    (eq : src q=p) (head : hd q=c) (len : q.1.length=4) (cp : c<p) :
    WidePeak T r p ∨ ∃ X, TransGen (StepR rawStep) X U ∧ Slip c X ∧
      ∃ j h u, T.drop (p-1)=(X.drop (j-1)).map (mapRow h) ∧ r=mapRow h u ∧
        A (X++[u]) ∧ RawLiteralReach.Reaches U (X++[u]) ∧
        TransGen (StepR rawStep) X (X++[u])

def Residue : Prop :=
  (∀ T r p t W q, Six (T++[r]) → A T → r.1.length=6 → 3≤hd r →
    OnlyLate r p → cutHi r≤p → p≤T.length →
    Link (copyOp T r) (spanRows T r) t W q → src q=p →
    ¬ClearAt (src r) p T → Acc JumpRequest (copyOp T r)) ∧
  (∀ T r p d K B t W q, Six (T++[r]) → A T → r.1.length=6 → 3≤hd r →
    OnlyLate r p → cutHi r≤p → p≤T.length → ClearAt (src r) p T → Insert p T d K →
    let o := relocate (copyOp T r) p d K
    Test o B → RawLiteralReach.Reaches (o.H++spanRows T r) (o.H++B) →
    Link o B t W q → src q=p+d → 3≤hd q → q.1.length=6 → Supplier T r p t → Flex (p+d) W →
    Six (W++[q]) → Acc JumpRequest (copyOp W q))

theorem Failure.rigid (f : Failure T r) (early : Earlier (src r)) (hyp : Residue) :
    ∃ p, cutHi r≤p ∧ p≤T.length ∧ ClearAt (src r) p T ∧ ¬Flex p T

theorem no_slip (hyp : Residue) (lo : 3≤c) (early : Earlier c) (a : A P) : ¬Slip c P

theorem residue_iff : (∀ P, Six P → Ranked P) ↔ Residue

end LogicUnity.Lanes.AstraA8.Transform
```

### [Consecutive.lean](../../../lean/LogicUnity/Lanes/AstraA8/Consecutive.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

def NarrowAt (T : Pat) (r : R) (p : ℕ) :=
  ∀ t∈spanRows T r, src t<cutLo r → act r (src t)=p → 3≤hd t → t.1.length≠6

theorem NarrowAt.stop (short : NarrowAt T r p) : ¬WidePeak T r p

theorem Flex.narrow (s : Six (T++[r])) (hi : 3≤hd r) (early : Earlier (src r))
    (one : OnlyLate r p) (l : cutHi r≤p) (le : p≤T.length)
    (g : Flex p T) (short : NarrowAt T r p) : Acc JumpRequest (copyOp T r)

theorem consecutive {Z Y : Pat} {z y w : R} {a : ℕ}
    (first : ReturnAt Z c a Y w y T r) (lo : 3≤c) (ca : c<a)
    (f : Failure T r) (early : Earlier c)
    (l : Link (copyOp T r) (spanRows T r) z W q) (g : Failure W q)
    (eq : src q=p) (head : hd q=c) (len : q.1.length=4) (cp : c<p)
    (short : NarrowAt T r p) :
    (∃ y' T' r', ReturnAt W c p W q y' T' r' ∧ Failure T' r') ∧
    ∃ U X j h u, Echo U c a y T r ∧ T.drop (p-1)=(X.drop (j-1)).map (mapRow h) ∧
      r=mapRow h u ∧ A (X++[u]) ∧ RawLiteralReach.Reaches U (X++[u]) ∧
      TransGen (StepR rawStep) X (X++[u]) ∧ TransGen (StepR rawStep) X U ∧ Slip c X

end LogicUnity.Lanes.AstraA8.Transform
```

### [Contribution.lean](../../../lean/LogicUnity/Lanes/AstraA8/Contribution.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

theorem Failure.edge (v : Test o V) (l : Link o V t T r) (f : Failure T r) :
    ∃ a, AtRow a o T r ∧ ¬Red a ∧ (∀ U, Test a U → Six (a.out U))

theorem Failure.active (f : Failure T r) (early : Earlier (src r)) :
    Active (copyOp T r)

theorem Slip.active (bad : Slip c P) (early : Earlier c) :
    ∃ o V T r C, Slide c o ∧ Test o V ∧ P=o.H++V ∧ Failure T r ∧
      JumpRequest (copyOp T r) o ∧ src r=c ∧ o.K.length<cutHi r ∧
      spanRows T r=o.K.drop (c-1)++C.map (mapRow o.f) ∧
      A (o.H++C) ∧ TransGen (StepR rawStep) (o.H++C) P

end LogicUnity.Lanes.AstraA8.Transform
```

### [Fronts.lean](../../../lean/LogicUnity/Lanes/AstraA8/Fronts.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Transform
variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

theorem exit_gap (u : RowAt (T.length+1) r) (hi : 3≤hd r) (one : OnlyLate r p)
    (b : cutHi r≤p) (le : p≤T.length) (len : K.length=T.length+d)
    (im : ∀ x∈q.1, ∃ z, Dom r z ∧ sh p d (act r z)=x) :
    ∀ x∈q.1, x≤cutLo r ∨ x=p+d ∨ K.length<x

theorem Failure.clean_gap (f : Failure W q) (pre : K<+:W) (eq : src q=p)
    (cp : c<p) (le : p≤K.length) (gap : ∀ x∈q.1,x≤c ∨ x=p ∨ K.length<x)
    (h : 3≤hd q) (ne : hd q≠p) :
    hd q≤c ∧ K.length<cutHi q ∧ ClearAt c p K

def FrontsFor (pay : Op → Prop) : Prop :=
  (∀ T r p a W q, Six (T++[r]) → A T → r.1.length=6 → 3≤hd r →
    OnlyLate r p → cutHi r≤p → p≤T.length → ¬ClearAt (src r) p T →
    AtRow a (copyOp T r) W q → src q=p → (hd q=p ∨ hd q<3) →
    (∀ V, Test a V → Six (a.out V)) → pay a) ∧
  (∀ T r p d K B t W q, Six (T++[r]) → A T → r.1.length=6 → 3≤hd r →
    OnlyLate r p → cutHi r≤p → p≤T.length → ClearAt (src r) p T → Insert p T d K →
    let o := relocate (copyOp T r) p d K
    Test o B → RawLiteralReach.Reaches (o.H++spanRows T r) (o.H++B) →
    Link o B t W q → src q=p+d → 3≤hd q → q.1.length=6 → Supplier T r p t → Flex (p+d) W →
    Six (W++[q]) → hd q≤src r → K.length<cutHi q → ClearAt (src r) (p+d) W →
    pay (copyOp W q))

def Fronts := FrontsFor (Acc JumpRequest)

theorem Fronts.rigid (hyp : Fronts) (f : Failure T r) (early : Earlier (src r)) :
    ∃ p, cutHi r≤p ∧ p≤T.length ∧ ClearAt (src r) p T ∧ ¬Flex p T

theorem fronts_iff : (∀ P, Six P → Ranked P) ↔ Fronts

end LogicUnity.Lanes.AstraA8.Transform
```

### [Joint.lean](../../../lean/LogicUnity/Lanes/AstraA8/Joint.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Joint
variable {P Q : Pat}

structure Program where
  Index : Type
  tests : Tests Index
  output : Index → Pat
  valid : ∀ i, tests.useAt i → Ranked (tests.input i) → Valid (output i)

def Produces (b : Program) (P : Pat) :=
  ∃ i, b.tests.useAt i ∧ Ranked (b.tests.input i) ∧ b.output i=P

def Pass (b : Program) := Red b.tests b.output

theorem pass_iff {b : Program} : Pass b ↔ ∀ P, Produces b P → A P

structure Job where
  run : Program
  ask : Program → Prop
  cover : (∀ b, ask b → Pass b) → Pass run
  bound : Pass run → ∀ b, ask b → ∃ P, Produces run P ∧
    ∀ Q, Produces b Q → TransGen (StepR rawStep) Q P

def Request (a o : Job) :=
  ∃ b, o.ask b ∧ ∀ P, Produces b P ↔ Produces a.run P

variable {a o : Job}

theorem request_bound (e : Request a o) (r : Pass o.run) :
    ∃ P, Produces o.run P ∧ ∀ Q, Produces a.run Q → TransGen (StepR rawStep) Q P

def children (P : Pat) (v : Valid P) : Program :=
  ⟨Pat,⟨fun Q=>StepR rawStep Q P,fun _=>base⟩,id,fun _ h _=>raw_call_valid v h.choose_spec⟩

theorem base_rank : Ranked base

def literal (b : Program) : Job where
  run := b
  ask := fun a=>∃ P, Produces b P ∧ ∃ v, a=children P v

theorem test_exit (n : ¬Pass o.run) :
    ∃ b, o.ask b ∧ ¬Pass b ∧ ∀ a : Job, (∀ P, Produces b P ↔ Produces a.run P) →
      Request a o ∧ ¬Pass a.run

theorem acc_iff : Acc Request o ↔ Pass o.run

def cleanProgram (o : Transform.Op) : Program :=
  ⟨Pat,⟨Transform.Test o,fun V=>o.H++V⟩,o.out,fun _ t _=>t.target⟩

theorem clean_pass (o : Transform.Op) : Pass (cleanProgram o) ↔ Transform.Red o

def attachment (o : Transform.Op) : Job where
  run := cleanProgram o
  ask := fun b=>∃ a, Transform.Request a o ∧ b=cleanProgram a

theorem attachment_iff (o : Transform.Op) :
    Acc Request (attachment o) ↔ Acc Transform.JumpRequest o

def Copies (D : Pat→Prop) := ∀ Z r, Valid Z → Valid (Z++[r]) → Clean (Z++[r]) →
    D (Z++[r]) → 3≤hd r → Fits r (spanRows Z r) → Ranked Z →
    Acc Request (attachment (Transform.copyOp Z r))

theorem copies_iff {D : Pat→Prop} (cl : Closed D) : Copies D ↔ LateClosure D

end LogicUnity.Lanes.AstraA8.Joint
```

### [Interpreted.lean](../../../lean/LogicUnity/Lanes/AstraA8/Interpreted.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Joint
variable {P Q : Pat}
variable {x y z : Config} {U : Pat} {h b i : ℕ} {w : Word}

def control (w : Word) :=
  RawPairEncoding.encode ([L.root,.root,.root,.root]++w)

def translate (h b : ℕ) (n : ℕ) :=
  if n=0 then h else if n=1 then b else if n=2 then b+1 else b+(n-4)

theorem translated_root (h b : ℕ) :
    mapRow (translate h b) (rt 6)=row h b (b+1) (b+2) .root

theorem render (h b : ℕ) (U : Pat) (w : Word) :
    showAt U h b w=U++[pt h b,face h b (b+1),mapRow (translate h b) (rt 6)]++
      arg h b (b+3) w

theorem argument_entry (h b i : ℕ) (w : Word) {j : ℕ} (l : j<w.length) :
    (arg h b i w)[j]'(by simpa using l)=letter h b (i+j) w[j]

theorem control_rank (f : OK x) : Ranked (control x.w)

def frames (D : Config → Prop) : Program :=
  ⟨Config,⟨fun x=>D x ∧ OK x,fun x=>control x.w⟩,code,fun _ t _=>t.2.v⟩

theorem frame_pass {D : Config→Prop} :
    Pass (frames D) ↔ ∀ x, D x → OK x → Ranked (code x)

theorem prepend {R : Pat} (step : TransGen (StepR rawStep) Q P)
    (path : ReflTransGen (StepR rawStep) P R) : TransGen (StepR rawStep) Q R

def releaseAt (x : Config) (k : ℕ) := run x.U x.h x.b [] (count k)

theorem releases (f : OK x) (e : x.w=[]) : Branch (code x) (releaseAt x)

theorem saved_exit (f : OK x) (bad : ¬Ranked (code x)) :
    ∃ y, Route y x ∧ OK y ∧ y.w=[] ∧ (∃ k, ¬Ranked (releaseAt y k)) ∧
      ∀ k, TransGen (StepR rawStep) (releaseAt y k) (code x)

def openedRoot (x : Config) (f : OK x) (e : x.w=[]) : Program :=
  ⟨ℕ,⟨fun _=>True,fun _=>control x.w⟩,releaseAt x,
    fun k _ _=>((releases f e).post f.v f.s k).1⟩

def interpret (D : Config→Prop) : Job where
  run := frames D
  ask := fun b=>∃ x y, D x ∧ OK x ∧ Route y x ∧ ∃ (f : OK y) (e : y.w=[]), b=openedRoot y f e

theorem four_interpret : Acc Request (interpret Entry) ↔ FourTest

end LogicUnity.Lanes.AstraA8.Joint
```

### [Handover.lean](../../../lean/LogicUnity/Lanes/AstraA8/Handover.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Joint
variable {P Q : Pat}
variable {x y z : Config}

def ResumeAt (y x : Config) := ∃ m, x=resumed y m

theorem resume_bound (g : First y) :
    ∃ x, Entry x ∧ OK x ∧ ∀ m, OK (resumed y m) ∧
      TransGen (StepR rawStep) (code (resumed y m)) (code x)

def boundaryJob : Job where
  run := frames Entry
  ask := fun b=>∃ y, First y ∧ b=frames (ResumeAt y)

theorem resume_request (g : First y) :
    Request (interpret (ResumeAt y)) boundaryJob

theorem spill_request (t : Second z) (m : ℕ) :
    ∃ y, First y ∧ Request (interpret (ResumeAt y)) boundaryJob ∧
      ∃ b, (interpret (ResumeAt y)).ask b ∧
        ∀ P, Produces b P ↔ ∃ k, spill z m k=P

theorem boundary_iff : Acc Request boundaryJob ↔ FourTest

theorem shared {D : Pat→Prop} (cl : Closed D) :
    (Copies D ∧ Acc Request boundaryJob) ↔ (LateClosure D ∧ FourTest)

theorem bo_of_acc (a : Acc Request boundaryJob) :
    Ranked LogicUnity.Lanes.AstraA.Named.bo

end LogicUnity.Lanes.AstraA8.Joint
```

### [Flat.lean](../../../lean/LogicUnity/Lanes/AstraA8/Flat.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Joint
variable {P Q : Pat}
namespace Flat
variable {h b i p q n k : ℕ} {U : Pat} {w v : Word} {l : L}

def emit (i : ℕ) : L → R
  | .root => rt i
  | .ptr p => pt p i
  | .pair q p => face q p i

def write : ℕ → Word → Pat
  | _,[] => []
  | i,l::w => emit i l :: write (i+1) w

def showWord (U : Pat) (b : ℕ) (w : Word) := U++write b w

def padded (b : ℕ) (w : Word) := List.replicate (b-3) L.root++w

def localWord (h b : ℕ) (w : Word) :=
  ∀ l∈w, l≠.root ∧ ∀ x∈names l,x=h ∨ b≤x

structure Stage (U : Pat) (h b : ℕ) (w : Word) : Prop where
  lo : 3<h
  lt : h<b
  addr : U.length+1=b
  localRows : localWord h b w
  first : [L.ptr h] <+: w
  valid : Valid (showWord U b w)
  stable : Stable (showWord U b w)

@[simp] theorem size (i) (w : Word) : (write i w).length=w.length

theorem plus (i) (w v : Word) :
    write i (w++v)=write i w++write (i+w.length) v

theorem snoc (U : Pat) (b) (w : Word) (l) :
    showWord U b (w++[l])=showWord U b w++[emit (b+w.length) l]

theorem map_write {f : ℕ→ℕ} (fix : ∀ x,x≤3 → f x=x)
    (up : ∀ x,i≤x → f x=x+n) (w : Word) :
    (write i w).map (mapRow f)=write (i+n) (w.map (ren f))

theorem replicas (hp : 3<p) (w : Word) (k) :
    RawTransientClosure.copies p (write p w) k=write p (blocks p w k)

theorem clear (hq : 3<q) (le : p≤ i) :
    Gap q p (write i w) ↔ Clear q p w

theorem dry (s : localWord h b w) (i) : ∀ t∈write i w, suitable t.1=false

theorem splitAt (ad : U.length+1=b) (bp : b≤p) (le : p<b+w.length) :
    (showWord U b (w.take (p-b))).length+1=p ∧
    showWord U b w=showWord U b (w.take (p-b))++write p (w.drop (p-b))

def turn (b p : ℕ) (w : Word) (m : ℕ) :=
  w.take (p-b)++blocks p (w.drop (p-b)) (2^(m+1))

def faceTurn (b q p : ℕ) (w : Word) :=
  let S := w.drop (p-b)
  if Clear q p S then w++S.map (ren (att q p S.length)) else w

theorem limit (f : Stage U h b (w++[.ptr p])) (bp : b≤p) :
    Branch (showWord U b (w++[.ptr p])) (fun m=>showWord U b (turn b p w m))

theorem pair (f : Stage U h b (w++[.pair q p])) (bp : b≤p) :
    Branch (showWord U b (w++[.pair q p])) (fun _=>showWord U b (faceTurn b q p w))

end Flat
end LogicUnity.Lanes.AstraA8.Joint
```

### [FlatExit.lean](../../../lean/LogicUnity/Lanes/AstraA8/FlatExit.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Joint
variable {P Q : Pat}
namespace Flat
variable {h b i p q n k : ℕ} {U : Pat} {w v : Word} {l : L}

theorem localWord.sub (s : localWord h b w) (p : v⊆w) : localWord h b v

theorem localWord.join (s : localWord h b w) (t : localWord h b v) : localWord h b (w++v)

theorem localWord.move (s : localWord h b w) {f : ℕ→ℕ}
    (u : ∀ x,x=h ∨ b≤x → f x=h ∨ b≤f x) : localWord h b (w.map (ren f))

theorem localWord.turn (s : localWord h b w) (bp : b≤p) (m) :
    localWord h b (Flat.turn b p w m)

theorem localWord.pair (s : localWord h b w) (bp : b≤p) (q) :
    localWord h b (faceTurn b q p w)

theorem Stage.more (f : Stage U h b (w++[l])) (ne : l≠.ptr h)
    (pre : w<+:v) (loc : localWord h b v)
    (a : Valid (showWord U b v) ∧ Stable (showWord U b v)) : Stage U h b v

theorem Stage.advance (f : Stage U h b (w++[l])) (ne : l≠.ptr h) :
    ∃ next : ℕ→Word, Branch (showWord U b (w++[l])) (fun m=>showWord U b (next m)) ∧
      ∀ m, Stage U h b (next m) ∧ RawPairWords.StepR (padded b (next m)) (padded b (w++[l]))

def ExitAt (U : Pat) (h b : ℕ) (P : Pat) (v : Word) :=
  Stage U h b (v++[.ptr h]) ∧ Calls (showWord U b (v++[.ptr h])) P

theorem exit (f : Stage U h b w) (a : Acc RawPairWords.StepR (padded b w))
    (n : ¬Ranked (showWord U b w)) :
    ∃ v, ExitAt U h b (showWord U b w) v ∧ ¬Ranked (showWord U b (v++[.ptr h]))

end Flat
end LogicUnity.Lanes.AstraA8.Joint
```

### [Spill.lean](../../../lean/LogicUnity/Lanes/AstraA8/Spill.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Joint
variable {P Q : Pat}
namespace Flat
variable {h b i p q n k : ℕ} {U : Pat} {w v : Word} {l : L}
variable {x z : Config}

def batchWord (h b k : ℕ) := L.ptr h :: List.replicate k (.pair h b)

theorem batch_write (h b k : ℕ) :
    write (b+1) (List.replicate k (.pair h b))=batch h b [] k

theorem initial (f : OK x) (e : x.w=[]) (k : ℕ) :
    let w := batchWord x.h x.b (count k+1)
    Stage x.U x.h x.b w ∧ Acc RawPairWords.StepR (padded x.b w) ∧
    showWord x.U x.b w=releaseAt x k

def reopen (U : Pat) (h b : ℕ) (v : Word) (m : ℕ) :=
  let Z := showWord U b v
  Z.take (h-1)++RawTransientClosure.copies h (Z.drop (h-1)) (2^(m+1))

theorem reopen_branch (g : Stage U h b (v++[.ptr h])) :
    Branch (showWord U b (v++[.ptr h])) (reopen U h b v)

theorem old_interval (g : Stage U h b (v++[.ptr h])) :
    (showWord U b v).drop (h-1)=U.drop (h-1)++write b v ∧
    0<(U.drop (h-1)).length

def across (x : Config) (v : Word) (g : Stage x.U x.h x.b (v++[.ptr x.h])) : Program :=
  ⟨ℕ,⟨fun _=>True,fun _=>control x.w⟩,reopen x.U x.h x.b v,
    fun i _ _=>((reopen_branch g).post g.valid g.stable i).1⟩

def continueAt (x : Config) (f : OK x) (e : x.w=[]) : Job where
  run := openedRoot x f e
  ask := fun a=>∃ k v, ∃ g : ExitAt x.U x.h x.b (releaseAt x k) v, a=across x v g.1

theorem linked (t : Second z) (m : ℕ) :
    ∃ y, Request (interpret (ResumeAt y)) boundaryJob ∧
      ∃ f : OK (bare z m), Request (continueAt (bare z m) f rfl) (interpret (ResumeAt y))

def AcrossTest := ∀ z, Second z → ∀ m k v,
    let x := bare z m
    ExitAt x.U x.h x.b (spill z m k) v → ∀ n, Ranked (reopen x.U x.h x.b v n)

theorem across_iff : FourTest ↔ AcrossTest

end Flat
end LogicUnity.Lanes.AstraA8.Joint
```

### [DonorJob.lean](../../../lean/LogicUnity/Lanes/AstraA8/DonorJob.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Joint
variable {P Q : Pat}
namespace Donors
variable {x y : Tower.State}

theorem step_path (f : fits x) (d : Tower.Down y x) :
    TransGen (StepR rawStep) (Tower.tape y) (Tower.tape x)

theorem path (f : fits x) (e : Tower.Route y x) :
    fits y ∧ (y=x ∨ TransGen (StepR rawStep) (Tower.tape y) (Tower.tape x))

def ends (x : Tower.State) (f : fits x) (input : Pat) : Program :=
  ⟨Tower.State,⟨fun y=>Tower.Route y x ∧ Tower.Exit y,fun _=>input⟩,
    Tower.tape,fun _ h _=>(path f h.1).1.v⟩

structure View (p : Program) where
  state : p.Index → Tower.State
  ready : ∀ i, p.tests.useAt i → Ranked (p.tests.input i) →
    fits (state i) ∧ Tower.tape (state i)=p.output i ∧ ¬Tower.Exit (state i)

def evaluate {p : Program} (v : View p) : Job where
  run := p
  ask := fun b=>∃ i u a, b=ends (v.state i) (v.ready i u a).1 (p.tests.input i)

theorem replace {p : Program} (v : View p) (j : Job) (h : j.run=p) :
    (∀ a, Request j a ↔ Request (evaluate v) a) ∧
    (Acc Request j ↔ Acc Request (evaluate v))

variable {z : Config}

def viewSpill (t : Second z) (m : ℕ) (f : OK (bare z m)) :
    View (openedRoot (bare z m) f rfl) where
  state := Tower.startAt z m

def family (t : Second z) (m k : ℕ) :=
  ends (Tower.startAt z m k) (Tower.initial t m k).1 (control (bare z m).w)

theorem three_requests (t : Second z) (m k : ℕ) (j : Job)
    (same : ∀ P, Produces (family t m k) P ↔ Produces j.run P) :
    ∃ a b, Request a boundaryJob ∧ Request b a ∧ Request j b ∧
      ∀ P, Produces j.run P → TransGen (StepR rawStep) P (spill z m k) ∧
        ∃ y, Tower.Final y ∧ P=y.U++y.D ∧
          y.D.length≤ if 3≤z.b-z.h then z.b-z.h else z.b-z.h+3

theorem donor_requests :
    FourTest ↔ ∀ z, ∀ t : Second z, ∀ m k, Acc Request (literal (family t m k))

end Donors
end LogicUnity.Lanes.AstraA8.Joint
```

### [Together.lean](../../../lean/LogicUnity/Lanes/AstraA8/Together.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Joint
variable {P Q : Pat}
namespace Flat

def twice (h b : ℕ) : Word :=
  [.ptr h,.pair h b,.ptr b,.ptr h,.pair h (b+3),.ptr (b+3)]

theorem double_stage {U : Pat} {h b : ℕ} (pos : 3<h) (lt : h<b) (eq : U.length+1=b)
    (g : Valid (doubles U h b) ∧ Stable (doubles U h b)) :
    showWord U b (twice h b)=doubles U h b ∧ Stage U h b (twice h b) ∧
      Acc RawPairWords.StepR (padded b (twice h b))

theorem accepts_escape {z : Config} (t : Second z) :
    let x := bare z 0
    showWord x.U x.b (twice x.h x.b)=escaped z ∧ Stage x.U x.h x.b (twice x.h x.b) ∧
      Acc RawPairWords.StepR (padded x.b (twice x.h x.b))

end Flat

def Paid (p : Program) :=
  ∀ j : Job, (∀ P, Produces p P ↔ Produces j.run P) → Acc Request j

theorem paid_iff (j : Job) : Paid j.run ↔ Acc Request j

def Both :=
  Transform.FrontsFor (fun a=>Paid (cleanProgram a)) ∧
    ∀ z, ∀ t : Second z, ∀ m k, Paid (Donors.family t m k)

theorem together : Both ↔ (LateClosure Six ∧ FourTest)

theorem consequence (b : Both) :
    (∀ P, Six P → Ranked P) ∧ Ranked LogicUnity.Lanes.AstraA.Named.bo

end LogicUnity.Lanes.AstraA8.Joint
```

### [Reentry.lean](../../../lean/LogicUnity/Lanes/AstraA8/Reentry.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Joint
variable {P Q : Pat}
namespace Reentry
variable {x y : Point} {z : Config}

def restored (y : Point) : Config := ⟨y.U,y.g,y.b,[key]⟩

theorem decode (f : Tower.Stack.Fit y) (e : Exit y) :
    OK (restored y) ∧ code (restored y)=printAt y

theorem route (f : Tower.Stack.Fit x) (r : ReflTransGen Move y x) :
    Tower.Stack.Fit y ∧ Calls (printAt y) (printAt x)

def unwind (t : Second z) (m k : ℕ) : Job where
  run := Donors.family t m k
  ask := fun p=>∃ x y, Start x ∧ Produces (Donors.family t m k) (printAt x) ∧
    ReflTransGen Move y x ∧ Exit y ∧ p=frames (ResumeAt (restored y))

theorem four_requests (s : Start x) (r : ReflTransGen Move y x) (e : Exit y) :
    ∃ a b c, Request a boundaryJob ∧ Request b a ∧ Request c b ∧
      Request (interpret (ResumeAt (restored y))) c ∧
      ∀ i, TransGen (StepR rawStep) (code (resumed (restored y) i)) (printAt x)

def Again := ∀ x, Start x → ∀ y, ReflTransGen Move y x → Exit y →
    Paid (frames (ResumeAt (restored y)))

theorem again_iff : FourTest ↔ Again

theorem sharp :
    (Transform.FrontsFor (fun a=>Paid (cleanProgram a)) ∧ Again) ↔
    (LateClosure Six ∧ FourTest)

end Reentry
end LogicUnity.Lanes.AstraA8.Joint
```

### [Higher.lean](../../../lean/LogicUnity/Lanes/AstraA8/Higher.lean)

```lean
namespace LogicUnity.Lanes.AstraA8.Joint
variable {P Q : Pat}
namespace Higher
variable {z : Config}

def view (t : Tower.Again z) (m : ℕ) (f : OK (bare z m)) :
    Donors.View (openedRoot (bare z m) f rfl) where
  state := Tower.startAt z m

def exits (t : Tower.Again z) (m k : ℕ) :=
  Donors.ends (Tower.startAt z m k) (Tower.again_start t m k).1 (control (bare z m).w)

theorem six_requests (t : Tower.Again z) (m k : ℕ) (j : Job)
    (same : ∀ P, Produces (exits t m k) P ↔ Produces j.run P) :
    ∃ a b c d e, Request a boundaryJob ∧ Request b a ∧ Request c b ∧
      Request d c ∧ Request e d ∧ Request j e ∧
      ∀ P, Produces j.run P → TransGen (StepR rawStep) P (spill z m k)

def TestsAtExit := ∀ z, ∀ t : Tower.Again z, ∀ m k, Paid (exits t m k)

theorem exact_test : FourTest ↔ TestsAtExit

theorem combined :
    (Transform.FrontsFor (fun a=>Paid (cleanProgram a)) ∧ TestsAtExit) ↔
    (LateClosure Six ∧ FourTest)

end Higher
end LogicUnity.Lanes.AstraA8.Joint
```

