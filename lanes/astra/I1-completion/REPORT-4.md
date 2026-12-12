# I1-completion, fourth run

**FourTest and rank existence for p_BO remain open.** The saved-frame
induction works, including the two-copy return excluded in run 3.
It also works for a stack of arbitrarily many children carrying local
arguments. The next donor can retain a child of the previous donor
inside it. I proved in Lean that this happens in the new test from
**every** original boundary, and that no frame of nesting level 0 or 1
at the designated address can represent that donor.

The final exact reduction is in
[NextLevel.lean](../../../lean/LogicUnity/Lanes/AstraA7/NextLevel.lean),
in `LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower`.

```lean
def HigherTest := ∀ z,Again z → ∀ m k y, Route y (startAt z m k) → Exit y → Ranked (y.U++y.D)

theorem four_higher : FourTest ↔ HigherTest
theorem k2_higher : Ranked (Stages.startTape 2) ↔ HigherTest
theorem higher_bo (t : HigherTest) : Ranked AstraA.Named.bo
```

All the equivalences below use positive E indices, written m+1 in
Lean. The last implication to BO is still one-way. These are claims
about existence of literal raw ranks only.

## What to test

Write L(p) and B(h,b) as in run 3. Use one-based addresses, suppress
the owner and successor, and write F(h,b) here for three rows at b,
b+1, b+2. This local F is distinct from Floor.F.

| Row | Literal content |
|---|---|
| L(h) | (0,1,2,h)/3 |
| B(h,b) | (0,1,2,3,h,b)/4 |
| R(h,b) | (h,b,b+1)/2 |

R is the translated root. Call B(h,b) the key of F(h,b).
The following describes the quantifiers in the tests. A history is
kept literally, including earlier copies. A changed leading address
always changes the interpretation of the relative word.

1. Start at a FourTest boundary. Read it as a saved frame F(h,b) with
   a nonempty L/B argument whose first letter is the key. Process
   this argument down to a singleton key. Test all such results
   (`First`, `KeyTest`).
2. The singleton key resumes the frame with L(b) at b+3 followed by
   `2^(m+1)` copies of B(b,b+3). Process this argument to a singleton
   pointing to the current leading L (`Second`, `PtrTest`).
3. At such a singleton the earlier parameter h is fixed by replication.
   Make `2^(m+1)` copies of F(h,b), with the leading address shifted
   separately for each. Consume R of the last copy. If its leading
   address is n, it becomes L(h) at n followed by `2^(k+1)` copies of
   B(h,n). This is `spill`. Test every m,k (`SpillTest`).
4. Take the interval [h,n) as a single donor D. Interpret the new
   L(h) and batch of B as an argument at its end. Process this
   argument and strip every available trailing bare child anchored at
   the current public address of D. The test at all exits is
   `DonorTest`. The donor at each exit is a parent carrying its
   singleton key followed by a stack of children with nonempty
   arguments.
5. Process the entire stack, including any children created during
   processing. The remaining frame again has a singleton key, in a
   changed history (`Stack.ReturnTest`). Its earlier parameter can
   now point below the entire previous donor.
6. Resume this key, reduce the new local argument to the singleton
   pointing to the leading L, and use step 3 again (`AgainTest`).
   Apply the arbitrary-donor induction in step 4 again. The remaining
   exits are exactly the test `HigherTest`. The description of the
   first donor exits as a parent with a stack of local children has
   no proof at this second application.

| From | To | Equivalence |
|---|---|---|
| FourTest | KeyTest | Saved.key_iff |
| KeyTest | PtrTest | Saved.ptr_iff |
| FourTest | SpillTest | Saved.spill_test |
| SpillTest | DonorTest | Tower.donor_iff |
| DonorTest | ReturnTest | Tower.Stack.return_iff |
| ReturnTest | AgainTest | Tower.again_iff |
| AgainTest | HigherTest | Tower.higher_iff |

Validity and stability enter the simulations. None of these tests needs
a rank hypothesis on the saved history. The generators use the row
and word formulas, with no search bound.

## Why the argument induction works

In [SavedWord](../../../lean/LogicUnity/Lanes/AstraA7/SavedWord.lean),
relative names 3 and 4 denote h and b. Slots 5 and 6 are private to
the frame. The word starts at relative address 7. A pointer can use
4 or an internal address. A pair can use 3, 4 or an internal address
as first name, and 4 or an internal address as second name. Actual
strict bounds follow from validity. A root in this argument is
forbidden. Pad the word with four dummy roots for RawPairWords.

An internal L takes the usual word step. An internal B first becomes
a pair. Its copy can be blocked, in which case it deletes. On success
it implements exactly the word attachment. `gap_iff` compares the
literal copy guard with the word guard including gaps at the external
names. The copied argument has no suitable rows. The dry-copy proof
uses Five.scheduled from the other lane.

At terminal address n the two whole-frame operations are different.

* B(h,b) copies [b,n) once, sending h to b and b to n. The last
  translated root in the source has a gap high end at least b. No
  insertion occurs. The new active frame has parameters b,n.
* L(b) copies [b,n) dyadically, fixing h. Only the final replica is
  active. The others stay in the prefix.

In both cases the active argument is the old argument minus its last
letter. `Short v w` allows the padded v to be any prefix of one
RawPairWords successor of the padded w. This relation is accessible
by induction on the word accessibility proof, using step_extends on
the extra suffix. This is important for an external L, whose ordinary
padded word expansion is longer than the desired control. The two
whole-frame operations therefore fit one induction. `Saved.reflect`
has actual nonempty raw paths and a rank equivalence for the family
of children. `forward`, `backward` and `next_accessible` give the
state rules. `singleton` proves both existence and exactness at the
first-letter singleton. The prefix before the last letter always
survives in the active argument, even in the blocked case.

The link to the original histories is structural. A pointer turn in
Iterate has length at least two. The last singleton root with zero
remaining extra copies must therefore have come from a jump with
one extra copy. Its prefix already ends in F and a key.
`empty_present` follows this decomposition through every empty-word
close. `four_state` recovers a word beginning with the key. All its
other references outside key letters are internal. `returned` places
V, C(d,a), C(d,a+3) **two Next steps** below this state, with validity
and stability. `spill_reached` starts at this very return.

## The first failed closure and its repair

At the first spill, the most recent surviving translated root belongs
to F(h,c), but the following L(h) looks strictly below c. No legal
argument of that frame permits this. A scan that records the leading
address at a translated root, resetting to zero at such a low L,
proves `spill_outside` for every choice of indices. Spill itself
can still use an old empty-word rule. To exclude that repair, take
the smallest two positive indices here. The old rules give another
C,C ending over the changed prefix. `next_escape` proves a raw path
to it and excludes Saved.OK, FitsState, tip and boundary together.
`inhabited_boundary` proves that the universal witnesses have instances.

The repair is to use the whole interval from h as donor. In
[Donor](../../../lean/LogicUnity/Lanes/AstraA7/Donor.lean)
and [Tower](../../../lean/LogicUnity/Lanes/AstraA7/Tower.lean),
D may be **any** interval of width d at least three. The leading
address is now b. An argument may use relative 4 for b and addresses
from d+4 for itself. Every pair source is internal. Padding accounts
for the private slots of D. An external L changes D only by an affine
shift, with unchanged width. At empty argument, if D ends in a bare
F(b,c) and removing it leaves width at least three, consume its R.
The width drops by three and the new word is L(b), B(b,c) repeated
with the B multiplicity chosen by E. Induct on width, then on
accessibility of the padded word. This proves Tower.accessible and
Tower.residual for arbitrary contents, including deeper nests.

## Why all the first donor exits can be processed

The crucial invariant is proved in
[Parents](../../../lean/LogicUnity/Lanes/AstraA7/Parents.lean).
In the first argument, every letter is the key or refers only to
internal slots. This persists. A step into a singleton key must pop a
key from two keys. An internal pointer leaves at least two letters.
An internal pair needs two internal names, impossible over a
one-letter prefix. Consequently at First the interval from h up to b
is exactly F(g,h) and its key for some g<h. The resumed argument
never uses the key. It uses only b and internal names, so each time
its external pointer fires before singleton, the history gains
siblings F(h,c) with nonempty local arguments.

This is `Core g h`. The donor at the first spill is that core followed
by a nonempty sequence of bare children. A core cannot end in a bare
child, by its final argument letter. Shifts preserve the core and its
width. `core_fixed` proves that every exit has shed exactly the bare
children, retaining the same g and the original core width b−h.
The active leading address may have changed.

[Stacks](../../../lean/LogicUnity/Lanes/AstraA7/Stacks.lean) reads
the remaining core as a stack, newest word first. A top nonempty
child takes a word step. An external L of that child can replace the
top by an arbitrary dyadic number of copies of a **strictly smaller**
word. An empty child is removed and supplies a new argument to the
whole parent. While processing this parent argument, an external L
can shift the stack as a unit. It leaves the active list of relative
words identical. The order `Stack.Less` allows any finite multiplicity
of the smaller word. To attach one accessible word to an accessible
stack, induct on the word proof, then on the multiplicity. This gives
stack accessibility. A second induction on the parent argument
allows all intervening parent steps. The exact exit is the parent
carrying just its key. Thus the first closure failure has been treated
through a full stack, including repeated returns.

## The hierarchy and the next obstruction

[Levels](../../../lean/LogicUnity/Lanes/AstraA7/Levels.lean)
defines `Level k h b D` uniformly. Level zero is F(h,b) with its L/B
word. At level k+1 one can append a child of level k at the next free
address, using b as its external parameter, and append a local word
that can point to b. Allow arbitrarily many such operations. The
level bounds nesting depth independently of sibling count. The
predicate describes syntax. The rank rules also require validity
and stability. `Level.map`, `Level.safe`, `Level.move`,
`Level.shift` and `Level.argument_iff` work uniformly in k.
In particular the entire nested donor can be redirected by its own
key with no completion. The induction on a stack of local children
does not yet allow a child carrying its own stack.

**A strict transition is forced in the test family.** In every first
donor the final bare child anchors its R at the public address, so
the donor has level one and cannot have level zero. On the return
to the earlier key at least one history still contains this entire
donor. In detail, `opens` follows the argument beginning with the
external L until it copies the donor, and continues to an exit while
retaining the original interval. `Stack.finish` preserves this prefix
and g. The next local argument has no key and also preserves that
prefix and g. Thus the next donor starting at g contains an R whose
first name is the old public address h>g. But in a level-zero or
level-one frame at g every R starts at the external parameter below
g or at g itself. `low_heads` and `High.excludes` prove the conflict.
`hierarchy` gives the two witnesses from every original boundary.
This obstruction concerns the designated donor, after the stack
induction. The earlier `next_escape` is the separate whole-tape
exclusion. The witnesses do not prove that all histories escape, that
level two suffices, or that depths are unbounded.

**Next step.** Generalize Stack.cons_acc to stacks whose elements
carry a child stack. A whole-parent copy must keep the active tree
of relative arguments unchanged. A child copy must duplicate a
strictly smaller child transformation. The case to prove first is
the return to g with the retained level-one donor inside it. The
empty-child rule then has to reinstall a parent argument while
preserving the older sibling transformations. I conjecture the
uniform induction should quantify over the accessibility proof
for the argument transformation at each node. The support and
whole-frame copy lemmas are evidence for transport at all levels.
The required descent at a nested return is open.

## Verification

From the repository root the targeted build was

```sh
cd lean
lake build LogicUnity.Lanes.AstraA7.NextLevel
```

The build passed, including all 13 new modules. I checked the build
output for every public theorem against its source file. Of 183
`#print axioms` results, 139 use propext, Classical.choice and
Quot.sound, 30 use propext and Quot.sound, nine use propext, and five
use no axioms. No sorry, admit, added axiom or native_decide occurs
in the new modules. No bounded search or trace measurement was used.
The proofs use the existing RawPairWords accessibility theorem and
the previous lane imports. No filed module was changed.

## Exact Lean statements

The appendix copies the public theorem headers with the proof terms
omitted. Variables are scoped as in the linked modules. The common
namespace is `LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved`.

### [SavedWord.lean](../../../lean/LogicUnity/Lanes/AstraA7/SavedWord.lean)

```lean
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}

theorem Legal.good (s : Legal w) : RawPairWords.Good w

theorem Legal.left (s : Legal (w++v)) : Legal w

theorem Legal.drop (s : Legal w) (k) : Legal (w.drop k)

theorem slots (s : legal l) : ∀ x∈names l, slot x

theorem mono (hb : h<b) (hx : 3≤ i) (hy : 3≤j) :
    addr h b i < addr h b j ↔ i<j

@[simp] theorem length (h b i : ℕ) (w : Word) : (arg h b i w).length=w.length

theorem append (h b i : ℕ) (w v : Word) :
    arg h b i (w++v)=arg h b i w++arg h b (i+w.length) v

theorem map_arg {H B d : ℕ} {f g : ℕ→ℕ}
    (fix : ∀ x,x≤3 → f x=x) (up : ∀ x,i≤x → f x=x+d)
    (comm : ∀ x,slot x → f (addr h b x)=addr H B (g x))
    (s : Legal w) :
    (arg h b i w).map (mapRow f)=arg H B (i+d) (w.map (ren g))

theorem dry (s : Legal w) : ∀ r∈arg h b i w, suitable r.1=false

theorem gap_iff (hh : 3≤h) (hb : h<b) (hq : 3≤q) (qp : q<p)
    (ai : addr h b p≤ i) (s : Legal w) :
    Gap (addr h b q) (addr h b p) (arg h b i w) ↔ Clear q p w

theorem accessible (s : Legal w) : Acc Short w

theorem pop_short (w : Word) (l : L) : Short w (w++[l])

theorem repeat_short (w : Word) (hp : 7≤p) (m) : Short (repeatAt w p m) (w++[.ptr p])

theorem attach_short (w : Word) (q) (hp : 7≤p) : Short (attachAt w q p) (w++[.pair q p])

theorem transport (s : Legal w) {f : ℕ→ℕ} (up : ∀ x,x≤f x)
    (ok : ∀ x,slot x → slot (f x)) (lt : ∀ l∈w,∀ a∈names l,∀ b∈names l,a<b → f a<f b) :
    Legal (w.map (ren f))

theorem Legal.rep (s : Legal w) (hp : 7≤p) (m) : Legal (repeatAt w p m)

theorem Legal.attached (s : Legal w) (hp : 7≤p) (qp : q<p) : Legal (attachAt w q p)

```

### [SavedCopy.lean](../../../lean/LogicUnity/Lanes/AstraA7/SavedCopy.lean)

```lean
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}

theorem Branch.post {P : Pat} {Q : ℕ→Pat} (r : Branch P Q)
    (v : Valid P) (s : Stable P) (m) : Valid (Q m) ∧ Stable (Q m)

theorem limit_branch {P : Pat} {Q : ℕ→Pat}
    (e : ∀ m, rawStep P m=some (Q m)) : Branch P Q
variable {a c : ℕ}

theorem face_branch {S : Pat} (split : Z=U++S) (ad : U.length+1=b)
    (ha : 3<a) (ab : a<b) (bn : b<n) (ln : Z.length+1=n)
    (v : Valid (Z++[face a b n])) (s : Stable (Z++[face a b n]))
    (safe : ∀ r∈S, suitable r.1=true → b≤gapHi r)
    (Q : Pat) (yes : Gap a b S → Q=Z++S.map (mapRow (att a b S.length)))
    (no : ¬Gap a b S → Q=Z) : Branch (Z++[face a b n]) (fun _=>Q)

@[simp] theorem clen (h b : ℕ) (w : Word) : (chunk h b w).length=3+w.length

theorem snoc (U : Pat) (h b : ℕ) (w : Word) (l : L) :
    showAt U h b (w++[l])=showAt U h b w++[letter h b (b+3+w.length) l]

theorem whole {H : ℕ} {f : ℕ→ℕ} (s : Legal w)
    (fix : ∀ x,x≤3 → f x=x) (fh : f h=H) (up : ∀ x,b≤x → f x=x+k) :
    (chunk h b w).map (mapRow f)=chunk H (b+k) w

theorem shift_eq (t : Fit U h b (w++[.ptr 4])) (m) :
    rawStep (showAt U h b (w++[.ptr 4])) m=
      some (showAt (saved U h b w m) h (last b w m) w)

theorem shift_frame (t : Fit U h b (w++[.ptr 4])) :
    Branch (showAt U h b (w++[.ptr 4]))
      (fun m=>showAt (saved U h b w m) h (last b w m) w)

theorem move_frame (t : Fit U h b (w++[.pair 3 4])) :
    Branch (showAt U h b (w++[.pair 3 4]))
      (fun _=>showAt (push U h b w) b (top b w) w)

theorem repeat_arg (hh : 3≤h) (hb : h<b) (hp : 7≤p) (s : Legal w) (k) :
    copies (addr h b p) (arg h b (addr h b p) w) k =
    arg h b (addr h b p) (blocks p w k)

theorem cut_arg (ad : U.length+1=b) (hp : 7≤p) (le : addr h b p≤(showAt U h b w).length) :
    (front U h b w p).length+1=addr h b p ∧
    showAt U h b w=front U h b w p++arg h b (addr h b p) (w.drop (p-7))

theorem repeat_eq (t : Fit U h b (w++[.ptr p])) (hp : 7≤p) (m) :
    rawStep (showAt U h b (w++[.ptr p])) m=some (showAt U h b (repeatAt w p m))

theorem repeat_step (t : Fit U h b (w++[.ptr p])) (hp : 7≤p) :
    Branch (showAt U h b (w++[.ptr p])) (fun m=>showAt U h b (repeatAt w p m))

theorem attach_step (t : Fit U h b (w++[.pair q p])) (hp : 7≤p) :
    Branch (showAt U h b (w++[.pair q p])) (fun _=>showAt U h b (attachAt w q p))

```

### [SavedDown.lean](../../../lean/LogicUnity/Lanes/AstraA7/SavedDown.lean)

```lean
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}
variable {x y : Config}

theorem Fit.endLetter (t : Fit U h b (w++[l])) : legal l

theorem reflect (t : Fit U h b (w++[l])) :
    Branch (showAt U h b (w++[l])) (fun m=>code (child U h b w l m))

theorem OK.step (f : OK x) (d : Next y x) : OK y

theorem shorter (d : Next y x) : Short y.w x.w

theorem next_accessible (f : OK x) : Acc Next x

theorem forward (f : OK x) (d : Next y x) (r : Ranked (code x)) : Ranked (code y)

theorem backward (f : OK x) (nil : x.w=[] → Ranked (code x))
    (ih : ∀ y,Next y x → Ranked (code y)) : Ranked (code x)

theorem along (f : OK x) (e : Route y x) : OK y ∧ (Ranked (code x) → Ranked (code y))

theorem keep (w : Word) (l : L) (m) : w <+: (child U h b w l m).w

theorem singleton (f : OK x) (head : x.w=l::w) :
    (∃ y,Route y x ∧ y.w=[l]) ∧
    (Ranked (code x) ↔ ∀ y,Route y x → y.w=[l] → Ranked (code y))

```

### [SavedEntry.lean](../../../lean/LogicUnity/Lanes/AstraA7/SavedEntry.lean)

```lean
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}
variable {d a : ℕ}

theorem prefix_len (ad : U.length+1=b) (h) (w : Word) :
    (showAt U h b w).length+1=b+3+w.length

theorem batch_arg (h b p q k : ℕ) :
    arg h b (addr h b q+1) (List.replicate k (.pair p q)) =
      batch (addr h b p) (addr h b q) [] k

theorem Present.extend (r : Present U d) (ad : U.length+1=a) (da : d<a) (k) :
    Present (past U d a k) a

theorem turn_two (t : Ready U d a (w++[.ptr p]) 0) (m) : 2≤(turn w p m).length

theorem before_pop (e : Seen ⟨U,d,a,[.root],0⟩) : Present U d

theorem empty_present {x : State} (e : Seen x) : x.w=[] → Present x.U x.a

theorem Present.limit (r : Present U d) (ad : U.length+1=a)
    (v : Valid (U++[pt d a])) (s : Stable (U++[pt d a])) :
    ∃ x : Config, OK x ∧ (∃ w,x.w=key::w) ∧ Closed x.w ∧ code x=U++[pt d a]

theorem four_state (e : Seen ⟨U,d,a,[],1⟩) :
    ∃ x : Config, OK x ∧ (∃ w,x.w=key::w) ∧ Closed x.w ∧ code x=endFour U d a

theorem lift_limit {x : Config} {P Q : Pat} (f : OK x) (head : x.w=key::w)
    (eq : code x=P++[pt p i]) (e : rawStep (code x) m=some Q) :
    ∃ y, Next y x ∧ (∃ z,y.w=key::z) ∧ code y=Q

theorem returned (e : Seen ⟨U,d,a,[],1⟩) :
    ∃ x y z, OK x ∧ code x=endFour U d a ∧ Next y x ∧ Next z y ∧ OK z ∧
      (∃ w,z.w=key::w) ∧ code z=U++triple d a++triple d (a+3)

```

### [SavedReturn.lean](../../../lean/LogicUnity/Lanes/AstraA7/SavedReturn.lean)

```lean
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}
variable {x y : Config}

theorem open_root (t : Fit U h b []) :
    Branch (showAt U h b []) (fun m=>run U h b [] (count m))

theorem resume_eq (U : Pat) (h b m : ℕ) :
    code (resumed ⟨U,h,b,[key]⟩ m)=run (push U h b []) b (top b []) [] (count m)

theorem resume (t : OK x) (e : x.w=[key]) :
    Branch (code x) (fun m=>code (resumed x m)) ∧ ∀ m, OK (resumed x m)

theorem at_ptr (t : OK x) (e : x.w=[.ptr 4]) :
    Branch (code x) (fun m=>code (bare x m)) ∧ ∀ m, OK (bare x m)

theorem spill_iff (t : OK x) (e : x.w=[.ptr 4]) :
    Ranked (code x) ↔ ∀ m k, Ranked (spill x m k)

theorem First.ok (e : First y) : OK y

theorem Second.ok (e : Second y) : OK y

theorem key_iff : FourTest ↔ KeyTest

theorem ptr_iff : KeyTest ↔ PtrTest

theorem spill_test : FourTest ↔ SpillTest

theorem k2_spill : Ranked (Stages.startTape 2) ↔ SpillTest

theorem spill_bo (s : SpillTest) : Ranked AstraA.Named.bo

```

### [SavedEscape.lean](../../../lean/LogicUnity/Lanes/AstraA7/SavedEscape.lean)

```lean
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}
variable {x y : Config} {a d : ℕ}

theorem calls (f : OK x) (e : Route y x) : Calls (code y) (code x)

theorem spill_reached (e : Seen ⟨U,d,a,[],1⟩) :
    ∃ z, Second z ∧ ∀ m k, Calls (spill z m k) (U++triple d a++triple d (a+3))

theorem arg_scan (s : Legal w) (i : ℕ) : (arg h b i w).foldl mark b=b

theorem code_scan (f : OK x) : scan (code x)=x.b

theorem saved_last (t : h<b) (hh : 3<h) (m : ℕ) :
    ∃ V c, h<c ∧ saved U h b [] m=V++body h c ∧ last b [] m=c+3

theorem scan_batch (k : ℕ) : (batch h b [] k).foldl mark n=n

theorem spill_outside (t : Second x) (m k) (f : OK y) : spill x m k ≠ code y

theorem inhabited_boundary : ∃ U d a, Seen ⟨U,d,a,[],1⟩

theorem double_call (r : Ready U d a [] 1) :
    Calls (doubles U d a) (run U d a [] 1)

theorem next_escape (t : Second x) :
    Calls (escaped x) (spill x 0 0) ∧
    (∀ y, OK y → escaped x ≠ code y) ∧
    (∀ y, FitsState y → escaped x ≠ tape y) ∧
    (∀ V d a w l, escaped x ≠ tip V d a w l) ∧
    (∀ V d a, escaped x ≠ boundary V d a)

```

### [Donor.lean](../../../lean/LogicUnity/Lanes/AstraA7/Donor.lean)

```lean
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}
namespace Tower
variable {D : Pat} {d : ℕ}

theorem Local.legal (u : Local d w) (hd : 3≤d) : Legal w

theorem Local.left (u : Local d (w++v)) : Local d w

theorem rep_eq (hd : 3≤d) (hp : d+4≤p) (w m) :
    word d (rep d w p m)=repeatAt (word d w) p m

theorem put_eq (hd : 3≤d) (hp : d+4≤p) (w q) :
    word d (put d w q p)=attachAt (word d w) q p

theorem Local.rep_ok (u : Local d w) (hp : d+4≤p) (m) : Local d (rep d w p m)

theorem Local.put_ok (u : Local d w) (hp : d+4≤p) (qp : q<p) :
    Local d (put d w q p)

@[simp] theorem block_length (b D w) : (block b D w).length=D.length+w.length

theorem snoc (U b D w l) :
    render U b D (w++[l])=render U b D w++[letter 3 b (b+D.length+w.length) l]

theorem cut (ad : U.length+1=b) (hp : D.length+4≤p) (le : addr 3 b p≤(render U b D w).length) :
    let P := render U b D (w.take (p-(D.length+4)))
    P.length+1=addr 3 b p ∧
    render U b D w=P++arg 3 b (addr 3 b p) (w.drop (p-(D.length+4)))

theorem internal (t : Ready U b D (w++[.ptr p])) (hp : D.length+4≤p) :
    Branch (render U b D (w++[.ptr p])) (fun m=>render U b D (rep D.length w p m))

theorem pair (t : Ready U b D (w++[.pair q p])) (hp : D.length+4≤p) :
    Branch (render U b D (w++[.pair q p])) (fun _=>render U b D (put D.length w q p))

theorem external (t : Ready U b D (w++[.ptr 4])) :
    Branch (render U b D (w++[.ptr 4])) (fun m=>
      render (earlier U b D w m) (b+offset D w m) (later b D w m) w)
end Tower

```

### [Tower.lean](../../../lean/LogicUnity/Lanes/AstraA7/Tower.lean)

```lean
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}
namespace Tower
variable {D : Pat} {d : ℕ}
variable {x y : State}

theorem give_ok (D : Pat) (hd : 3≤D.length) (m) : Local D.length (give D m)

theorem give_eq (U : Pat) (b : ℕ) (D : Pat) (m : ℕ) :
    render U b D (give D m)=run (U++D) b (b+D.length) [] (count m)

theorem peel (f : Ready U b (D++childBody b D) []) (hd : 3≤D.length) :
    Branch (render U b (D++childBody b D) []) (fun m=>render U b D (give D m))

theorem step (f : Ready U b D (w++[l])) :
    Branch (render U b D (w++[l])) (fun m=>tape (go U b D w l m))

theorem fits.step (f : fits x) (r : Down y x) : fits y

theorem decrease (f : fits x) (r : Down y x) :
    y.D.length<x.D.length ∨ (y.D.length=x.D.length ∧ Short (control y) (control x))

theorem control_acc (f : fits x) : Acc Short (control x)

theorem accessible (f : fits x) : Acc Down x

theorem forward (f : fits x) (r : Down y x) (a : Ranked (tape x)) : Ranked (tape y)

theorem backward (f : fits x) (stop : Exit x → Ranked (tape x))
    (ih : ∀ y,Down y x → Ranked (tape y)) : Ranked (tape x)

theorem residual (f : fits x) :
    Ranked (tape x) ↔ ∀ y,Route y x → Exit y → Ranked (tape y)
end Tower

```

### [TowerExit.lean](../../../lean/LogicUnity/Lanes/AstraA7/TowerExit.lean)

```lean
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}
namespace Tower
variable {D : Pat} {z : Config} {x y : State}

theorem initial_ptr (t : OK z) (e : z.w=[.ptr 4]) (m k : ℕ) :
    fits (startAt z m k) ∧ tape (startAt z m k)=spill z m k

theorem initial (e : Second z) (m k : ℕ) :
    fits (startAt z m k) ∧ tape (startAt z m k)=spill z m k

theorem exit_eq (e : Exit y) : tape y=y.U++y.D

theorem donor_iff : SpillTest ↔ DonorTest

theorem four_donor : FourTest ↔ DonorTest

theorem k2_donor : Ranked (Stages.startTape 2) ↔ DonorTest

theorem donor_bo (s : DonorTest) : Ranked AstraA.Named.bo

theorem exists_exit (f : fits x) : ∃ y,Route y x ∧ Exit y

theorem final_exists : ∃ y,Final y

@[simp] theorem layer_len (b A k) : (layer b A k).length=A.length+3*k

theorem map_layer (hb : 3<b) (A : Pat) (k i : ℕ) :
    (layer b A k).map (mapRow (sh b i))=layer (b+i) (A.map (mapRow (sh b i))) k

theorem join_layer (e : Second z) (m) :
    donor z m = layer z.h (z.U.drop (z.h-1)) (count m)

theorem no_layer (e : Exit y) {A : Pat} (hd : 3≤A.length) (k) :
    y.D ≠ layer y.b A (k+1)

theorem Bound.step (f : fits x) (e : Bound n x) (r : Down y x) : Bound n y

theorem width (f : fits x) (h : Bound n x) (r : Route y x) (e : Exit y) :
    y.D.length≤ if 3≤n then n else n+3

theorem uniform_width (e : Second z) (m k : ℕ) (r : Route y (startAt z m k)) (a : Exit y) :
    let n := z.b-z.h
    y.D.length≤ if 3≤n then n else n+3
end Tower

```

### [Levels.lean](../../../lean/LogicUnity/Lanes/AstraA7/Levels.lean)

```lean
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}
namespace Tower
variable {D E : Pat} {g c : ℕ}

theorem Level.wide (t : Level k h b D) : 3≤D.length

theorem Level.bare_children (t : Level (k+1) h b D) (m) :
    Level (k+1) h b (layer b D m)

theorem Level.map (t : Level k h b D) {f : ℕ→ℕ} {d : ℕ}
    (fix : ∀ x,x≤3 → f x=x) (up : ∀ x,b≤x → f x=x+d) :
    Level k (f h) (b+d) (D.map (mapRow f))

theorem safe_arg (hg : g≤3 ∨ g=h) (bi : b≤ i) (s : Legal w) :
    Safe h b (arg g b i w)

theorem Level.safe (t : Level k h b D) : Safe h b D

theorem Level.move (t : Level k h b D) (hh : 3<h) (hb : h<b) (a : U.length+1=b)
    (v : Valid (U++D++[face h b (b+D.length)]))
    (s : Stable (U++D++[face h b (b+D.length)])) :
    ∃ E,Level k b (b+D.length) E ∧
      Branch (U++D++[face h b (b+D.length)]) (fun _=>U++D++E)

theorem Level.shift (t : Level k h b D) (hh : 3<h) (hb : h<b) (a : U.length+1=b)
    (v : Valid (U++D++[pt b (b+D.length)])) :
    let Q := fun m=>U++copies b D (`2^(m+1)`)
    Branch (U++D++[pt b (b+D.length)]) Q ∧
    ∀ m,∃ V E,V.length+1=b+D.length*count m ∧
      Level k h (b+D.length*count m) E ∧ Q m=V++E

theorem Level.argument_iff (t : Level k h b D) (hb : 3<b) (a : U.length+1=b)
    (u : Local D.length w) (v : Valid (render U b D w)) (s : Stable (render U b D w)) :
    Ranked (render U b D w) ↔
      ∀ y, Route y ⟨U,b,D,w⟩ → Exit y → Ranked (y.U++y.D)
end Tower

```

### [Parents.lean](../../../lean/LogicUnity/Lanes/AstraA7/Parents.lean)

```lean
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}
variable {x y : Config}

theorem Closed.left (e : Closed (w++v)) : Closed w

theorem Closed.map (e : Closed w) {f : ℕ→ℕ} (a : f 3=3) (b : f 4=4)
    (u : ∀ i,i≤f i) : Closed (w.map (ren f))

theorem Closed.step (e : Closed x.w) (r : Next y x) : Closed y.w

theorem parent_step (t : OK x) (e : Closed x.w) (r : Next y x) (u : y.w=[key]) :
    Parent y

theorem First.parent (t : First y) : Parent y
namespace Tower
variable {g : ℕ} {A : Pat}

theorem Core.level (t : Core g b A) : Level 1 g b A

theorem Core.long (t : Core g b A) : 4≤A.length

theorem Core.shift (r : Core g b A) (hg : 3<g) (gb : g<b) (d : ℕ) :
    Core g (b+d) (A.map (mapRow (sh b d)))

theorem Core.save (r : Core g h A) (hh : 3<h) (a : h+A.length=b)
    (s : Local 3 w) (ne : w≠[]) (k) :
    Core g h (A++copies b (chunk h b w) k)

theorem stock_step (t : OK x) (e : Stock x) (s : Local 3 x.w) (r : Next y x)
    (ne : y.w≠[]) : Stock y ∧ Local 3 y.w

theorem second_stock (e : Second y) : Stock y

theorem Core.ends (r : Core g b A) (hg : 3<g) (gb : g<b) :
    ∃ V h c w, A=V++chunk h c w ∧ 3<h ∧ h<c ∧ b+V.length=c ∧
      Legal w ∧ (w=[key] ∨ Local 3 w ∧ w≠[])

theorem Core.not_bare (r : Core g b A) (hg : 3<g) (gb : g<b) (V : Pat) :
    A ≠ V++childBody b V
variable {X Y : State}

theorem Based.step (r : Based g n X) (d : Down Y X) : Based g n Y

theorem core_fixed (t : Second y) (m k : ℕ) (r : Route X (startAt y m k)) (e : Exit X)
    (hg : 3<g) (gb : g<y.h) (c : Core g y.h (y.U.drop (y.h-1))) :
    (g<X.b ∧ Core g X.b X.D) ∧ X.D.length=y.b-y.h

theorem core_exit (t : Second y) (m k : ℕ) (r : Route X (startAt y m k)) (e : Exit X) :
    (∃ g,3<g ∧ g<X.b ∧ Core g X.b X.D) ∧ X.D.length=y.b-y.h

theorem Final.reenter (r : Final X) :
    ∃ x : Config, OK x ∧ code x=X.U++X.D ∧ (x.w=[key] ∨ Local 3 x.w ∧ x.w≠[])
end Tower

```

### [Stacks.lean](../../../lean/LogicUnity/Lanes/AstraA7/Stacks.lean)

```lean
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}
namespace Tower.Stack
variable {g : ℕ} {L S : Words}

theorem cons_acc (a : Acc Short w) (s : Acc Less S) : Acc Less (w::S)

theorem Good.tail (s : Good (w::S)) : Good S

theorem Good.head (s : Good (w::S)) : Local 3 w

theorem stack_acc (s : Good S) : Acc Less S

theorem stack_wide (g b S) : 4≤(stack g b S).length

theorem stack_level (g b) (s : Good S) : Level 1 g b (stack g b S)

theorem stack_shift (hg : 3<g) (gb : g<b) (s : Good S) (d : ℕ) :
    (stack g b S).map (mapRow (sh b d))=stack g (b+d) S

theorem stack_copies (hb : 3<b) (a : b+(stack g b S).length=h)
    (s : Local 3 w) (k : ℕ) :
    stack g b (List.replicate k w++S)=stack g b S++copies h (chunk b h w) k
variable {x y : Point}

theorem post (e : Move y x) : Fit y ∧ Falls y x

theorem forward (f : Fit x) (e : Move y x) (r : Ranked (printAt x)) : Ranked (printAt y)

theorem accessible (f : Fit x) : Acc Move x

theorem here_eq (U g b S w) :
    code (here U g b S w)=printAt ⟨U,g,b,w::S,[]⟩

theorem here_ok (f : Fit ⟨U,g,b,w::S,[]⟩) : OK (here U g b S w)

theorem sibling_step (f : Fit ⟨U,g,b,(w++[l])::S,[]⟩) (m : ℕ) :
    let x := here U g b S (w++[l])
    let y := child x.U x.h x.b w l m
    ∃ z,Move z ⟨U,g,b,(w++[l])::S,[]⟩ ∧ code y=printAt z ∧ z.g=g ∧ z.U=U

theorem parent_step (f : Fit ⟨U,g,b,S,w++[l]⟩) (m : ℕ) :
    ∃ y, Move y ⟨U,g,b,S,w++[l]⟩ ∧ view y=go U b (stack g b S) w l m ∧ y.g=g

theorem backward (f : Fit x) (stop : Exit x → Ranked (printAt x))
    (ih : ∀ y, Move y x → Ranked (printAt y)) : Ranked (printAt x)

theorem stack_iff (f : Fit x) :
    Ranked (printAt x) ↔ ∀ y,Relation.ReflTransGen Move y x → Exit y →
      Ranked (showAt y.U y.g y.b [key])

theorem flatten {D : Pat} (c : Core g b D) :
    ∃ S,Good S ∧ stack g b S=D

theorem load {X : Tower.State} (r : Final X) : ∃ x,Start x ∧ printAt x=X.U++X.D

theorem return_iff : DonorTest ↔ ReturnTest

theorem four_return : FourTest ↔ ReturnTest

theorem k2_return : Ranked (Stages.startTape 2) ↔ ReturnTest

theorem return_bo (t : ReturnTest) : Ranked AstraA.Named.bo
end Tower.Stack

```

### [NextLevel.lean](../../../lean/LogicUnity/Lanes/AstraA7/NextLevel.lean)

```lean
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}
namespace Tower
variable {D : Pat} {g : ℕ} {x y : State}

theorem up (U b D w l m) : U <+: (go U b D w l m).U

theorem save_prefix (e : Route y x) : x.U <+: y.U

theorem keep (d : ℕ) (w : Word) (q p m) :
    w <+: rep d w p m ∧ w <+: put d w q p

theorem opens (f : fits x) (e : x.w=.ptr 4 :: w) :
    ∃ y, Route y x ∧ Exit y ∧ x.U++x.D <+: y.U
namespace Stack
variable {X Y : Point}

theorem finish (f : Fit X) :
    ∃ Y,Relation.ReflTransGen Move Y X ∧ Exit Y ∧ X.U <+: Y.U ∧ Y.g=X.g
end Stack

theorem low_heads (t : Level k h b D) (hk : k≤1) :
    ∀ r∈D, r.1.length=5 → hd r=h ∨ (k=1 ∧ hd r=b)

theorem High.excludes (e : High b D) (hg : g<b) (hk : k≤1) : ¬Level k g b D
variable {z : Config}

theorem donor_level (t : Second z) (m) :
    ∃ g,3<g ∧ g<z.h ∧ Level 1 g z.h (donor z m) ∧ ¬ Level 0 g z.h (donor z m)

theorem next_parent (t : Second z) :
    ∃ Y,End Y ∧ Y.g<z.h ∧ High Y.g (Y.U.drop (Y.g-1))

theorem End.ok {Y : Stack.Point} (t : End Y) :
    OK ⟨Y.U,Y.g,Y.b,[key]⟩

theorem Again.ok (a : Again z) : OK z

theorem again_iff : Stack.ReturnTest ↔ AgainTest

theorem four_again : FourTest ↔ AgainTest

theorem k2_again : Ranked (Stages.startTape 2) ↔ AgainTest

theorem again_bo (a : AgainTest) : Ranked AstraA.Named.bo

theorem local_save {x y : Config} (s : Local 3 x.w) (r : Saved.Route y x) :
    x.U <+: y.U ∧ x.h=y.h ∧ Local 3 y.w

theorem deeper (t : Second z) :
    ∃ y,Again y ∧ y.h<z.h ∧ ∀ m,High y.h (donor y m) ∧
      ∀ g k,g<y.h → k≤1 → ¬Level k g y.h (donor y m)

theorem hierarchy {a d : ℕ} (e : Seen ⟨U,d,a,[],1⟩) :
    ∃ z y, Second z ∧ Again y ∧ y.h<z.h ∧
      (∀ m, ∃ g,3<g ∧ g<z.h ∧ Level 1 g z.h (donor z m) ∧ ¬Level 0 g z.h (donor z m)) ∧
      (∀ m g k,g<y.h → k≤1 → ¬Level k g y.h (donor y m))

theorem again_start (e : Again z) (m k : ℕ) :
    fits (startAt z m k) ∧ tape (startAt z m k)=spill z m k

theorem higher_iff : AgainTest ↔ HigherTest

theorem four_higher : FourTest ↔ HigherTest

theorem k2_higher : Ranked (Stages.startTape 2) ↔ HigherTest

theorem higher_bo (t : HigherTest) : Ranked AstraA.Named.bo
end Tower

```
