# I1-completion, run 12

**Lean proves the two-pair start tape has a rank.** Import
`LogicUnity.Lanes.AstraA7.OrbitTwo`. Namespace
`LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit`.

```lean
theorem two_ranked : Ranked (Stages.startTape 2)
theorem remainders (N) : Remainder N
theorem frontiers (N) : FrontierTest N
```

[Audit12.lean](Audit12.lean) checks equality by reduction on the five
literal rows and pins the conclusion as `∃ α, HasRankRaw tapeTwo α`.
It does not identify the ordinal. Import
`LogicUnity.Lanes.AstraA7.OrbitOutside` for the full run.

The extension to arbitrary k is conditional. The new syntax covers
arbitrarily many nested levels and also has a provable boundary.
[The seven-row example](#a-literal-obstruction-even-after-descent-and-m-pullback)
is a valid complete transient with ranked prefix outside the full
certificate class. Neither general I-1 nor the three-pair tape is
settled here. I left p_init alone.

## The two-pair proof

Run 11's Layer needs the preceding stem to be arbitrary. The intervening
pair makes a cap that reads this stem again after saving another
receiver. The new proof strengthens the stem to Rich. It works over
an arena whose points are the ground and saved receivers over arbitrary
models. The maps can send 0,1,2 to a new triple, and project the new
previous world back to the earlier one.

The size issue is essential. A world has a type of contexts, so putting
all worlds into another world at the same universe would be circular.
For a world and a point, follow one counterexample to each failed map
test (two addresses and a finite pattern). On the resulting tree of
finite lists, induction on Red recovers Red in the original world.
`reflect_red` proves this direction and `View.block` gives restriction.
This lets the arena include a sample of itself or of a marked world.
`Rich.replay` now allows a new receiver that can itself use the old
site. In particular the translated W6 and a replay of the entire body
form a block.

`Allows` and `levels` adapt the floor lane's StackAction to these sites.
`pair` uses the entry at the saved level for the completion, then
`read_cap` with the root retained. The same read after the pair proves
`restart_layer`. The first limit child also uses a moved eight-entry
face. Its copy needs the prefix before the first aim again, when its
own receiver may have grown. The marked world retains that rich prefix.
`mark_replay` and `mark_face` make the face a stem. `panel_group` adds
the subsequent W5 and all W6s at the inner aim. `mark_child` then
returns that whole block over the cap. This proves `first_ranked` for
all indices, hence `two_ranked` by the old Floor.controls path.

## Induction beyond two

`OrbitAxes` and `OrbitFlight` compile. The same induction on the number
of trailing pairs gives the following uniform reduction.

```lean
theorem flight_step (p : Flight j q) (u : Flight (j+1) q) : Flight j (q+1)
theorem start_ranked (k) (need : ∀ j,2≤j → j≤k → Flight j 0) :
    Ranked (Stages.startTape k)
```

`Flight j q` asks for a movable action over j previous aims, for the
whole `Stages.block` with j faces, one cap and q pairs. The root and
`read_cap` give depths 0 and 1. A final pair invokes `Stages.grow` and
joins the two smaller actions. At depth 2 the zero-pair case needs a
nine-entry cap. The direct two-pair proof above avoids asking for this
uniform action. For k = 3 this route still needs both `NineAction`
and `Flight 3 0`.
The latter block includes the next even face and an eleven-entry cap.
Neither is assumed by `two_ranked`.

## Scope

The strongest syntactic class proved here is Covered. It is an
inductively generated certificate, with no claim of a decision
procedure or maximality over all possible additions to the rules.

```lean
theorem script_ranked (p : Script .book S) (v : Valid (firstRow++S))
    (s : Stable (firstRow++S)) : Ranked (firstRow++S)
theorem bare_layer (n) (p : Script (.layer [] (3+2*n)) T)
    (v : Valid (Floor.bare n++T)) (s : Stable (Floor.bare n++T)) : Ranked (Floor.bare n++T)
theorem covered_ranked (p : Covered P) (v : Valid P) (s : Stable P) : Ranked P
theorem under_iff (v : Valid P) (s : Stable P) :
    Ranked P ↔ ∀ X,Under P X → Remaining X → Ranked X.dropLast → Ranked X
theorem general_iff :
    (∀ P,Valid P → Ranked P) ↔ ∀ X,Remaining X → Ranked X.dropLast → Ranked X
```

Here `Remaining X` asks for validity, stability, case M, failure of
Affine and failure of Covered. This specializes the existing
`general_i1_iff_transientClosure` and `ranked_iff_under` reductions
through their moving versions. In particular the local form uses
both Valid and Stable on the ambient pattern.

`OrbitScript` through `OrbitWitness` compile. `Script` has three
judgments for books starting at address two, blocks at j pointing to
i, and layers opening at i with a list of earlier aims. All constructors
are syntactic. A layer can concatenate with another, nest with its
starting aim retained, read a block at an older aim, or follow a block
with W7 or W8. A block can itself contain a child block or a translated
book. The marked W8 with an arbitrary pointer group has its own rule.
`bare_layer` permits every such top-level layer after arbitrarily many
bare pairs. `entry_script` shows that replay of just the seed gives W4.
`floor_script` and `first_script` check Floor.F and the restart family.

`Direct` adds the two-pair result, p_BO and the known short-prefix
theorem. `Covered` closes this under descent in Under and pulling back
through M. No rank premise occurs in this grammar. `general_iff` and
`under_iff` remove the covered cases from the exact moving frontier.

`small_gap` proves that base followed by (0,1,2,3,4)/2 and (2,4,5)/1
is valid and stable, with case M, a ranked prefix and no Direct
derivation. Here Affine already fails because the lower cut is 2.
`through_three` proves minimality by row count. The wide lane's
Five.first_ranked already ranks it. `clean_gap` gives a separate
clean width-six example with a moved name in a triple. Both exclusions
are for Direct. They do not show failure of rank or exclusion from
all possible proofs by descent.

`OrbitBorder` and `OrbitNine` prove that Direct holds on start tapes
exactly through k = 2. `three_gap` verifies the moving row over a ranked
prefix. Explicitly the first missed start tape is the five rows of
`tapeTwo` in the pin below followed by `([2,3,6,7],1)`. This is an
exclusion from Direct only. It leaves open membership in Covered.

`two_faces` proves the W6 and W8 part of the next zero-pair
block. `flight_two_iff` isolates exactly the Ready obligation for the W9
cap after those two faces. `nine_gap` checks the sample M at stage 2 of
k = 3. The copy of [3,6) is W5(6,9,10,11) followed by pairs targeting
10 and 11. The required level (6,9,10) starts with W8.
The `Sound.head` field requires W4, blocking a direct use of
`Rich.replay` at that level.

`OrbitCross` applies the floor lane's split_all and reduced to discharge
all six tests under the two-pair start and Rest under post.
The `linked` example is a valid G book
with a live link from 3 to 4, an unrelated root at 5 and an entry at 6.
Direct cannot parse it. A single M produces a script, so Covered ranks it.

## A literal obstruction even after descent and M pullback

Lean checks `outside_remaining` in OrbitOutside. This is the stronger
exclusion from Covered, including the descendant and pullback rules.
Here are all seven rows.

```
[0,1,2]                 /1
[0,1,2,3]               /1
[0,1,2,3,4]             /2
[0,1,2,3,4,5]           /3
[0,1,2,5,6]             /2
[0,1,2,3,4,5,6,7]       /3
[3,4,5,7,8]             /2
```

The six-row prefix is covered and ranked. Two M calls on the prefix
reach a script. The last row of the seven-row input instead sends
3 to 5 in the pointer at 4. The resulting pattern is a limit with the
eight-entry step-three row still present. By `outside_iff` ranking it
is equivalent to ranking, for every m, the first four rows followed
by 2^(m+1) shifted copies of rows 5 and 6.

The invariant is that below any Covered input, at every non-M
pattern, every row of its proper prefix with length at least 8 has
length at most twice the step plus one. The wide lane's
`Wide.M_iff` and `Wide.faces` show why. Ordinary copies retain the
length and step. All new completion rows have length twice their step
or one more, even with arbitrarily many insertions. Descending after
an M pullback adds only the M parent itself because its child retains
the proper prefix. This proves `Covered.invariant`. The limit child
above violates it. Seven is the first possible length for such a
violation in the immediate proper prefix by `early_regular`. There is
no global minimality claim for Covered.

```lean
theorem outside_remaining : Remaining outside ∧ Ranked outside.dropLast
theorem outside_iff : Ranked outside ↔ ∀ m,Ranked (demand m)
```

## What remains open

* At width eight the step-four face is available after an appropriate
  block with a saved aim. The step-three row above already escapes.
  The actual W9 exception under the two-pair start is ranked by descent.
  There is no general action for a nine-entry cap over a previous layer.
* A moved face can use `Double.call` when the copy starts at the saved
  level, the source is rich and the support permits the copy. These
  assumptions control both the predecessor history and the clearance
  after the move. Arbitrary moved names in earlier layers and arbitrary
  new levels created at faces are still missing.
* In `pair_complete` and `Stages.grow` the relevant predecessor chain
  adds one row. The shape invariant works for any insertion count.
  It supplies no rank action for several insertions or interacting
  completions. I have no proof covering all of AstraA9.G or all of
  AstraA8.Six. The examples separate the immediate rules from those
  classes. They do not exclude a stronger reduction for either class.

**Next step.** Generalize the leading-row requirement in Sound for
saved sites. I conjecture that one can allow a marked W8 seed with
the same predecessor as the W4 entry, carrying the marked history as
part of its evidence. At address 10 in `nine`, that predecessor is 9.
`mark_face` already proves the stem property, and `pair_complete`
only consults the predecessor at the retained entry. The open check
is preservation under all future substitutions, especially a second
replay of the seed. The goal for that check is `NineAction`, whose
equivalence to Flight 2 0 fixes exactly which contexts must be handled.

## Reproduction and verification

Bounded probe from the repository root

```sh
python3 -B lanes/astra/I1-completion/probe12.py
```

Using the repository's blp.py, the first limit appeared after 8 and
19 M calls for k = 2 and 3 respectively. For k = 4 the case was still
M after 20 calls. These observations guided the choice of cuts. All
rank results above are Lean proofs independent of the probe.

The following commands reuse the checkout's built imports, including
the other lanes. Only the new Orbit modules are rebuilt. Branch
`work/i1-recovery-20261212`. No commits or pushes.

```sh
cd lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
d=LogicUnity/Lanes/AstraA7
for i in World Copy Gap Child Stem View Model Sites Stock Replay Allows Attach Cuts Bind Cap Root Pair Mark Face Level Panel Two Axes Flight Script Books Scope Bounds Witness Border Nine Link Cross Shapes Invariant Outside; do
  echo "$i"
  lean -j3 -o ".lake/build/lib/lean/$d/Orbit$i.olean" "$d/Orbit$i.lean" || exit 1
done
lean -j3 ../lanes/astra/I1-completion/Audit12.lean
```

The final rebuild completed with no errors or warnings. The audit
reports 36 Orbit modules, 900 declarations, 591 theorem constants
and 9 private helpers. The source has 199 explicitly named theorem
statements. The higher count includes generated declarations.
Every owned declaration passed collectAxioms. The allowed set is
`propext`, `Classical.choice`, `Quot.sound`. The literal rank pin
uses those three only. No sorry, extra axiom or native_decide.
No failed experiments remain in the proof files.

## Lean statements

These are the theorem headers from the source files, with the proof
terms omitted. The links give the variable declarations and imports.
Selected definitions are included to make the hypotheses explicit.

### [OrbitWorld](../../../lean/LogicUnity/Lanes/AstraA7/OrbitWorld.lean)

```lean
structure Tail (b : ℕ) (f : ℕ → ℕ) : Prop where
  le : b≤f b
  up : ∀ x,b≤x → f x=x+(f b-b)

theorem Tail.after (a : Tail b f) (l : b≤c) : Tail c f

theorem Tail.add (a : Tail b f) (k) : f (b+k)=f b+k

theorem Tail.comp (a : Tail b f) (r : Tail (f b) g) : Tail b (g ∘ f)

theorem Tail.shift (b d) : Tail b (sh b d)

structure Map (w : World) (x y : w.Ctx) (h b : ℕ) (f : ℕ → ℕ) : Prop extends Tail b f where
  rel : w.mor x y f
  pos : w.top y<f h
  lt : f h<f b

theorem Map.comp (a : Map w x y h b f) (r : Map w y z (f h) (f b) g) :
    Map w x z h b (g ∘ f)

theorem Map.inner (a : Map w x y h b f) (bc : b<c) : Map w x y b c f

theorem Map.shift (hh : w.top x<h) (hb : h<b) (d) : Map w x x h b (sh b d)

def Moves (w : World) (A : Check w) (x : w.Ctx) (h b : ℕ) (D : Pat) :=
  0<D.length ∧ ∀ y f,Map w x y h b f →
    Clear (f h) (f b) (tr f D) ∧ A y (f h) (f b) (tr f D)

def Step (w : World) (A : Check w) (x : w.Ctx) (h b : ℕ) (D : Pat) :=
  ∀ U : Pat,w.real x U → U.length+1=b → Valid (U++D) → Stable (U++D) →
    ∃ q, Branch (U++D) q ∧ ∀ m,∃ E n, q m=U++copies b E (n+1) ∧ Moves w A x h b E

def Rules (w : World) (A : Check w) :=
  (∀ x h b,A x h b [pt h b]) ∧ ∀ x h b D,Step w A x h b D → A x h b D

def Red (w : World) (x : w.Ctx) (h b : ℕ) (D : Pat) :=
  ∀ A,Rules w A → A x h b D

abbrev Block (w : World) := Moves w (Red w)

theorem Red.step (q : Step w (Red w) x h b D) : Red w x h b D

theorem Moves.map (q : Moves w A x h b D) (a : Map w x y h b f) :
    Moves w A y (f h) (f b) (tr f D)

theorem Moves.get (q : Moves w A x h b D) (hh : w.top x<h) (hb : h<b) :
    Clear h b D ∧ A x h b D

theorem Moves.slide (q : Moves w A x h b D) (hh : w.top x<h) (hb : h<b) (d) :
    Moves w A x h (b+d) (tr (sh b d) D)

theorem single (q : ℕ → Pat) (a : Branch (U++D) q)
    (l : ∀ m,∃ E, q m=U++E ∧ Block w x h b E) :
    ∃ q, Branch (U++D) q ∧ ∀ m,∃ E n, q m=U++copies b E (n+1) ∧ Block w x h b E
```

### [OrbitCopy](../../../lean/LogicUnity/Lanes/AstraA7/OrbitCopy.lean)

```lean
theorem root_copy {j : ℕ} {Z : Pat} (a : Clear h b D) (hh : 2<h) (hb : h<b)
    (ad : U.length+1=b) (cut : b+D.length=c) (pre : U++D <+: Z)
    (v : Valid (Z++[row h b c j .root])) (s : Stable (Z++[row h b c j .root])) :
    Branch (Z++[row h b c j .root]) (fun _=>Z++D.map (mapRow (action h b j c)))

theorem point_copy {j : ℕ} {Z : Pat} (a : Clear h b D) (hh : 2<h) (hb : h<b)
    (ad : U.length+1=b) (cut : b+D.length=c) (pre : U++D <+: Z)
    (v : Valid (Z++[pointRow h b c i j])) (s : Stable (Z++[pointRow h b c i j])) :
    Branch (Z++[pointRow h b c i j]) (fun _=>Z++D.map (mapRow (action h b j i)))

theorem leading_call (y : Clear h b D) (k : 0<D.length) (hh : 2<h) (hb : h<b) (ad : U.length+1=b)
    (eq : b+D.length=c) (v : Valid (U++D++[Stages.pair h b c])) (s : Stable (U++D)) :
    Branch (U++D++[Stages.pair h b c]) (fun _=>U++D++tr (action h b c b) D)

theorem read (hb : 2<b) (ad : U.length+1=b) (v : Valid (U++(D++[pt b i]))) :
    Branch (U++(D++[pt b i])) (fun m=>U++copies b D (2^(m+1)))
```

### [OrbitGap](../../../lean/LogicUnity/Lanes/AstraA7/OrbitGap.lean)

```lean
theorem acted (q : Block w x h b D) (hh : w.top x<h) (hb : h<b) (bp : b≤p) (pj : p<j) :
    Block w x p j (tr (action h b j p) D)

theorem Moves.avoid {A : Check w} (q : Moves w A x i j E) (hi : w.top x< i) (ij : i<j)
    (cc : Clear h b D) (bi : b≤ i)
    (free : ∀ a,h<a → a<b → 2<a ∧
      ∀ f : ℕ → ℕ,(∀ u,u≠a → f u=u) → w.mor x x f) : Clear h b (D++E)

theorem free_above (hh : w.top x<h) (b) :
    ∀ a,h<a → a<b → 2<a ∧ ∀ f : ℕ → ℕ,(∀ u,u≠a → f u=u) → w.mor x x f
```

### [OrbitChild](../../../lean/LogicUnity/Lanes/AstraA7/OrbitChild.lean)

```lean
theorem join (q : Block w x h b D) (r : Moves w (ParentTest w) x b i E) (ad : b+D.length=i) :
    Block w x h b (D++E)

theorem joinMany (q : Block w x h b D) (r : Moves w (ParentTest w) x b i E)
    (ad : b+D.length=i) (hi : w.top x<b) (n) : Block w x h b (D++copies i E n)

theorem parent_rules (per : Persistent w) : Rules w (ParentTest w)

theorem child (per : Persistent w) (q : Block w x h b D) (r : Block w x b i E)
    (ad : b+D.length=i) : Block w x h b (D++E)
```

### [OrbitStem](../../../lean/LogicUnity/Lanes/AstraA7/OrbitStem.lean)

```lean
theorem Over.comp (a : Over w x y h b c f) (r : Over w y z (f h) (f b) (f c) g) :
    Over w x z h b c (g ∘ f)

theorem Over.inner (a : Over w x y h b c f) (ci : c< i) : Map w x y c i f

theorem Map.over (a : Map w x y h b f) (bc : b<c) : Over w x y h b c f

theorem Stem.map (q : Stem w x h b c S) (a : Over w x y h b c f) :
    Stem w y (f h) (f b) (f c) (tr f S)

theorem Stem.get (q : Stem w x h b c S) (u : Block w x h b D) (ad : b+D.length=c) :
    Block w x h b (D++S)

theorem Stem.iterate (q : Stem w x h b c S) (u : Block w x h b D) (ad : b+D.length=c)
    (hh : w.top x<h) (hb : h<b) (n) : Block w x h b (D++copies c S n)

theorem Stem.extend (q : Stem w x h b c S) (r : Moves w (AtStem w) x c i E)
    (ad : c+S.length=i) : Stem w x h b c (S++E)

theorem Stem.many (q : Stem w x h b c S) (r : Moves w (AtStem w) x c i E)
    (ad : c+S.length=i) (hc : w.top x<c) (n) : Stem w x h b c (S++copies i E n)

theorem stem_rules (per : Persistent w) : Rules w (AtStem w)

theorem Stem.child (per : Persistent w) (q : Stem w x h b c S) (r : Block w x c i E)
    (ad : c+S.length=i) : Stem w x h b c (S++E)
```

### [OrbitView](../../../lean/LogicUnity/Lanes/AstraA7/OrbitView.lean)

```lean
structure Projects (w v : World) (R : w.Ctx → v.Ctx → Prop) : Prop where
  size : ∀ {x y}, R x y → w.top x ≤ v.top y
  real : ∀ {x y P}, R x y → v.real y P → w.real x P
  back : ∀ {x y y' f}, R x y → v.mor y y' f → ∃ x', w.mor x x' f ∧ R x' y'

def View (w : World) (x : w.Ctx) (v : World) (y : v.Ctx) :=
  ∃ R,Projects w v R ∧ R x y

theorem View.refl (w : World) (x) : View w x w x

theorem View.trans (a : View w x v y) (b : View v y u z) : View w x u z

theorem View.back {y' : v.Ctx} (a : View w x v y) (b : v.mor y y' f) :
    ∃ x',w.mor x x' f ∧ View w x' v y'

theorem View.size (a : View w x v y) : w.top x ≤ v.top y

theorem View.real (a : View w x v y) (b : v.real y P) : w.real x P

theorem View.moves (a : View w x v y) (k : Moves w (Project w v) x h b D) :
    Block v y h b D

theorem project_rules (w v : World) : Rules w (Project w v)

theorem View.block (a : View w x v y) (k : Block w x h b D) : Block v y h b D
```

### [OrbitModel](../../../lean/LogicUnity/Lanes/AstraA7/OrbitModel.lean)

```lean
structure Model where
  top : Index → ℕ
  real : Index → Pat → Prop
  mor : Index → Index → (ℕ → ℕ) → Prop
  high : ∀ x,2≤top x
  fix : ∀ {x f},(∀ u,u≤top x → f u=u) → mor x x f
  comp : ∀ {x y z f g},mor x y f → mor y z g → mor x z (g ∘ f)
  per : ∀ x U V,real x U → U <+: V → real x V

theorem visit_view (per : Persistent w) (x : w.Ctx) (p : Index) :
    View w (visit w x p) (sample per x).world p

theorem reflect_moves {per : Persistent w} {p : Index}
    (q : Moves (sample per x).world (Original per x) p h b D) :
    Block w (visit w x p) h b D

theorem original_rules (per : Persistent w) (x : w.Ctx) :
    Rules (sample per x).world (Original per x)

theorem reflect_red (per : Persistent w) (x : w.Ctx)
    (q : Red (sample per x).world [] h b D) : Red w x h b D
```

### [OrbitSites](../../../lean/LogicUnity/Lanes/AstraA7/OrbitSites.lean)

```lean
theorem Site.ord (l : Site) : l.h<l.b ∧ l.b<l.c ∧ 2≤l.c

theorem Across.comp (a : Across l o f) (r : Across o p' g) : Across l p' (g ∘ f)

theorem Across.fixed (l : Site) (t : ∀ x,x≤l.c → f x=x) : Across l l f

theorem arena_per : Persistent arena

theorem prior_view (d : Deck) : View d.M.world d.x arena (Site.up d)

theorem site_free (l : Site) :
    ∀ a,l.h<a → a<l.b → 2<a ∧ ∀ f : ℕ → ℕ,(∀ u,u≠a → f u=u) → arena.mor l l f
```

### [OrbitStock](../../../lean/LogicUnity/Lanes/AstraA7/OrbitStock.lean)

```lean
def Ready : Site → Pat → Prop
  | .start,S => Valid (firstRow++S) → Stable (firstRow++S) → Ranked (firstRow++S)
  | .up d,S => ∀ D : Pat,d.b+D.length=d.c → Block d.M.world d.x d.h d.b D →
      Red d.M.world d.x d.h d.b (D++S)

structure Sound (l : Site) (S : Pat) : Prop where
  head : [Stages.pair l.h l.b l.c] <+: S
  safe : Clear l.h l.b S
  high : ∀ t∈S,suitable t.1=true → l.c≤gapHi t
  ready : Ready l S

def Rich (l : Site) (S : Pat) :=
  ∀ o f,Across l o f → Tail l.c f → Sound o (tr f S)

theorem Rich.get (q : Rich l S) : Sound l S

theorem Rich.pos (q : Rich l S) : 0<S.length

theorem Rich.map (q : Rich l S) (a : Across l o f) (k : Tail l.c f) : Rich o (tr f S)

theorem Rich.stem (q : Rich (.up z) S) : Stem z.M.world z.x z.h z.b z.c S

theorem ready_step
    (step : ∀ V : Pat,l.real V → V.length+1=l.c → Valid (V++S) → Stable (V++S) →
      ∃ q,Branch (V++S) q ∧ ∀ m,∃ E,q m=V++E ∧ Rich l E) :
    Ready l S

theorem rowNode_map (a : Across l o f) (t : Tail j f) :
    tr f [rowNode l i j]=[rowNode o (f i) (f j)]

theorem site_node (l : Site) (i j) : Block arena l i j [rowNode l i j]
```

### [OrbitReplay](../../../lean/LogicUnity/Lanes/AstraA7/OrbitReplay.lean)

```lean
theorem save_map (a : Across l o f) (hi : l.c< i) (ij : i<j) (u : o.c<f i)
    (v : f i<f j) (t : Tail j f) (jk : j<k) :
    let e := save o u v (show f j<f k from by have := t.up k jk.le;have := t.le;omega)
    Across l (.up e) (f ∘ substAt l i j k) ∧ Tail l.c (f ∘ substAt l i j k)

theorem Rich.replay (q : Rich l S) (hi : l.c< i) (ij : i<j)
    (z : Block arena l i j D) (cut : j+D.length=k) :
    Block arena l i j (D++tr (substAt l i j k) S)
```

### [OrbitAllows](../../../lean/LogicUnity/Lanes/AstraA7/OrbitAllows.lean)

```lean
def Allows (K : Env) (l : Site) (L : List ℕ) (i : ℕ) (T : Pat) :=
  0<T.length ∧ ∀ o f,Across l o f → Tail i f → o.c<f i → (∀ a∈L,f a<f i) →
    ∀ S : Pat,o.c+S.length=f i → K o (L.map f) S → Sound o (S++tr f T)

def levels : ℕ → Env
  | 0 => fun l L S=>L=[] ∧ Rich l S
  | n+1 => push (levels n)

abbrev Layer := Allows (levels 0)

theorem Allows.map (q : Allows K l L i T) (a : Across l o f) (t : Tail i f) :
    Allows K o (L.map f) (f i) (tr f T)

theorem Allows.apply (q : Allows K l L i T) (ci : l.c< i) (low : ∀ a∈L,a< i)
    (ad : l.c+S.length=i) (k : K l L S) : Sound l (S++T)

theorem Allows.join (q : Allows (push K) l (i::L) j E)
    (s : Allows K l L i T) (ad : i+T.length=j) : Allows K l L i (T++E)

theorem Allows.more (q : Allows (levels n) l L i T) (ad : l.c+S.length=i) (k : levels n l L S) :
    levels n l L (S++T)

theorem levels.rich (k : levels n l L S) : Rich l S

theorem Allows.slide (q : Allows K l L i T) (ci : l.c< i) (low : ∀ a∈L,a< i) (d) :
    Allows K l L (i+d) (tr (sh i d) T)

theorem levels_usable (n) : Usable (levels n)

theorem Usable.push (u : Usable K) : Usable (Orbit.push K)

theorem Allows.repeat (u : Usable K) (q : Allows K l L i T) (ci : l.c< i) (low : ∀ a∈L,a< i)
    (ad : l.c+S.length=i) (k : K l L S) (m) : K l L (S++copies i T m)
```

### [OrbitAttach](../../../lean/LogicUnity/Lanes/AstraA7/OrbitAttach.lean)

```lean
theorem Allows.extend (ok : Usable K) (q : Allows K l L i T) (u : Moves arena Attach l i j E)
    (ad : i+T.length=j) : Allows K l L i (T++E)

theorem Allows.many (ok : Usable K) (q : Allows K l L i T) (u : Moves arena Attach l i j E)
    (ad : i+T.length=j) (ci : l.c< i) (k) : Allows K l L i (T++copies j E k)

theorem attach_rules : Rules arena Attach

theorem Allows.child (ok : Usable K) (q : Allows K l L i T) (u : Block arena l i j E)
    (ad : i+T.length=j) : Allows K l L i (T++E)

theorem levels.receive (y : levels n l L S) (m : i∈L) (eq : l.c+S.length=j)
    (u : Block arena l i j E) : Rich l (S++E)
```

### [OrbitCuts](../../../lean/LogicUnity/Lanes/AstraA7/OrbitCuts.lean)

```lean
theorem Double.rule (r : Double l i j k n t) (ci : l.c< i) (jk : j<k) (kn : k<n) :
    AstraA9.Action t (AstraA9.twoDom l.h l.b l.c) (substAt l j k n)

theorem Double.call (r : Double l i j k n t) (ci : l.c< i) (jk : j<k) (kn : k<n)
    (q : Rich l S) (ad : V.length+1=l.c) (eq : l.c+S.length=i)
    (u : V++S <+: P) (v : Valid (P++[t])) (s : Stable (P++[t])) (ca : Raw.case (P++[t])=.M) :
    M (P++[t])=some (P++tr (substAt l j k n) S)

theorem ready_internal (q : Rich l S) (lo : 2≤cutLo t)
    (next : ∀ V : Pat,V.length+1=l.c → Valid (V++S++[t]) → Stable (V++S++[t]) →
      Raw.case (V++S++[t])=.M → ∃ E,M (V++S++[t])=some (V++E) ∧ Rich l E) :
    Ready l (S++[t])
```

### [OrbitBind](../../../lean/LogicUnity/Lanes/AstraA7/OrbitBind.lean)

```lean
theorem levels.source (y : levels n l L S) (m : i∈L) :
    l.c< i ∧ ∃ A,A <+: S ∧ l.c+A.length=i ∧ Rich l A

def Bound (n : ℕ) : Env
  | l,k::j::L,S => l.c<k ∧ (∀ a∈j::L,a<k) ∧ ∃ A D,S=A++D ∧ l.c+A.length=k ∧
      levels n l (j::L) A ∧ Block arena l j k D
  | _,_,_ => False

theorem Allows.bind (q : Allows (Bound n) l (k::j::L) i T)
    (d : Block arena l j k D) (ad : k+D.length=i) :
    Allows (levels n) l (j::L) k (D++T)

theorem bound_usable (n) : Usable (push (Bound n))

theorem Bound.extend (y : Bound n l (k::j::L) S) (ad : l.c+S.length=i)
    (q : Allows (Bound n) l (k::j::L) i T) : Rich l (S++T)

theorem Bound.rich (y : Bound n l (k::j::L) S) : Rich l S
```

### [OrbitCap](../../../lean/LogicUnity/Lanes/AstraA7/OrbitCap.lean)

```lean
theorem Double.sound (r : Double l i j k m t) (y : Bound n l (k::j::L) S)
    (ad : l.c+S.length=m) (mem : i∈j::L) : Sound l (S++[t])

theorem cap (l : Site) (n i k m L) :
    Allows (Bound n) l (k::i::L) m [capRow l i k m]

theorem face_action (l : Site) (n i j k m L) :
    Allows (Bound n) l (k::j::i::L) m [faceRow l i j k m]

theorem read_cap (l : Site) (n i k L) :
    Allows (levels n) l (i::L) k [rowNode l i k,capRow l i k (k+1)]
```

### [OrbitRoot](../../../lean/LogicUnity/Lanes/AstraA7/OrbitRoot.lean)

```lean
theorem seed (l : Site) : Rich l [Stages.pair l.h l.b l.c]

theorem root_sound (q : Rich l S) (ad : l.c+S.length=i) : Sound l (S++[rowRoot l i])

theorem root (l : Site) (n L i) : Allows (levels n) l L i [rowRoot l i]
```

### [OrbitPair](../../../lean/LogicUnity/Lanes/AstraA7/OrbitPair.lean)

```lean
theorem pair_copy (xy : x<y) (yz : y<z) (zi : z< i) (sz : 2≤z) (e : P.length+1=i) :
    copied (P++[w5 x y z i]++[w4 z i (i+1)]) =
      some (P++[w5 x y z i]++[w5 x y i (i+1)])

theorem pair_complete (mem : ∃ H D,P=H++[w4 x y z]++D ∧ H.length+1=z) (yz : y<z) (zi : z< i) (sz : 2≤z) (e : P.length+1=i) :
    let U := P++[w5 x y z i]
    fullcomp (U++[w5 x y i (i+1)]) (U.length+1) =
      AstraA9.frame P x y z i++[w7 x y z i]

theorem pair (l : Site) (n L i) : Allows (levels n) l L i (duo l i)
```

### [OrbitMark](../../../lean/LogicUnity/Lanes/AstraA7/OrbitMark.lean)

```lean
theorem marked_per : Persistent marked

theorem mark_view (x : Mark) : View arena x.site marked x

theorem marked_free (x : Mark) :
    ∀ a,x.site.h<a → a<x.site.b → 2<a ∧
      ∀ f : ℕ → ℕ,(∀ u,u≠a → f u=u) → marked.mor x x f

theorem mark_extend (q : Allows (levels 1) x.site [x.aim] i T)
    (u : Moves marked OnMark x i j E) (ad : i+T.length=j) :
    Allows (levels 1) x.site [x.aim] i (T++E)

theorem mark_many (q : Allows (levels 1) x.site [x.aim] i T)
    (u : Moves marked OnMark x i j E) (ad : i+T.length=j) (hi : x.aim< i) (k) :
    Allows (levels 1) x.site [x.aim] i (T++copies j E k)

theorem mark_rules : Rules marked OnMark

theorem mark_child (q : Allows (levels 1) x.site [x.aim] i T)
    (u : Block marked x i j E) (ad : i+T.length=j) :
    Allows (levels 1) x.site [x.aim] i (T++E)
```

### [OrbitFace](../../../lean/LogicUnity/Lanes/AstraA7/OrbitFace.lean)

```lean
theorem mark_replay (q : Rich x.site S) (hi : x.aim< i) (ij : i<j)
    (z : Block marked x i j D) (cut : j+D.length=k) :
    Block marked x i j (D++tr (substAt x.site i j k) S)

theorem mark_face (x : Mark) (i j k) :
    Stem marked x i j k [faceRow x.site x.aim i j k]
```

### [OrbitLevel](../../../lean/LogicUnity/Lanes/AstraA7/OrbitLevel.lean)

```lean
theorem here (per : Persistent w) (l : Level w) : View w l.prev w.push l

theorem read_level (per : Persistent w) (l : Level w) (ci : l.c< i) (ij : i<j) :
    Red w.push l i j [pointRow l.h l.b l.c i j]

theorem node (per : Persistent w) (l : Level w) (i j) :
    Block w.push l i j [pointRow l.h l.b l.c i j]

theorem free_level (l : Level w) :
    ∀ a,l.h<a → a<l.b → 2<a ∧ ∀ f : ℕ → ℕ,(∀ u,u≠a → f u=u) → w.push.mor l l f
```

### [OrbitPanel](../../../lean/LogicUnity/Lanes/AstraA7/OrbitPanel.lean)

```lean
theorem Panel.map (q : Panel w l i T) (r : w.push.mor l m' f) (a : Tail i f) (_hi : m'.c<f i) :
    Panel w m' (f i) (tr f T)

theorem Panel.get (q : Panel w l i T) (t : Stem w l.prev l.h l.b l.c S)
    (ad : l.c+S.length=i) : Stem w l.prev l.h l.b l.c (S++T)

theorem Panel.shift (q : Panel w l i T) (ci : l.c< i) (d) :
    Panel w l (i+d) (tr (sh i d) T)

theorem Panel.iterate (q : Panel w l i T) (t : Stem w l.prev l.h l.b l.c S)
    (ad : l.c+S.length=i) (n) : Stem w l.prev l.h l.b l.c (S++copies i T n)

theorem Panel.extend (q : Panel w l i T) (y : Moves w.push (AtPanel w) l i j E)
    (ad : i+T.length=j) : Panel w l i (T++E)

theorem Panel.many (q : Panel w l i T) (y : Moves w.push (AtPanel w) l i j E)
    (ad : i+T.length=j) (ci : l.c< i) (n) : Panel w l i (T++copies j E n)

theorem panel_rules (w : World) : Rules w.push (AtPanel w)

theorem Panel.child (q : Panel w l i T) (y : Block w.push l i j E) (ad : i+T.length=j) :
    Panel w l i (T++E)

theorem panel_root (per : Persistent w) (l : Level w) (i) :
    Panel w l i [translated l.h l.b l.c i]

theorem panel_group (per : Persistent w) (l : Level w) (k) :
    Panel w l (l.c+1) (groupRows l.h l.b l.c k)

theorem group_map (k) (a : Tail c f) :
    tr f (groupRows h b c k)=groupRows (f h) (f b) (f c) k
```

### [OrbitTwo](../../../lean/LogicUnity/Lanes/AstraA7/OrbitTwo.lean)

```lean
theorem ribbon_stem (x : Mark) (j k n m) : Stem marked x j k n (ribbon x j k n m)

theorem ribbon_block (x : Mark) (j k m) :
    Block marked x j k ([rowNode x.site j k]++ribbon x j k (k+1) m)

theorem restart_layer (l : Site) (i) :
    Layer l [] i (duo l i++[rowNode l i (i+2),capRow l i (i+2) (i+3)])

theorem restart_literal (i) : Layer .start [] i (restart i)

theorem first_layer (k) :
    Layer .start [] 3 (restart 3++initialRows 5 7 k)

theorem first_rich (m) :
    Rich .start ([Stages.pair 0 1 2]++(restart 3++initialRows 5 7 (2^(m+1))))

theorem first_ranked (m) : Ranked (first m)

theorem two_ranked : Ranked (Stages.startTape 2)

theorem remainders (N) : Remainder N

theorem frontiers (N) : FrontierTest N
```

### [OrbitAxes](../../../lean/LogicUnity/Lanes/AstraA7/OrbitAxes.lean)

```lean
inductive Axes (l : Site) : ℕ → List ℕ → Row → ℕ → Prop
  | nil : Axes l 0 [] [l.h,l.b] l.c
  | add {j : ℕ} {L : List ℕ} {A : Row} {b : ℕ} (i : ℕ) : Axes l j L A b → Axes l (j+1) (i::L) (A++[b]) i

theorem Axes.map (p : Axes l j L A b) (a : Across l o f) :
    Axes o j (L.map f) (A.map f) (f b)

theorem Axes.data (p : Axes l j L A b) (y : levels j l L S)
    (h : l.c< i) (low : ∀ u∈L,u< i) :
    A.length=j+2 ∧ (∀ u∈A,u<b) ∧ l.c≤b ∧ b< i

theorem stage_map (A : Row) (a : Tail i f) (j q) :
    tr f (Stages.block A b i j q)=Stages.block (A.map f) (f b) (f i) j q

def Flight (j q : ℕ) := ∀ l L A b i,Axes l j L A b →
  Allows (levels j) l L i (Stages.block A b i j q)

theorem flight_zero : Flight 0 0

theorem flight_one : Flight 1 0
```

### [OrbitFlight](../../../lean/LogicUnity/Lanes/AstraA7/OrbitFlight.lean)

```lean
theorem grow_sound (p : Flight j q) (u : Flight (j+1) q) (ax : Axes l j L A b)
    (y : levels j l L S) (hi : l.c< i) (low : ∀ x∈L,x< i) (e : l.c+S.length=i) :
    Sound l (S++Stages.block A b i j (q+1))

theorem flight_step (p : Flight j q) (u : Flight (j+1) q) : Flight j (q+1)

theorem flights (need : ∀ j,2≤j → j≤k → Flight j 0) (bound : j+q≤k) :
    Flight j q

theorem start_of_flight (h : Flight 0 k) : Ranked (Stages.startTape k)

theorem start_ranked (k) (need : ∀ j,2≤j → j≤k → Flight j 0) :
    Ranked (Stages.startTape k)
```

### [OrbitScript](../../../lean/LogicUnity/Lanes/AstraA7/OrbitScript.lean)

```lean
theorem Allows.follow (p : Allows (levels n) l L i D) (q : Allows (levels n) l L j E)
    (ad : i+D.length=j) : Allows (levels n) l L i (D++E)

theorem allows_block (n) (m : i∈L) (d : Block arena l i j D) :
    Allows (levels n) l L j D

inductive Role where
  | book
  | block (i j : ℕ)
  | layer (L : List ℕ) (i : ℕ)

inductive Script : Role → Pat → Prop
  | seed : Script book [Stages.pair 0 1 2]
  | extend {S T : Pat} : Script book S → Script (.layer [] (2+S.length)) T → Script book (S++T)
  | node {i j : ℕ} : Script (.block i j) [rowNode .start i j]
  | child {i j : ℕ} {D E : Pat} : Script (.block i j) D → Script (.block j (j+D.length)) E → Script (.block i j) (D++E)
  | replay {i j : ℕ} {D S : Pat} : 2< i → i<j → Script (.block i j) D → Script book S →
      Script (.block i j) (D++tr (substAt .start i j (j+D.length)) S)
  | root {i : ℕ} {L : List ℕ} : Script (.layer L i) [rowRoot .start i]
  | pair {i : ℕ} {L : List ℕ} : Script (.layer L i) (duo .start i)
  | read {i j : ℕ} {L : List ℕ} {D : Pat} : i∈L → Script (.block i j) D → Script (.layer L j) D
  | cap {i j : ℕ} {L : List ℕ} {D : Pat} : Script (.block i j) D →
      Script (.layer (i::L) j) (D++[capRow .start i j (j+D.length)])
  | face {i j k : ℕ} {L : List ℕ} {D : Pat} : Script (.block j k) D →
      Script (.layer (j::i::L) k) (D++[faceRow .start i j k (k+D.length)])
  | ribbon {i j k m : ℕ} {T : Pat} : 2< i → Script (.layer [i] j) T → k=j+T.length →
      Script (.layer [i] j) (T++([rowNode .start j k,faceRow .start i j k (k+1)]++
        groupRows j k (k+1) m))
  | seq {i : ℕ} {L : List ℕ} {E T : Pat} : Script (.layer L i) T → Script (.layer L (i+T.length)) E → Script (.layer L i) (T++E)
  | nest {i : ℕ} {L : List ℕ} {E T : Pat} : Script (.layer L i) T → Script (.layer (i::L) (i+T.length)) E →
      Script (.layer L i) (T++E)

theorem Script.sound {a : Role} (p : Script a S) : Means a S

theorem script_ranked (p : Script .book S) (v : Valid (firstRow++S))
    (s : Stable (firstRow++S)) : Ranked (firstRow++S)
```

### [OrbitBooks](../../../lean/LogicUnity/Lanes/AstraA7/OrbitBooks.lean)

```lean
theorem bare_len (k) : (Named.pairs 3 k).length=2*k

theorem bare_script (n) : Script .book ([Stages.pair 0 1 2]++Named.pairs 3 n)

theorem bare_layer (n) (p : Script (.layer [] (3+2*n)) T)
    (v : Valid (Floor.bare n++T)) (s : Stable (Floor.bare n++T)) : Ranked (Floor.bare n++T)

theorem first_script (m) :
    Script .book ([Stages.pair 0 1 2]++(restart 3++initialRows 5 7 m))

theorem floor_script : ∃ S,Floor.F=firstRow++S ∧ Script .book S

theorem entry_script (hi : 2< i) (ij : i<j) (d : Script (.block i j) D) :
    Script (.block i j) (D++[Stages.pair i j (j+D.length)])
```

### [OrbitScope](../../../lean/LogicUnity/Lanes/AstraA7/OrbitScope.lean)

```lean
def Direct (P : Pat) : Prop :=
  (∃ S,P=firstRow++S ∧ Script .book S) ∨ P=Stages.startTape 2 ∨ P=Named.bo ∨
    ∀ r∈P.dropLast,r.1.length≤4

theorem direct_ranked (p : Direct P) (v : Valid P) (s : Stable P) : Ranked P

inductive Covered : Pat → Prop
  | direct {P : Pat} : Direct P → Covered P
  | descend {P Q : Pat} : Valid P → Stable P → Covered P → Under P Q → Covered Q
  | pull {P Q : Pat} : Raw.case P=.M → M P=some Q → Covered Q → Covered P

theorem covered_ranked (p : Covered P) (v : Valid P) (s : Stable P) : Ranked P

def Remaining (X : Pat) := Valid X ∧ Stable X ∧ Raw.case X=.M ∧ ¬ Affine X ∧ ¬ Covered X

theorem under_iff (v : Valid P) (s : Stable P) :
    Ranked P ↔ ∀ X,Under P X → Remaining X → Ranked X.dropLast → Ranked X

theorem general_iff :
    (∀ P,Valid P → Ranked P) ↔ ∀ X,Remaining X → Ranked X.dropLast → Ranked X
```

### [OrbitBounds](../../../lean/LogicUnity/Lanes/AstraA7/OrbitBounds.lean)

```lean
def BandRow (r : R) : Prop :=
  4≤r.1.length ∧ r.1.length≤8 ∧ ((r.1.length=6 → r.2=3) ∧ (8≤r.1.length → r.1.length≤2*r.2+1))

theorem BandRows.cat (a : BandRows S) (b : BandRows T) : BandRows (S++T)

theorem BandRows.tr (a : BandRows S) (f) : BandRows (Uniform.tr f S)

theorem rows_band (h b c i) (w : RawPairWords.Word) : BandRows (rows h b c i w)

theorem Script.band {a : Role} (p : Script a S) : BandRows S

theorem direct_band (d : Direct P) (long : ¬∀ r∈P.dropLast,r.1.length≤4)
    (bo : P≠Named.bo) : BandRows (P.drop 1)
```

### [OrbitWitness](../../../lean/LogicUnity/Lanes/AstraA7/OrbitWitness.lean)

```lean
theorem through_three (v : Valid P) (n : P.length≤3) : Direct P

def small : Pat := base++[([0,1,2,3,4],2),([2,4,5],1)]

theorem small_gap : Valid small ∧ Stable small ∧ Raw.case small=.M ∧ ¬Affine small ∧
    Ranked small.dropLast ∧ ¬Direct small ∧ Ranked small

def cleanGap : Pat := base++[([0,1,2,3,4],2),([3,4,5],1),([3,4,5,6],1)]

theorem clean_gap : AstraA8.Six cleanGap ∧ Stable cleanGap ∧ Raw.case cleanGap=.M ∧ ¬Affine cleanGap ∧
    Ranked cleanGap.dropLast ∧ ¬Direct cleanGap
```

### [OrbitBorder](../../../lean/LogicUnity/Lanes/AstraA7/OrbitBorder.lean)

```lean
theorem row_no_second (a : RawPairWords.L) (h b c i) : row h b c i a≠secondPair

theorem rows_no_second (h b c i) (w : RawPairWords.Word) :
    secondPair ∉ rows h b c i w

theorem Script.no_second {a : Role} (p : Script a S) : secondPair ∉ S

theorem start_direct_iff (k) : Direct (Stages.startTape k) ↔ k≤2
```

### [OrbitNine](../../../lean/LogicUnity/Lanes/AstraA7/OrbitNine.lean)

```lean
theorem three_gap : Valid (Stages.startTape 3) ∧ Stable (Stages.startTape 3) ∧
    Raw.case (Stages.startTape 3)=.M ∧ ¬Affine (Stages.startTape 3) ∧
    Ranked (Stages.startTape 3).dropLast ∧ ¬Direct (Stages.startTape 3)

theorem nine_gap :
    nine=nine.dropLast++[([0,1,2,3,6,9,10,11,12],4)] ∧
    Valid nine ∧ Stable nine ∧ Raw.case nine=.M ∧ ¬Affine nine ∧ ¬Direct nine ∧
    M nine=some (nine.dropLast++[([6,9,10,11,12],2),([10,11,12,13],1),([10,11,13,14],1)])

theorem two_faces (l : Site) (i j k) :
    Allows (levels 2) l [j,i] k (Stages.evens [l.h,l.b,l.c,i] j k 2)

def NineAction := ∀ (l : Site) (i j k : ℕ) (S : Pat),levels 2 l [j,i] S →
  l.c+S.length=k → Ready l (S++Stages.block [l.h,l.b,l.c,i] j k 2 0)

theorem nine_sound (h : NineAction) (y : levels 2 l [j,i] S)
    (ad : l.c+S.length=k) : Sound l (S++Stages.block [l.h,l.b,l.c,i] j k 2 0)

theorem flight_two (h : NineAction) : Flight 2 0

theorem flight_two_iff : Flight 2 0 ↔ NineAction

theorem stage_two_prefix (h : NineAction) : Ranked nine

theorem three_of_actions (h : NineAction) (g : Flight 3 0) :
    Ranked (Stages.startTape 3)
```

### [OrbitLink](../../../lean/LogicUnity/Lanes/AstraA7/OrbitLink.lean)

```lean
def linked : Pat := base++[w5 0 1 2 3,w6 0 1 2 3 4,w5 0 1 2 5,w4 3 4 6]

theorem Links.cat (d : Links D) (e : Links E) : Links (D++E)

theorem clear_link (h : w5 0 1 2 5∉D) (a : r≠w5 0 1 2 5) : GoodLink r D

theorem rows_links (h b c i) (w : RawPairWords.Word) : Links (rows h b c i w)

theorem Script.links {a : Role} (p : Script a S) :
    Links S ∧ (∀ i j,a=.block i j → w5 0 1 2 5∉S)
```

### [OrbitCross](../../../lean/LogicUnity/Lanes/AstraA7/OrbitCross.lean)

```lean
theorem link_book : Book linked

theorem link_gap : Valid linked ∧ G linked ∧ Stable linked ∧ Raw.case linked=.M ∧
    ¬Affine linked ∧ Ranked linked.dropLast ∧ ¬Direct linked

theorem link_covered : Covered linked

theorem link_ranked : Ranked linked

theorem floor_closure : AstraA9.SmallClosure ∧ AstraA9.CapClosure

theorem tape_tests : ∀ c,AstraA9.Tape.Test c

theorem tape_rest : AstraA9.Tape.Rest

theorem under_two_ranked (u : Under (Stages.startTape 2) P) : Ranked P
```

### [OrbitShapes](../../../lean/LogicUnity/Lanes/AstraA7/OrbitShapes.lean)

```lean
def Usual (r : R) := 8≤r.1.length → r.1.length≤2*r.2+1

def RegularRows (P : Pat) := ∀ t∈P,Usual t

theorem RegularRows.append (p : RegularRows P) (q : RegularRows Q) :
    RegularRows (P++Q)

theorem RegularRows.map (p : RegularRows P) (f) : RegularRows (P.map (mapRow f))

theorem RegularRows.repeat (p : RegularRows P) (i k) : RegularRows (copies i P k)

theorem regular_faces (u : RowAt i r) (a : suitable r.1=true) (T : Row) :
    RegularRows (compBlock r i T)

theorem RegularRows.expand (p : RegularRows P) (v : Valid P) (le : k≤P.length)
    (d : RegularRows D) : RegularRows (Wide.expand P k D)

theorem regular_call (p : RegularRows P.dropLast) (v : Valid P)
    (s : StepR rawStep Q P) : RegularRows Q
```

### [OrbitInvariant](../../../lean/LogicUnity/Lanes/AstraA7/OrbitInvariant.lean)

```lean
theorem regular_pre (p : RegularRows P.dropLast) (b : Q <+: P) :
    RegularRows Q.dropLast

theorem Direct.regular (d : Direct P) : RegularRows P.dropLast

theorem Direct.under (d : Direct P) (v : Valid P) (s : Stable P) :
    ∀ X,Under P X → RegularRows X.dropLast

theorem pull_under (v : Valid P) (s : Stable P) (c : Raw.case P=.M) (h : M P=some Q) :
    ∀ X,Under P X → X=P ∨ Under Q X

theorem Covered.invariant (p : Covered P) (v : Valid P) (s : Stable P) :
    ∀ X,Under P X → Raw.case X≠.M → RegularRows X.dropLast
```

### [OrbitOutside](../../../lean/LogicUnity/Lanes/AstraA7/OrbitOutside.lean)

```lean
theorem early_regular (v : Valid P) (n : P.length≤6) : RegularRows P.dropLast

def lowerEight : R := ([0,1,2,3,4,5,6,7],3)

def four : Pat := base++[rt 3,pt 3 4]

def before : Pat := four++[rt 5,lowerEight]

def outside : Pat := before++[([3,4,5,7,8],2)]

def target : Pat := before++[pt 5 7]

theorem before_covered : Covered before

theorem before_ranked : Ranked before

theorem outside_call : Raw.case outside=.M ∧ M outside=some target ∧ Raw.case target=.limit

theorem outside_remaining : Remaining outside ∧ Ranked outside.dropLast

def demand (m : ℕ) := four++RawTransientClosure.copies 5 [rt 5,lowerEight] (2^(m+1))

theorem outside_iff : Ranked outside ↔ ∀ m,Ranked (demand m)
```

### [Literal pin](Audit12.lean)

```lean
def tapeTwo : Pat :=
  [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([2,3,4,5],1),([2,3,5,6],1)]

theorem literal : tapeTwo = Stages.startTape 2
theorem tapeTwo_has_rank : ∃ α, HasRankRaw tapeTwo α
```
