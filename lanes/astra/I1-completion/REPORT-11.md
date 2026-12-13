# I1-completion, eleventh run

**Lean proves rank existence for p_BO.** Import [ParamBO.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamBO.lean) for the main result or [ParamCross.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamCross.lean) for all 16 modules. The namespace is `LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param`.

```lean
theorem bo_ranked : Ranked Named.bo
theorem floor_ranked : Ranked Floor.F
```

The target is exactly `LogicUnity.CrossRepo.RawMacroLeaves.Ranked LogicUnity.Lanes.AstraA.Named.bo`. It means that some ordinal α satisfies Qi's literal `HasRankRaw` relation, with every limit index m+1. The proof gives no identification of α. The two-pair start tape, p_init, general I-1 and the full Lineages question remain outside this result.

The proof uses the previous lane work on moving blocks and the relative environment suggested by the wide lane's change of level. The decisive fact is that **the shorter body works in every environment of saved receivers**. The proof uses it once at the current receiver and once with an extra receiver. Both uses have one fewer pair in the original body. Allowed calls inside either use still have arbitrarily many children.

## How to read the proof

The [appendix](#lean-statements) gives the Lean declarations. In the discussion below `Param` means the new namespace. `Uniform` is the earlier namespace with the original `Good`, `Stem` and `Layer`. I use addresses starting at one. A receiver D occupies [b,c) and points outside itself at h, with h < b < c. The interval starting at c is S. In the interior argument S ends just before i, where the suffix T begins.

### Saving a receiver

Run 10 could transport D when it began with a base pointer. After a translated pair the new receiver begins with a W6 whose first three names refer to the preceding level. Requiring `Enclosed` at this point loses the induction hypothesis. The solution is to save the preceding receiver together with the proof that it acts on blocks.

* `World` supplies a type of contexts, a highest saved address, a predicate on histories, and allowed changes of names. `Persistent` permits extending a history that already realizes the context. The ground world has a single context with highest address 3, admits every history, and places no further restriction on the map.
* `Red` is the least predicate closed under `Rules`, expressed by quantification over all closed predicates in Prop. Its initial case is an ordinary pointer. In the step case, for every realizing prefix and valid stable input, a `Branch` gives strict calls and the rank equivalence. Each output is the prefix followed by a positive number of copies of a smaller block in the induction. `Moves` quantifies over all allowed changes of context and maps, preserving the base, moving h, and translating from b onwards. `Block` is `Moves` with test `Red`.
* `w.push` adds a level l = (old context,h,b,c). A history realizes it when it contains a literal prefix U ++ D, U realizes the old context, and D is a block in that old context at exactly [b,c). This is a definition using the already defined predicate on w. There is no recursive definition through the new world. `weaken` shows that an old block with its external name above c remains a block after this extension. The proof projects a realizing history back to the earlier context.
* `Clear` permits old names below h, forbids names strictly between h and b, and keeps the upper gap endpoint of suitable rows at or above b. The W4, W5 and W6 copy proofs in ParamCopy generalize the corresponding earlier proofs to this support condition. `Moves.avoid` recovers the older forbidden gap when combining blocks. An alleged mention of a free name is moved into the gap immediately after the block's external name while shifting the start by one. The mapped block would violate `Clear`. `free_level` verifies that the change fixes all three saved names.

At W6(h,b,c,i,j), c < i < j, `read_level` takes the saved D out of the prefix. The call copies D to j and redirects h to i. The result is a block in the old world by `acted`, and in the extended world by `weaken`. Thus `node` gives the one-row block needed as the next receiver. No equality between the old and new receiving lengths is required.

### Returning from the interior

A `Param.Stem` S extends any compatible block D. A `Param.Layer` T extends any such S while keeping D and S in place. The central rule is

```lean
theorem Layer.child (q : Layer w l i T) (y : Block w.push l i j E) (ad : i+T.length=j) :
    Layer w l i (T++E)
```

In `layer_rules` the test for the extended world is the ability to return to the old one over D ++ S ++ T. A base pointer to i repeats T, leaving D and S fixed. `Layer.iterate` supplies each count. In the other rule the prefix U ++ D ++ S ++ T realizes l by construction. The branch on E can use that exact history, including any earlier read of D. Its smaller blocks extend T by the induction hypothesis for every shift and count. The proof of `Layer.extend` transports the saved names and uses `Moves.avoid` to preserve the original clearance. The lower analogues are `child` for a block and `Stem.child` for a stem.

### The pair argument

Write P = bare(k), a = |P|+1. Translate an old history by sending 0 to h, 1 to b, and x ≥ 2 to c+(x−2), omitting row 1. This is `body h b c`. The old pair call yields `top P a`, then the cap calls to `seat P a ++ body a (a+1) (a+2) P`. With S the translated P and i = c+(a−2), the translation of this last child has the form

```text
S ++ [W5(h,b,c,i)] ++ [W6(h,b,c,i,i+1)] ++ body i (i+1) (i+2) P
```

1. The old-world induction hypothesis makes S a stem. The translated W5 is a layer by `root`. Its call redirects h to c and uses `Stem.child`.
2. Save (h,b,c). The W6 is a block in the extended world. The induction hypothesis in that world appends the final body to the W6. Now `Layer.child` attaches both to the translated root while keeping S. This is `Param.frame`.
3. `Param.internal` uses the earlier `Assignment.call` to mirror every successful translated internal call, including completions. A translated deletion uses the prefix, supplied here by `root_case` and `seat_case`. `pair_case` applies this twice. The proof uses the actual old pair computation and `big_copy` for the specified cap. It never assumes that every grammar cap is transient. In particular A-R796's deleting cap is harmless.
4. `bare_acts` inducts on k uniformly over persistent worlds. At zero the translated second base row uses `entry`. At the successor the two hypotheses in `pair_case` are exactly the same induction hypothesis at w and at w.push. This is induction on the original pair count with reducibility predicates for the intervening calls. I did not use an induction on the depth of live levels or the bounded depth observation in A-R796.
5. At ground, `ground_safe` recovers the original support by moving free names above 3. `ground_live` and `ground_red` interpret the two rule systems. Hence `bare_all` proves the original `ActsOn (Floor.bare n)` for every n. The final proof uses `floor_test`, `seat_iff`, `home_step` and `fresh_rank`. The core chain starts at the existing `RepeatSeat` import. It needs no new floor or wide lane module.

## Interior insertion and the wide lane

**The statements differ.** The wide lane's `LongFrame` takes T to be one translated root after the translated bare body. Run 10's `Insertions` allows a longer suffix at an arbitrary selected live target, with occurrence restrictions. The new `Interior H j B` fixes H and asks for the shifted append after every ranked `H++G` with `Sequence j B G`, subject only to validity and stability of the result.

* `layer_interior` proves this stronger append for any original Uniform stem and layer at the specified fresh host. Every inserted enclosed block in a chunk is mobile by `enclosed_good`, using the rank of its endpoint inherited from `H++G`. Therefore each chunk is still a layer. Absorbing them one at a time gives a stem with the intervening material retained. The final shifted layer applies directly.
* `root_interior` now applies at every bare length by `bare_all`. `Interior.action_rank` uses the run 10 reuse induction on the receiver to redirect h to j. Applied to this single root, it gives `read_frame` for every PairStage, even a singleton receiver. This proves `long_frame` directly. `over_frame` follows by `bare_carries` and the wide lane's `PairStage.lift`. These derivations do not invoke `bo_ranked`.
* `interior_under` proves the occurrence-relative `Reuse` for every nonempty suffix under the floor, now by rank inheritance. `insertions` gives run 10's exact test. I found no failing literal pattern. The unrestricted `Interior` proof above requires the stem and layer hypotheses. I have no claim of that unrestricted strengthening at every syntactically live aim.
* `first_crossing` handles the requested syntax split independently. For any terminal t when j = |H|+1 is live, either the lower cut is at least j, or a link at the lower cut or a level ending at one of the cuts was live in H and survived every later gate before t. For W5/W6 whose level ends inside the suffix, the link used to create that level survives, so `Live.split` still applies to the link. A pair cannot be born at a live aim. A W7 retains its level through the root and node, even in the deletion case. This lemma classifies the first such crossing without needing to find it along a path. The rank proof carries the receiver's stronger block hypothesis from its creation.

## Next step

Try the two-pair start tape. My conjecture is that one can add a saved receiver for its extra terminal read by proving a counterpart of `frame` for the run 9 restart with an intervening pair. The evidence here is specific to the adjacent root and node of `seat`. At restart a pair separates the root from the pointer, so the proof of `frame` cannot be applied unchanged. The first test should be the translated restart prefix in a pushed world.

## Verification

I added 16 proof modules, [Audit11.lean](Audit11.lean) and this report on `work/i1-recovery-20261212`. No commits, pushes, edits to other lanes or shared inventory changes. No Python search was needed. With existing dependency artifacts I compiled the 16 new modules in order using lean, then repeated the full chain after trimming imports. All passed without warnings. This is a lane check. The integrating collaborator owns the shared dependency rebuild and publication.

I matched all 77 source theorem names against their `#print axioms` output. No placeholders or native decisions occur. The separate audit checks the exact target outside the proof namespace and uses the repository's compiled-module ownership method, including definitions and generated declarations. It checked 16 modules, 358 declarations, 294 theorem declarations including generated ones, and 0 private helpers. The only axioms were `propext`, `Classical.choice`, `Quot.sound`. All three occur in `bo_ranked`.

To reproduce from the repository root with dependencies built, run

```bash
cd lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
d=LogicUnity/Lanes/AstraA7
for n in ParamWorld ParamLevel ParamCopy ParamRead ParamGap ParamChild \
  ParamStem ParamLayer ParamRoot ParamInternal ParamPairs ParamBase \
  ParamBO ParamInterior ParamFrames ParamCross
do
  lean -j3 -o ".lake/build/lib/lean/$d/$n.olean" "$d/$n.lean" || exit 1
done
lean -j3 ../lanes/astra/I1-completion/Audit11.lean
```

## Lean statements

These are copied in dependency order with theorem proofs omitted. The linked sources include imports, open namespaces and implicit variables.

### [ParamWorld.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamWorld.lean)

```lean
structure World where
  Ctx : Type
  top : Ctx → ℕ
  real : Ctx → Pat → Prop
  mor : Ctx → Ctx → (ℕ → ℕ) → Prop
  high : ∀ x,3≤top x
  fix : ∀ {x f},(∀ u,u≤top x → f u=u) → mor x x f
  comp : ∀ {x y z f g},mor x y f → mor y z g → mor x z (g ∘ f)

structure Map (w : World) (x y : w.Ctx) (h b : ℕ) (f : ℕ → ℕ) : Prop extends Move b f where
  rel : w.mor x y f
  pos : w.top y<f h
  lt : f h<f b

theorem Map.comp (a : Map w x y h b f) (r : Map w y z (f h) (f b) g) :
    Map w x z h b (g ∘ f)

theorem Map.inner (a : Map w x y h b f) (bc : b<c) : Map w x y b c f

theorem Map.shift (hh : w.top x<h) (hb : h<b) (d) : Map w x x h b (sh b d)

def Clear (h b : ℕ) (D : Pat) :=
  ∀ r∈D, (∀ v∈r.1,v≤h ∨ b≤v) ∧ (suitable r.1=true → b≤gapHi r)

abbrev Check (w : World) := w.Ctx → ℕ → ℕ → Pat → Prop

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

### [ParamLevel.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamLevel.lean)

```lean
structure Level (w : World) where
  prev : w.Ctx
  h : ℕ
  b : ℕ
  c : ℕ
  hh : w.top prev<h
  hb : h<b
  bc : b<c

def Level.real (l : Level w) (V : Pat) :=
  ∃ U D, w.real l.prev U ∧ U.length+1=l.b ∧ l.b+D.length=l.c ∧
    Block w l.prev l.h l.b D ∧ U++D <+: V

def World.push (w : World) : World where
  Ctx := Level w
  top l := l.c
  real := Level.real
  mor x y f := w.mor x.prev y.prev f ∧ f x.h=y.h ∧ f x.b=y.b ∧ f x.c=y.c
  high l := by have := w.high l.prev;have := l.hh;have := l.hb;have := l.bc;omega
  fix := by
    intro l f eq
    have := l.hh;have := l.hb;have := l.bc
    exact ⟨w.fix (fun _ u=>eq _ (by omega)),eq _ (by omega),eq _ (by omega),eq _ le_rfl⟩
  comp := by
    rintro l m n f g ⟨r,i,j,k⟩ ⟨s,a,b,c⟩
    exact ⟨w.comp r s,by simp [i,a],by simp [j,b],by simp [k,c]⟩

def Lift (w : World) : Check w := fun x i j E =>
  ∀ l : Level w,l.prev=x → l.c< i → Red w.push l i j E

theorem Moves.lift (l : Level w) (e : l.prev=x) (_ci : l.c< i) (q : Moves w (Lift w) x i j E) :
    Block w.push l i j E

def Persistent (w : World) := ∀ x U V,w.real x U → U <+: V → w.real x V

theorem push_persistent (w : World) : Persistent w.push

theorem lift_rules (per : Persistent w) : Rules w (Lift w)

theorem weaken (per : Persistent w) (l : Level w) (ci : l.c< i)
    (q : Block w l.prev i j E) : Block w.push l i j E
```

### [ParamCopy.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamCopy.lean)

```lean
theorem root_copy {j : ℕ} {Z : Pat} (a : Clear h b D) (hh : 3<h) (hb : h<b)
    (ad : U.length+1=b) (cut : b+D.length=c) (pre : U++D <+: Z)
    (v : Valid (Z++[row h b c j .root])) (s : Stable (Z++[row h b c j .root])) :
    Branch (Z++[row h b c j .root]) (fun _=>Z++D.map (mapRow (action h b j c)))

theorem point_copy {j : ℕ} {Z : Pat} (a : Clear h b D) (hh : 3<h) (hb : h<b)
    (ad : U.length+1=b) (cut : b+D.length=c) (pre : U++D <+: Z)
    (v : Valid (Z++[pointRow h b c i j])) (s : Stable (Z++[pointRow h b c i j])) :
    Branch (Z++[pointRow h b c i j]) (fun _=>Z++D.map (mapRow (action h b j i)))

theorem leading_call (y : Clear h b D) (k : 0<D.length) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (eq : b+D.length=c) (v : Valid (U++D++[Stages.pair h b c])) (s : Stable (U++D)) :
    Branch (U++D++[Stages.pair h b c]) (fun _=>U++D++tr (action h b c b) D)
```

### [ParamRead.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamRead.lean)

```lean
theorem acted (q : Block w x h b D) (hh : w.top x<h) (hb : h<b) (bp : b≤p) (pj : p<j) :
    Block w x p j (tr (action h b j p) D)

theorem read_level (per : Persistent w) (l : Level w) (ci : l.c< i) (ij : i<j) :
    Red w.push l i j [pointRow l.h l.b l.c i j]

theorem node (per : Persistent w) (l : Level w) (i j) :
    Block w.push l i j [pointRow l.h l.b l.c i j]

theorem clear_add (r : Clear h b D) (q : Clear c i E) (bc : b≤c) (bi : b≤ i)
    (low : ∀ t∈E,∀ a∈t.1,a<c → a≤h ∨ b≤a) : Clear h b (D++E)
```

### [ParamGap.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamGap.lean)

```lean
theorem Moves.avoid {A : Check w} (q : Moves w A x i j E) (hi : w.top x< i) (ij : i<j)
    (cc : Clear h b D) (bi : b≤ i)
    (free : ∀ a,h<a → a<b → 3<a ∧
      ∀ f : ℕ → ℕ,(∀ u,u≠a → f u=u) → w.mor x x f) : Clear h b (D++E)

theorem free_above (hh : w.top x<h) (b) :
    ∀ a,h<a → a<b → 3<a ∧ ∀ f : ℕ → ℕ,(∀ u,u≠a → f u=u) → w.mor x x f

theorem free_level (l : Level w) :
    ∀ a,l.h<a → a<l.b → 3<a ∧ ∀ f : ℕ → ℕ,(∀ u,u≠a → f u=u) → w.push.mor l l f
```

### [ParamChild.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamChild.lean)

```lean
def ParentTest (w : World) : Check w := fun x b i E =>
  ∀ h D,w.top x<h → h<b → b+D.length=i → Block w x h b D → Red w x h b (D++E)

theorem join (q : Block w x h b D) (r : Moves w (ParentTest w) x b i E) (ad : b+D.length=i) :
    Block w x h b (D++E)

theorem joinMany (q : Block w x h b D) (r : Moves w (ParentTest w) x b i E)
    (ad : b+D.length=i) (hi : w.top x<b) (n) : Block w x h b (D++copies i E n)

theorem parent_rules (per : Persistent w) : Rules w (ParentTest w)

theorem child (per : Persistent w) (q : Block w x h b D) (r : Block w x b i E)
    (ad : b+D.length=i) : Block w x h b (D++E)
```

### [ParamStem.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamStem.lean)

```lean
structure Over (w : World) (x y : w.Ctx) (h b c : ℕ) (f : ℕ → ℕ) : Prop extends Move c f where
  rel : w.mor x y f
  pos : w.top y<f h
  lt : f h<f b
  bc : f b<f c

theorem Over.comp (a : Over w x y h b c f) (r : Over w y z (f h) (f b) (f c) g) :
    Over w x z h b c (g ∘ f)

theorem Over.inner (a : Over w x y h b c f) (ci : c< i) : Map w x y c i f

theorem Map.over (a : Map w x y h b f) (bc : b<c) : Over w x y h b c f

def Stem (w : World) (x : w.Ctx) (h b c : ℕ) (S : Pat) :=
  0<S.length ∧ ∀ y f,Over w x y h b c f → ∀ D : Pat,
    f b+D.length=f c → Block w y (f h) (f b) D →
    Clear (f h) (f b) (D++tr f S) ∧ Red w y (f h) (f b) (D++tr f S)

theorem Stem.map (q : Stem w x h b c S) (a : Over w x y h b c f) :
    Stem w y (f h) (f b) (f c) (tr f S)

theorem Stem.get (q : Stem w x h b c S) (u : Block w x h b D) (ad : b+D.length=c) :
    Block w x h b (D++S)

theorem Stem.iterate (q : Stem w x h b c S) (u : Block w x h b D) (ad : b+D.length=c)
    (hh : w.top x<h) (hb : h<b) (n) : Block w x h b (D++copies c S n)

def AtStem (w : World) : Check w := fun x c i E =>
  ∀ h b (D S : Pat),w.top x<h → h<b → b+D.length=c → c+S.length=i →
  Block w x h b D → Stem w x h b c S → Red w x h b (D++S++E)

theorem Stem.extend (q : Stem w x h b c S) (r : Moves w (AtStem w) x c i E)
    (ad : c+S.length=i) : Stem w x h b c (S++E)

theorem Stem.many (q : Stem w x h b c S) (r : Moves w (AtStem w) x c i E)
    (ad : c+S.length=i) (hc : w.top x<c) (n) : Stem w x h b c (S++copies i E n)

theorem stem_rules (per : Persistent w) : Rules w (AtStem w)

theorem Stem.child (per : Persistent w) (q : Stem w x h b c S) (r : Block w x c i E)
    (ad : c+S.length=i) : Stem w x h b c (S++E)
```

### [ParamLayer.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamLayer.lean)

```lean
def Layer (w : World) (l : Level w) (i : ℕ) (T : Pat) :=
  0<T.length ∧ ∀ (m : Level w) f,w.push.mor l m f → Move i f → m.c<f i →
    ∀ D S : Pat,m.b+D.length=m.c → m.c+S.length=f i →
    Block w m.prev m.h m.b D → Stem w m.prev m.h m.b m.c S →
    Clear m.h m.b (D++S++tr f T) ∧ Red w m.prev m.h m.b (D++S++tr f T)

theorem Layer.map (q : Layer w l i T) (r : w.push.mor l m' f) (a : Move i f) (_hi : m'.c<f i) :
    Layer w m' (f i) (tr f T)

theorem Layer.get (q : Layer w l i T) (t : Stem w l.prev l.h l.b l.c S)
    (ad : l.c+S.length=i) : Stem w l.prev l.h l.b l.c (S++T)

theorem Layer.shift (q : Layer w l i T) (ci : l.c< i) (d) :
    Layer w l (i+d) (tr (sh i d) T)

theorem Layer.iterate (q : Layer w l i T) (t : Stem w l.prev l.h l.b l.c S)
    (ad : l.c+S.length=i) (n) : Stem w l.prev l.h l.b l.c (S++copies i T n)

def AtLayer (w : World) : Check w.push := fun (l : Level w) i j E =>
  ∀ D S T : Pat,l.b+D.length=l.c → l.c+S.length=i → i+T.length=j →
    Block w l.prev l.h l.b D → Stem w l.prev l.h l.b l.c S → Layer w l i T →
    Red w l.prev l.h l.b (D++S++T++E)

theorem Layer.extend (q : Layer w l i T) (y : Moves w.push (AtLayer w) l i j E)
    (ad : i+T.length=j) : Layer w l i (T++E)

theorem Layer.many (q : Layer w l i T) (y : Moves w.push (AtLayer w) l i j E)
    (ad : i+T.length=j) (ci : l.c< i) (n) : Layer w l i (T++copies j E n)

theorem layer_rules (w : World) : Rules w.push (AtLayer w)

theorem Layer.child (q : Layer w l i T) (y : Block w.push l i j E) (ad : i+T.length=j) :
    Layer w l i (T++E)
```

### [ParamRoot.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamRoot.lean)

```lean
theorem entry (per : Persistent w) (x : w.Ctx) (h b c) :
    Stem w x h b c [Stages.pair h b c]

theorem root (per : Persistent w) (l : Level w) (i) :
    Layer w l i [translated l.h l.b l.c i]

def Acts (w : World) (U : Pat) := ∀ x h b c,Stem w x h b c (body h b c U)

theorem base_case (per : Persistent w) : Acts w base

theorem frame (per : Persistent w) (old : Acts w P) (new : Acts w.push P)
    (v : Valid P) (ad : P.length+1=i) :
    Acts w (seat P i++body i (i+1) (i+2) P)
```

### [ParamInternal.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamInternal.lean)

```lean
theorem internal (vu : Valid U) (v : Valid (U++[t])) (s : Stable (U++[t]))
    (lo : 2≤cutLo t) (pre : Acts w U)
    (next : ∀ Q,Raw.case (U++[t])=.M → M (U++[t])=some Q → Acts w Q) :
    Acts w (U++[t])

theorem root_case (per : Persistent w) (q : Acts w P) (v : Valid P) (ad : P.length+1=i) :
    Acts w (P++[rt i])

theorem seat_case (per : Persistent w) (q : Acts w P) (v : Valid P) (ad : P.length+1=i) :
    Acts w (seat P i)
```

### [ParamPairs.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamPairs.lean)

```lean
theorem pair_case (per : Persistent w) (q : Acts w P) (u : Acts w.push P)
    (v : Valid P) (ad : P.length+1=i)
    (a : Valid (P++Named.pair i)) (l : Stable (P++Named.pair i))
    (ma : M (P++Named.pair i)=some (top P i)) :
    Acts w (P++Named.pair i)

theorem bare_acts (n : ℕ) (w : World) (per : Persistent w) : Acts w (Floor.bare n)
```

### [ParamBase.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamBase.lean)

```lean
def ground : World where
  Ctx := Unit
  top _ := 3
  real _ _ := True
  mor _ _ _ := True
  high _ := le_rfl
  fix _ := trivial
  comp _ _ := trivial

theorem ground_persistent : Persistent ground

theorem ground_safe {A : Check ground} (q : Moves ground A () h b D)
    (hh : 3<h) (hb : h<b) : Safe h b D

theorem ground_live (q : Red ground () h b D) : Live h b D

theorem ground_red (q : Live h b D) : Red ground () h b D

theorem ground_block (q : Good h b D) : Block ground () h b D

theorem ground_acts (a : Acts ground P) (v : Valid P) : ActsOn P

theorem bare_all (n : ℕ) : ActsOn (Floor.bare n)
```

### [ParamBO.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamBO.lean)

```lean
theorem bo_ranked : Ranked Named.bo

theorem floor_ranked : Ranked Floor.F
```

### [ParamInterior.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamInterior.lean)

```lean
def Interior (H : Pat) (j : ℕ) (B : Pat) :=
  ∀ G : Pat,Sequence j B G → Ranked (H++G) →
    let Y := H++G++tr (sh j G.length) B
    Valid Y → Stable Y → Ranked Y

theorem ranked_left (v : Valid (U++E)) (s : Stable (U++E)) (r : Ranked (U++E))
    (lo : 2≤U.length) : Valid U ∧ Stable U ∧ Ranked U

theorem chunk_layer (hh : 3<h) (hb : h<b) (bc : b<c) (cj : c<j)
    (a : Uniform.Layer h b c j B) (q : Chunk j B i T) (ad : U.length+1=i)
    (v : Valid (U++T)) (s : Stable (U++T)) (r : Ranked (U++T)) :
    Uniform.Layer h b c i T

theorem sequence_stem (hh : 3<h) (hb : h<b) (bc : b<c)
    (t : Uniform.Stem h b c S) (l : c+S.length=j) (a : Uniform.Layer h b c j B)
    (g : Sequence j B G) (ad : H.length+1=j)
    (v : Valid (H++G)) (s : Stable (H++G)) (r : Ranked (H++G)) :
    Uniform.Stem h b c (S++G)

theorem layer_interior (hh : 3<h) (ad : P.length+1=h) (eq : h+1+D.length=c)
    (z : Enclosed h (h+1) D) (t : Uniform.Stem h (h+1) c S) (l : c+S.length=j)
    (a : Uniform.Layer h (h+1) c j B) :
    Interior (host P h++D++S) j B

theorem root_interior (n : ℕ) (hh : 3<h) (ad : P.length+1=h) (eq : h+1+D.length=c)
    (z : Enclosed h (h+1) D) (l : c+(body h (h+1) c (Floor.bare n)).length=j) :
    Interior (host P h++D++body h (h+1) c (Floor.bare n)) j [translated h (h+1) c j]

theorem interior_under (u : Under Floor.F X) (p : 0<B.length) (H : Pat) (j : ℕ) :
    Reuse X H j B j B
```

### [ParamFrames.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamFrames.lean)

```lean
theorem bare_carries (n : ℕ) (hh : 3<h) (ad : P.length+1=h) (r : Ranked P) :
    Carries (host P h) h (h+1) (Floor.bare n)

theorem Interior.action_rank (a : Interior H j B) (hj : 3<j) (ad : H.length+1=j)
    (p : 0<B.length) (rh : Ranked H) (hh : 3<h) (hb : h<b) (bj : b≤j)
    (sz : V.length+1=b) (z : Enclosed h b D) (v : Valid (V++D)) (s : Stable (V++D))
    (r : Ranked (V++D)) (eq : j+B.length=i)
    (e : X=H++B++tr (action h b i j) D) (w : Valid X) (l : Stable X) : Ranked X

theorem read_frame (a : PairStage P h j D c) : Ranked (readFrame P h D c j)

theorem long_frame : Transform.LongFrame

theorem over_frame : Transform.OverFrame

theorem insertions (n : ℕ) : Insertions (Floor.bare (n+1)) (5+2*n)
```

### [ParamCross.lean](../../../lean/LogicUnity/Lanes/AstraA7/ParamCross.lean)

```lean
def Older (H B : Pat) (t : R) :=
  (∃ x,AstraA9.Live H (.link x (cutLo t)) ∧ AstraA9.High (cutLo t+1) B) ∨
  ∃ x y z,(z=cutLo t ∨ (y=cutLo t ∧ z=cutHi t)) ∧
    AstraA9.Live H (.level x y z) ∧ AstraA9.High (z+1) B

theorem older_level (p : Book (H++B)) (lo : 2≤H.length)
    (a : AstraA9.Live (H++B) (.level x y z)) (ey : cutLo t=y) (ez : cutHi t=z)
    (cut : cutLo t≤H.length) : Older H B t

theorem older_line (p : Book (H++B)) (lo : 2≤H.length)
    (a : Line (H++B) t) (aim : AstraA9.Live (H++B++[t]) (.aim (H.length+1)))
    (cut : cutLo t≤H.length) : Older H B t

theorem first_crossing (u : Under Floor.F (H++B++[t])) (lo : 2≤H.length)
    (aim : AstraA9.Live (H++B++[t]) (.aim (H.length+1))) :
    H.length+1≤cutLo t ∨ Older H B t
```
