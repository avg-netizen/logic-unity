# I1-completion, seventh run

**The one-row activation comparison is proved. The rank is open.**
The new order transports every saved stem through the actual face copy.
It also handles arbitrary finite words of translated roots in any
positive number of cells. The next obstacle occurs after a mixed
pointer cell has returned twice. The remaining rank test is equivalent
to the original one, even when its archive is required to start with
arbitrarily many copies of a single saved segment.

The fastest entry points are
[Terminal.comparison and Terminal.finish](../../../lean/LogicUnity/Lanes/AstraA7/ActivationReturn.lean),
[Source.restore](../../../lean/LogicUnity/Lanes/AstraA7/ActivationRestore.lean)
and [stem_cofinal and Source.no_full_cut](../../../lean/LogicUnity/Lanes/AstraA7/ActivationCofinal.lean).
All 11 new modules compile. The complete list of 160 checked theorem
signatures follows the report. No saved prefix is assumed ranked.

## The remaining test

All declarations below are in
`LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation`.
Use one-based addresses. At the final cut, U,h,b denote a reachable
frame with control `[.root,.ptr 3]` and counter 1. They need not equal
the parameters of the original `Back` witness.

| Rows of the restored prefix A | Source |
| --- | --- |
| U | The older mixed state |
| b through b+3 | A pointer to h and the first cell with word `[.root,.ptr 3]` |
| b+4 | A retained face with parameters h,b |
| b+5 through the end of Z | An `Archive` of segments, each starting with a translated root referring to h,b,b+4 |
| After Z through the end of A | A `History` of full transformations with external name b+4 |

The active suffix is `chunk (b+4) (A.length+1) []`. The predicates
`Source` and `Restored` keep the actual paths and well-formedness
conditions. The table alone would overgenerate the test.

```lean
def CofinalTest (N : ℕ) := ∀ U h b Z, Source U h b Z →
  Repeated N (beforeRow U h b) h b (b+4) Z → ∀ m A,
  Restored Z (b+4) (recallOutput Z b m) A → Ranked (showAt A (b+4) (A.length+1) [])

theorem stem_cofinal (N : ℕ) : StemBareTerminalTest ↔ CofinalTest N
theorem four_cofinal (N : ℕ) : FourTest ↔ CofinalTest N
theorem cofinal_bo (t : CofinalTest N) : Ranked AstraA.Named.bo
```

Proving this test for **one** N suffices. N is a lower bound on
multiplicity. There is no upper bound on multiplicity, depth, history,
or limit index. `stem_face_history` gives the equivalence without
`Repeated`. The proof of `cofinal_exists` fixes U,h,b before N and
gives an actual Z for each N, then a strictly reachable endpoint A for
every m. It does not fix the repeated segment before N.

## Why the original one-row obstruction disappears

At the old cut b, write W as U followed by D. The starting five rows
of D are the leading pointer and two full single-root cells.
`carry` appends every element of `StemHistory` without changing this
cut. The whole D supports a plan t. The terminal itself has plan
`save t (Plan.child single bottom)`.

```lean
theorem Terminal.comparison (a : Terminal U h b V W E) :
    ∃ t D, Shape t h b b D ∧ W=U++D ∧
      Acc Fall (save t (Plan.child single bottom)) ∧
      Branch (W++E) (draw U h b D ∘ opened D.length) ∧
      ∀ m, ∃ u, Fall u (save t (Plan.child single bottom)) ∧
        Acc Fall u ∧ Shape u h b b (mix h b D (opened D.length m))
```

The face becomes the saved key with relative names 3,4. For d equal
to the entire length of D, the following pointer names d+4 and the
pairs use d+4,d+5. These are internal slots. When the key itself is
used, `Shape.safe` proves the gap and completion conditions and
`Shape.map` preserves the exact description. `Shape.activate` realizes
the duplicate as parent and child. A final key goes to `child t t`.
A key used after a shorter residual word duplicates the parent carrying
that shorter word. In both cases the two copies are already accessible
by `child_acc` and the induction in `script_acc`.

`Fall` is an order on descriptions. Its accessibility controls
evaluation **up to a return**. The proof that this has the claimed
literal meaning is `Shape.advance` followed by `Shape.finish`, which
keeps all the saved copies. A full cut has equal last two address
indices in `Shape`. Its only stopping case is the bare root. Thus
`Terminal.finish` gives existence and both rank implications for the
first restored family at h. Accessibility of the description alone
does not supply the rank of that bare root.

## Passing the preceding jumps

* A translated root over a retained face reads the entire interval
  before that face. `root_copy` allows other rows after the interval.
  `Shape.lower` places the moved copy over the same face with one fewer
  translated root. `Based.mono` keeps track of the unconsumed roots.
  `save_based` uses accessibility of the saved children and induction
  on the number of roots remaining on this face. Child nesting depth
  is unrestricted.
* `ActivationNarrow` handles a nonempty parent of length k+1 at address
  i at least 8. Three preceding rows serve as padding for internal
  operations. Slot 7 denotes i, the first internal slot is k+8,
  and internal copies never read the padding. The external limit
  still copies from i. This handles the two-row case in `Shape` and
  the later single translated root in `Segment`.
* `twin_iff` independently reduces to the last jump on two roots.
  If a pointer gives exactly two roots, the next index gives four.
  Cofinality covers the smaller choice. The more general `rebase`
  pulls any full description through every preceding pure-root jump.
  `head_or_pure` shows that the surviving alternative always begins
  with root, ptr 3. Hence the change to a pure word occurs at exactly
  that two-letter word. `Terminal.earlier` reparses the original W++E
  there, with both earlier addresses bounded by the old ones.
* `Mixed.origin` identifies the preceding jump. It leaves a face at
  b+4 and a translated root at b+5. The first restored interval at
  b+5 comprises this one root followed by a history of full shapes.
  `Mixed.outside` proves that no `Shape` starts with that row, even
  after an arbitrary extension.

## The second return and cofinality

`Segment` keeps the translated root as its anchor. An arbitrary full
child can be processed above it. The external limit may save the whole
segment many times. `Segment.finish` and `row_finish` reduce the test
to the exposed translated root over this archive. The exposed root
still names the original face. Its copy therefore reads precisely
[b,b+4), leaving the archive in place. `recall_row` proves the exact
branch to a mixed frame with external name b+4 at the end of Z.
The pointer in that frame produces a cell with 2^(m+1) roots for
every m. `Source.output` checks the full description and strict raw
path. `Source.restore` reduces it to the bare child in the table.

To force large archives, `first_read` follows the local word until its
first external read. A `Pick` keeps a literal path and a reverse rank
implication. Its selection is classical. At the limit `force_read`
increases the selected index by N, applies
`RawLimitCofinal.child_mono`, and saves at least N shifted copies
before descending on the final copy. This gives the stronger exact
test without a search or a finite truncation.

## Failure and next step

Simply applying the full-cut proof again cannot finish this family.
Every six-entry row in a `Shape` contains 0. The mixed pointer at
b+3 has six entries and starts with h greater than 3. For every actual
restored A, `Source.no_earlier_shape` excludes even a thin `Shape`
at every j ≤ b. `Source.no_full_cut` excludes full descriptions at
every j ≤ b+4, inspecting the intervening rows as well. Neither result
excludes a richer description or a different evaluator.

**The most promising next step** is to prove a closure lemma for a
face carrying a sequence of `Segment`s, with the interval before the
face supplied as an accessible transformation. A terminal segment
should release a child at the face while leaving the earlier segments
available. For a fixed face the checked evidence is `root_copy`,
`Segment.finish`, and `recalled`. The missing case is when the
face itself is shifted by an external read. The interval before the
new face can then include previously saved copies. The fixed
four-row formula does not justify treating that enlarged interval as
the same four rows. My conjecture is that one needs the action of an
arbitrary accessible earlier interval in this rule. I have no proof
that this proposed closure holds. Unconditional `StemBareTerminalTest`,
`FourTest`, `HigherTest` and `Ranked AstraA.Named.bo` remain open.

## Verification

On `work/i1-recovery-20261212`, pinned Lean 4.32.0-rc1, all 11 new
modules elaborated in dependency order with no errors or warnings.
I matched each named theorem to its explicit `#print axioms` output,
including the two simp length lemmas. All 160 used only subsets of
`{propext, Classical.choice, Quot.sound}`. No proof placeholders or
`native_decide` occur in these files. No bounded search was run.

I used the existing build under `lean/`. The separate verification
environment had no local Mathlib cache. The following commands from
`lean/` reproduce the local checks, including compilation of the two
previously filed sources whose compiled modules were missing here.

```sh
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
d=LogicUnity/Lanes/AstraA7
for n in UnboundedDepth StemReturn ActivationWord ActivationNarrow \
    ActivationOrder ActivationCopy ActivationStep ActivationReturn \
    TwinCut ActivationCut ActivationRow ActivationRestore ActivationCofinal
do
  lean -j2 -o ".lake/build/lib/lean/$d/$n.olean" "$d/$n.lean" || exit 1
done
```

The integrating collaborator owns the cumulative gate, declaration audit
and publication. I changed no filed source, ran no shared gate and made
no commit or push.

## Exact checked statements

The signatures below omit proof terms and retain the implicit variable
declarations and namespace conventions of their linked files.

### [ActivationWord.lean](../../../lean/LogicUnity/Lanes/AstraA7/ActivationWord.lean)

9 theorems

```lean
theorem keysAt.left (s : keysAt d (w++v)) : keysAt d w

theorem keysAt.lifted (s : keysAt d w) (a : v <:+ w) {f : ℕ→ℕ}
    (fix : ∀ x,x≤4 → f x=x) (up : ∀ x,x≤f x) :
    ∀ l∈v.map (ren f), l=key ∨ ∀ x∈names l,d+4≤x

theorem keysAt.repeat (s : keysAt d w) (hd : 3≤d) (hp : d+4≤p) (m) :
    keysAt d (rep d w p m)

theorem keysAt.put (s : keysAt d w) (hd : 3≤d) (hq : d+4≤q) (qp : q<p) :
    keysAt d (Tower.put d w q p)

theorem mix_length (h b D w) : (mix h b D w).length=D.length+w.length

theorem snoc (U h b D w l) :
    draw U h b D (w++[l])=draw U h b D w++[letter h b (b+D.length+w.length) l]

theorem splitKeys (ad : U.length+1=b) (hp : D.length+4≤p) (le : addr h b p≤(draw U h b D w).length) :
    let P := draw U h b D (w.take (p-(D.length+4)))
    P.length+1=addr h b p ∧
    draw U h b D w=P++arg h b (addr h b p) (w.drop (p-(D.length+4)))

theorem internalKeys (t : FitKeys U h b D (w++[.ptr p])) (hp : D.length+4≤p) :
    Branch (draw U h b D (w++[.ptr p])) (fun m=>draw U h b D (rep D.length w p m))

theorem pairKeys (t : FitKeys U h b D (w++[.pair q p])) (hp : D.length+4≤p) :
    Branch (draw U h b D (w++[.pair q p])) (fun _=>draw U h b D (put D.length w q p))

```

### [ActivationNarrow.lean](../../../lean/LogicUnity/Lanes/AstraA7/ActivationNarrow.lean)

11 theorems

```lean
theorem Near.legal (s : Near k w) : Legal w

theorem Near.left (s : Near k (w++v)) : Near k w

theorem Near.rep_ok (u : Near k w) (hp : k+8≤p) (m) : Near k (rep (k+4) w p m)

theorem Near.put_ok (u : Near k w) (hp : k+8≤p) (qp : q<p) :
    Near k (put (k+4) w q p)

theorem narrow_map {f : ℕ→ℕ} (fix : ∀ x,x≤3 → f x=x) (up : ∀ x,c≤x → f x=x+d)
    (hc : 8≤c) (s : Near k w) :
    (narrow k c D w).map (mapRow f)=narrow k (c+d) (D.map (mapRow f)) w

theorem narrow_safe (bc : b≤c) (hc : 8≤c) (s : Near k w) (a : Safe h b D) :
    Safe h b (narrow k c D w)

theorem send_ok (k m) : Near k (sendNear k m)

theorem send_eq (k) (hc : 8≤c) (U D : Pat) (m) :
    U++narrow k c D (sendNear k m)=run (U++D) c (c+(k+1)) [] (count m)

theorem padding (ad : U.length+1=c) (hc : 8≤c) (sz : D.length=k+1) :
    ∃ V B : Pat,V.length+1=c-3 ∧ B.length=k+4 ∧
      ∀ w,U++narrow k c D w=draw V 4 (c-3) B w

theorem narrow_internal (ad : U.length+1=c) (hc : 8≤c) (sz : D.length=k+1)
    (g : Near k (w++[.ptr p])) (hp : k+8≤p)
    (v : Valid (U++narrow k c D (w++[.ptr p]))) (s : Stable (U++narrow k c D (w++[.ptr p]))) :
    Branch (U++narrow k c D (w++[.ptr p])) (fun m=>U++narrow k c D (rep (k+4) w p m))

theorem narrow_pair (ad : U.length+1=c) (hc : 8≤c) (sz : D.length=k+1)
    (g : Near k (w++[.pair q p])) (hp : k+8≤p)
    (v : Valid (U++narrow k c D (w++[.pair q p]))) (s : Stable (U++narrow k c D (w++[.pair q p]))) :
    Branch (U++narrow k c D (w++[.pair q p])) (fun _=>U++narrow k c D (put (k+4) w q p))

```

### [ActivationOrder.lean](../../../lean/LogicUnity/Lanes/AstraA7/ActivationOrder.lean)

22 theorems

```lean
theorem old_acc {a} (r : Acc Less a) : Acc Fall (old a)

theorem localW_acc (r : Acc Fall t) (s : Acc Short w) : Acc Fall (localW t w)

theorem child_acc (r : Acc Fall t) (s : Acc Fall x) : Acc Fall (Plan.child t x)

theorem script_acc (r : Acc Fall t) (s : Acc Short w) : Acc Fall (script t w)

theorem Based.mono (a : Based n x) (d : Fall y x) : Based n y

theorem anchor_acc (n) : Acc Fall (anchor n)

theorem save_based (n : ℕ) (r : Acc Fall t) (s : Acc Fall x) (a : Based n x) :
    Acc Fall (save t x)

theorem save_acc (r : Acc Fall t) (s : Acc Fall x) : Acc Fall (save t x)

theorem single_acc : Acc Fall single

theorem cells_acc (n : ℕ) : Acc Fall (cells n)

theorem group_acc (r n) : Acc Fall (group r n)

theorem script_word_acc (s : Legal w) (d) : Acc Short (word d w)

theorem panel_length (h b c r) : (panel h b c r).length=r+1

theorem roots_succ (r) : roots (r+1)=roots r++[.root]

theorem Shape.acc (a : Shape t h b c D) : Acc Fall t

theorem Shape.size (a : Shape t h b c D) :
    b≤c ∧ (3≤D.length ∨ (b<c ∧ ((t=single ∧ D=[Frames.face h b c]) ∨ (D.length=2 ∧ 8≤c))))

theorem Shape.wide (a : Shape t h b b D) : 3≤D.length

theorem Shape.pos (a : Shape t h b c D) : 0<D.length

theorem of_stem {r} (a : Stem r h b c D) (bc : b<c) : ∃ t,Shape t h b c D

theorem of_header (h b n : ℕ) : Shape (cells n) h b b (header h b n)

theorem of_group (h b r n : ℕ) : Shape (group r n) h b b (fullBlock h b r n)

theorem of_panel (h r : ℕ) (bc : b<c) (hc : 8≤c) :
    Shape (anchor r) h b c (panel h b c r)

```

### [ActivationCopy.lean](../../../lean/LogicUnity/Lanes/AstraA7/ActivationCopy.lean)

15 theorems

```lean
theorem header_map {f : ℕ→ℕ} (fix : ∀ x,x≤3 → f x=x)
    (up : ∀ x,b≤x → f x=x+d) (h n) :
    (header h b n).map (mapRow f)=header (f h) (b+d) n

theorem map_tail {f : ℕ→ℕ} (fix : ∀ x,x≤3 → f x=x) (up : ∀ x,c≤x → f x=x+d)
    (s : Legal w) (h n) :
    (arg h c (c+n) w).map (mapRow f)=arg (f h) (c+d) (c+d+n) w

theorem panel_map {f : ℕ→ℕ} (fix : ∀ x,x≤3 → f x=x)
    (up : ∀ x,c≤x → f x=x+d) (h b r) :
    (panel h b c r).map (mapRow f)=panel (f h) (f b) (c+d) r

theorem full_map {f : ℕ→ℕ} (fix : ∀ x,x≤3 → f x=x)
    (up : ∀ x,b≤x → f x=x+d) (h r n) :
    (fullBlock h b r n).map (mapRow f)=fullBlock (f h) (b+d) r n

theorem panel_safe (bc : b<c) (r) : Safe h b (panel h b c r)

theorem full_safe (h b r n) : Safe h b (fullBlock h b r n)

theorem Shape.map (a : Shape t h b c D) {f : ℕ→ℕ}
    (fix : ∀ x,x≤3 → f x=x) (up : ∀ x,c≤x → f x=x+d)
    (lt : b<c → f b<c+d) :
    Shape t (f h) (f b) (c+d) (D.map (mapRow f))

theorem Shape.shift (a : Shape t h b c D) (hh : 3<h) (hb : h<b) (d) :
    Shape t h (sh c d b) (c+d) (D.map (mapRow (sh c d)))

theorem Shape.childCopies (a : Shape t h b c D) (r : Shape u c (c+D.length) (c+D.length) E)
    (hc : 3<c) (n) :
    Shape (many Plan.child t u n) h b c (D++copies (c+D.length) E n)

theorem Shape.saveCopies (a : Shape t h b b D) (r : Shape u h b (b+D.length) E)
    (hh : 3<h) (hb : h<b) (n) :
    Shape (many Plan.save t u n) h b b (D++copies (b+D.length) E n)

theorem Shape.safe (a : Shape t h b c D) : Safe h b D

theorem Shape.activate (a : Shape t h b b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++D++[Frames.face h b (b+D.length)]))
    (s : Stable (U++D++[Frames.face h b (b+D.length)])) :
    ∃ E,Shape (Plan.child t t) h b b (D++E) ∧
      Branch (U++D++[Frames.face h b (b+D.length)]) (fun _=>U++D++E)

theorem panel_succ (h b c r) : panel h b c (r+1)=
    panel h b c r++[row h b c (c+1+r) .root]

theorem root_copy {j : ℕ} {Z : Pat} (a : Safe h b D) (hh : 3<h) (hb : h<b)
    (ad : U.length+1=b) (cut : b+D.length=c) (pre : U++D <+: Z)
    (v : Valid (Z++[row h b c j .root])) (s : Stable (Z++[row h b c j .root])) :
    Branch (Z++[row h b c j .root]) (fun _=>Z++D.map (mapRow (action h b j c)))

theorem Shape.lower (a : Shape t h b b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (hc : 8≤b+D.length)
    (v : Valid (U++(D++panel h b (b+D.length) (n+1))))
    (s : Stable (U++(D++panel h b (b+D.length) (n+1)))) :
    ∃ E, Shape (Plan.save t (Plan.child (anchor n) t)) h b b E ∧
      Branch (U++(D++panel h b (b+D.length) (n+1))) (fun _=>U++E)

```

### [ActivationStep.lean](../../../lean/LogicUnity/Lanes/AstraA7/ActivationStep.lean)

17 theorems

```lean
theorem one (a : Fall u t) (r : Shape u h b c D) : Outcome t U h b c (U++D)

theorem Shape.smaller (a : Shape t h b c D) (big : 3≤D.length) (s : Local D.length v)
    (r : Short (word D.length v) w) :
    ∃ u, Fall u (Plan.localW t w) ∧ Shape u h b c (block c D v)

theorem Shape.local_step (a : Shape t h b c D) (f : Tower.Ready U c D (w++[l])) :
    Moves (Plan.localW t (word D.length (w++[l]))) U h b c (block c D (w++[l]))

theorem Shape.return_step (a : Shape t h b c D) (big : 3≤D.length)
    (hc : 3<c) (ad : U.length+1=c)
    (v : Valid (U++(D++chunk c (c+D.length) [])))
    (s : Stable (U++(D++chunk c (c+D.length) []))) :
    Moves (Plan.child t bottom) U h b c (D++chunk c (c+D.length) [])

theorem Shape.shorterKeys (a : Shape t h b b D) (s : keysAt D.length v)
    (r : Short (word D.length v) w) :
    ∃ u, Fall u (Plan.script t w) ∧
      Fall (Plan.child u u) (Plan.script t w) ∧ Shape u h b b (mix h b D v)

theorem Shape.keys_step (a : Shape t h b b D) (f : FitKeys U h b D (w++[l])) (z0 : keysAt D.length (w++[l])) :
    Moves (Plan.script t (word D.length (w++[l]))) U h b b (mix h b D (w++[l]))

theorem opened_ok (hd : 3≤d) (m) : keysAt d (opened d m)

theorem opened_eq (U : Pat) (h b : ℕ) (D : Pat) (m : ℕ) :
    draw U h b D (opened D.length m)=
      run (U++D++[face h b (b+D.length)]) (b+D.length) (b+D.length+1) [] (count m)

theorem Shape.open_one (a : Shape t h b b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++(D++([Frames.face h b (b+D.length)]++chunk (b+D.length) (b+D.length+1) []))))
    (s : Stable (U++(D++([Frames.face h b (b+D.length)]++chunk (b+D.length) (b+D.length+1) [])))) :
    Moves (Plan.save t (Plan.child single bottom)) U h b b
      (D++([Frames.face h b (b+D.length)]++chunk (b+D.length) (b+D.length+1) []))

theorem jump_step (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++header h b (n+1))) (s : Stable (U++header h b (n+1))) :
    Moves (batchR n) U h b b (header h b (n+1))

theorem Shape.shorterNear (a : Shape t h b c D) (sz : D.length=2) (hc : 8≤c) (s : Near 1 v)
    (r : Short (word 5 v) w) :
    ∃ u, Fall u (Plan.localW t w) ∧ Shape u h b c (narrow 1 c D v)

theorem Shape.near_step (a : Shape t h b c D) (sz : D.length=2) (hc : 8≤c)
    (ad : U.length+1=c) (g : Near 1 (w++[l]))
    (v : Valid (U++narrow 1 c D (w++[l]))) (s : Stable (U++narrow 1 c D (w++[l]))) :
    Moves (Plan.localW t (word 5 (w++[l]))) U h b c (narrow 1 c D (w++[l]))

theorem Shape.open_two (a : Shape t h b c D) (sz : D.length=2) (hc : 8≤c)
    (ad : U.length+1=c) (v : Valid (U++(D++chunk c (c+D.length) [])))
    (s : Stable (U++(D++chunk c (c+D.length) []))) :
    Moves (Plan.child t bottom) U h b c (D++chunk c (c+D.length) [])

theorem full_eq (U h b r n) :
    run U h b (roots (r+1)) n=U++fullBlock h b r n

theorem root_pop (f : Frames.Ready U h b (w++[.root]) 0) :
    Branch (run U h b (w++[.root]) 0) (fun m=>run U h b w (count m))

theorem full_step {r : ℕ} (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++fullBlock h b (r+1) n)) (s : Stable (U++fullBlock h b (r+1) n)) :
    Moves (full r n) U h b b (fullBlock h b (r+1) n)

theorem Shape.advance (a : Shape t h b c D) (hh : 3<h) (hb : h<b) (ad : U.length+1=c)
    (v : Valid (U++D)) (s : Stable (U++D)) :
    Stop t h b c D ∨ Moves t U h b c D

```

### [ActivationReturn.lean](../../../lean/LogicUnity/Lanes/AstraA7/ActivationReturn.lean)

12 theorems

```lean
theorem History.pre (a : History h U V) : U <+: V

theorem History.trans (a : History h U V) (r : History h V W) : History h U W

theorem Shape.slide (a : Shape t h b b D) (hh : 3<h) (hb : h<b) (d) :
    Shape t h (b+d) (b+d) (D.map (mapRow (sh b d)))

theorem History.copies (a : Shape t h b b D) (hh : 3<h) (hb : h<b)
    (ad : U.length+1=b) (n) : History h U (U++RawTransientClosure.copies b D n)

theorem Shape.finish (a : Shape t h b b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++D)) (s : Stable (U++D)) :
    (∃ V,Restored U h (U++D) V) ∧
    (Ranked (U++D) ↔ ∀ V,Restored U h (U++D) V → Ranked (showAt V h (V.length+1) []))

theorem History.attach (a : Shape t h b b D) (ad : U.length+1=b) (r : History b (U++D) V) :
    ∃ x F,Shape x h b b F ∧ V=U++F

theorem carry (a : Shape t h b b D) (ad : U.length+1=b) (r : StemHistory h b (U++D) W) :
    ∃ x F, Shape x h b b F ∧ W=U++F

theorem saved_shape (ad : U.length+1=b) (r : StemHistory h b (prior U h b) W) :
    ∃ t D, Shape t h b b D ∧ W=U++D

theorem Terminal.bounds (a : Terminal U h b V W E) :
    3<h ∧ h<b ∧ U.length+1=b ∧ Valid (W++E) ∧ Stable (W++E) ∧
      Calls (W++E) (Stages.startTape 2)

theorem Terminal.reparse (a : Terminal U h b V W E) :
    ∃ t D, Shape t h b b D ∧ W=U++D ∧
      Shape (save t (Plan.child single bottom)) h b b (D++E)

theorem Terminal.comparison (a : Terminal U h b V W E) :
    ∃ t D, Shape t h b b D ∧ W=U++D ∧
      Acc Fall (save t (Plan.child single bottom)) ∧
      Branch (W++E) (draw U h b D ∘ opened D.length) ∧
      ∀ m, ∃ u, Fall u (save t (Plan.child single bottom)) ∧
        Acc Fall u ∧ Shape u h b b (mix h b D (opened D.length m))

theorem Terminal.finish (a : Terminal U h b V W E) :
    (∃ Z,Restored U h (W++E) Z) ∧
    (Ranked (W++E) ↔ ∀ Z,Restored U h (W++E) Z → Ranked (showAt Z h (Z.length+1) []))

```

### [TwinCut.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwinCut.lean)

8 theorems

```lean
theorem Twin.path (a : Twin U h b) : Calls (run U h b twin 1) (Stages.startTape 2)

theorem long_twin (t : TwinTest) (e : Seen ⟨U,h,b,twin,n+1⟩) :
    Ranked (run U h b twin (n+1))

theorem triple_rank (t : TwinTest) (e : Seen ⟨U,h,b,twin++[.root],n⟩) :
    Ranked (run U h b (twin++[.root]) n)

theorem four_rank (t : TwinTest) (e : Seen ⟨U,h,b,[.root,.root,.root,.root],0⟩) :
    Ranked (run U h b [.root,.root,.root,.root] 0)

theorem turn_length_two (f : Frames.Ready U h b (w++[.ptr p]) 0)
    (z : (turn w p m).length=2) : p=3 ∧ m=0 ∧ ∃ l,w=[l]

theorem point_twin (f : Frames.Ready U h b (w++[.ptr p]) 0) (e : turn w p m=twin) :
    turn w p (m+1)=[.root,.root,.root,.root]

theorem twin_rank (t : TwinTest) (e : Seen ⟨U,h,b,twin,0⟩) :
    Ranked (run U h b twin 0)

theorem twin_iff : FourTest ↔ TwinTest

```

### [ActivationCut.lean](../../../lean/LogicUnity/Lanes/AstraA7/ActivationCut.lean)

20 theorems

```lean
theorem Pure.eq (a : Pure w) : w=roots w.length

theorem turn_pre (w p m) : w <+: turn w p m

theorem equal_length (p : w <+: v) (e : w.length=v.length) : w=v

theorem head_or_pure {X : Frames.State} (e : Seen X) :
    Pure X.w ∨ mixed <+: X.w

theorem before_pure (e : Seen ⟨U,h,b,w++[.ptr p],0⟩) (g : Pure (turn w p m)) :
    Mixed U h b

theorem pure_jump {r k : ℕ} (hh : 3<h) (hb : h<b)
    (a : Shape t (nextA b (roots r) .root k) (nextB b (roots r) .root k)
      (nextB b (roots r) .root k) D) :
    ∃ x F, Shape x h b b F ∧ nextU U h b (roots r) .root k++D=U++F

theorem rebase {X : Frames.State} (e : Seen X) (g : Pure X.w) (ne : X.w≠[])
    (a : Shape t X.a X.b X.b D) :
    ∃ V i j, AtMixed (X.U++D) V i j ∧ i≤X.a ∧ j≤X.b

theorem Terminal.earlier (a : Terminal U h b V W E) :
    ∃ Z i j, AtMixed (W++E) Z i j ∧ i≤h ∧ j≤b

theorem point_not_mixed (f : Frames.Ready U h b (w++[.ptr p]) 0) (m) :
    turn w p m≠mixed

theorem Mixed.origin (a : Mixed V i d) :
    ∃ U h b, Seen ⟨U,h,b,mixed,1⟩ ∧ i=b+5 ∧ d=i+1 ∧
      V=beforeRow U h b++[translated h b (b+4) i]

theorem Mixed.cut (a : Mixed V i d) :
    d=i+1 ∧ ∃ U h b,Seen ⟨U,h,b,mixed,1⟩ ∧ i=b+5 ∧
      V.drop (i-1)=[translated h b (b+4) i]

theorem Shape.first (z : Shape t h b c D) :
    ∃ T,D=pt h b::T ∨ D=Frames.face h b c::T

theorem Mixed.outside (a : Mixed V i d) (p : V <+: W) :
    ∀ t h b, ¬Shape t h b i (W.drop (i-1))

theorem Terminal.exit (a : Terminal U h b V W E) :
    (∃ A i d Z, ExitAt (W++E) A i d Z ∧ i≤h ∧ d≤b) ∧
    (Ranked (W++E) ↔ ∀ A i d Z, ExitAt (W++E) A i d Z → i≤h → d≤b →
      Ranked (showAt Z i (Z.length+1) []))

theorem stem_restoration : StemBareTerminalTest ↔ RestorationTest

theorem stem_release : StemBareTerminalTest ↔ ReleaseTest

theorem four_release : FourTest ↔ ReleaseTest

theorem release_bo (t : ReleaseTest) : Ranked AstraA.Named.bo

theorem literal_release (p : Origin P i d) (e : ExitAt P V i d W) :
    d=i+1 ∧ History i V W ∧ (∀ t h b, ¬Shape t h b i (W.drop (i-1))) ∧
    ∀ m,Relation.TransGen (StepR rawStep) (run W i (W.length+1) [] (count m))
      (Stages.startTape 2)

theorem release_exists : ∃ P A i d Z,Origin P i d ∧ ExitAt P A i d Z

```

### [ActivationRow.lean](../../../lean/LogicUnity/Lanes/AstraA7/ActivationRow.lean)

15 theorems

```lean
theorem Segment.acc (a : Segment h b c t i D) : Acc Fall t

theorem Segment.pos (a : Segment h b c t i D) : 0<D.length

theorem Segment.shift (a : Segment h b c t i D) (hb : h<b) (bc : b<c)
    (ci : c< i) (hi : 8≤ i) (d) :
    Segment h b c t (i+d) (D.map (mapRow (sh i d)))

theorem Segment.children (a : Segment h b c t i D)
    (r : Shape u i (i+D.length) (i+D.length) E) (hi : 8≤ i) (n) :
    Segment h b c (many Plan.child t u n) i (D++copies (i+D.length) E n)

theorem row_one (a : Fall u t) (r : Segment h b c u i D) : RowOutcome t U h b c i (U++D)

theorem Segment.shorterNear (a : Segment h b c t i D) (sz : D.length=k+1) (s : Near k v)
    (r : Short (word (k+4) v) w) :
    ∃ u, Fall u (Plan.localW t w) ∧ Segment h b c u i (narrow k i D v)

theorem Segment.near_step (a : Segment h b c t i D) (sz : D.length=k+1) (hc : 8≤ i)
    (ad : U.length+1=i) (g : Near k (w++[l]))
    (v : Valid (U++narrow k i D (w++[l]))) (s : Stable (U++narrow k i D (w++[l]))) :
    RowMoves (Plan.localW t (word (k+4) (w++[l]))) U h b c i (narrow k i D (w++[l]))

theorem Segment.open_child (a : Segment h b c t i D) (sz : D.length=k+1) (hc : 8≤ i)
    (ad : U.length+1=i) (v : Valid (U++(D++chunk i (i+D.length) [])))
    (s : Stable (U++(D++chunk i (i+D.length) []))) :
    RowMoves (Plan.child t bottom) U h b c i (D++chunk i (i+D.length) [])

theorem Segment.advance (a : Segment h b c t i D) (hi : 8≤ i) (ad : U.length+1=i)
    (v : Valid (U++D)) (s : Stable (U++D)) :
    D=[translated h b c i] ∨ RowMoves t U h b c i D

theorem Segment.extend (a : Segment h b c t i D) (ad : U.length+1=i) (r : History i (U++D) V) :
    ∃ x F,Segment h b c x i F ∧ V=U++F

theorem Archive.pre (a : Archive h b c U V) : U <+: V

theorem Archive.trans (a : Archive h b c U V) (r : Archive h b c V W) : Archive h b c U W

theorem Archive.rep (a : Segment h b c t i D) (hb : h<b) (bc : b<c) (ci : c< i) (hi : 8≤ i)
    (ad : U.length+1=i) (n) : Archive h b c U (U++copies i D n)

theorem Segment.finish (a : Segment h b c t i D) (hb : h<b) (bc : b<c) (ci : c< i)
    (hi : 8≤ i) (ad : U.length+1=i) (v : Valid (U++D)) (s : Stable (U++D)) :
    (∃ V,Exposes U h b c (U++D) V) ∧
    (Ranked (U++D) ↔ ∀ V,Exposes U h b c (U++D) V → Ranked (exposed V h b c))

theorem row_finish (a : Seen ⟨U,h,b,mixed,1⟩)
    (r : History (b+5) (beforeRow U h b++[translated h b (b+4) (b+5)]) V)
    (f : Fit V (b+5) (V.length+1) []) :
    let Q := showAt V (b+5) (V.length+1) []
    (∃ Z,Exposes (beforeRow U h b) h b (b+4) Q Z) ∧
    (Ranked Q ↔ ∀ Z,Exposes (beforeRow U h b) h b (b+4) Q Z → Ranked (exposed Z h b (b+4)))

```

### [ActivationRestore.lean](../../../lean/LogicUnity/Lanes/AstraA7/ActivationRestore.lean)

15 theorems

```lean
theorem source_safe (h b) : Safe h b (sourceBlock h b)

theorem source_pre (U h b) : U++sourceBlock h b <+: beforeRow U h b

theorem recall_row (a : Seen ⟨U,h,b,mixed,1⟩) (r : Exposes (beforeRow U h b) h b (b+4) P Z) :
    Branch (exposed Z h b (b+4)) (fun _=>run Z (b+4) (Z.length+1) mixed 0)

theorem pure_turn (m) : turn [.root] 3 m=roots (count m+1)

theorem resume_mixed (f : Frames.Ready Z (b+4) (Z.length+1) mixed 0) :
    Branch (run Z (b+4) (Z.length+1) mixed 0) (recallOutput Z b)

theorem recalled (a : Seen ⟨U,h,b,mixed,1⟩) (r : Exposes (beforeRow U h b) h b (b+4) P Z) :
    b+4<Z.length+1 ∧ Branch (exposed Z h b (b+4)) (recallOutput Z b)

theorem Source.branch (a : Source U h b Z) :
    b+4<Z.length+1 ∧ Branch (exposed Z h b (b+4)) (recallOutput Z b)

theorem Source.path (a : Source U h b Z) :
    Archive h b (b+4) (beforeRow U h b) Z ∧
      Calls (exposed Z h b (b+4)) (Stages.startTape 2)

theorem Source.output (a : Source U h b Z) (m) :
    let D := fullBlock (b+4) (Z.length+1) (count m) 0
    Shape (group (count m) 0) (b+4) (Z.length+1) (Z.length+1) D ∧
    Valid (Z++D) ∧ Stable (Z++D) ∧ Relation.TransGen (StepR rawStep) (Z++D) (Stages.startTape 2)

theorem Source.restore (a : Source U h b Z) (m) :
    (∃ A,Restored Z (b+4) (recallOutput Z b m) A) ∧
    (Ranked (recallOutput Z b m) ↔ ∀ A,Restored Z (b+4) (recallOutput Z b m) A →
      Ranked (showAt A (b+4) (A.length+1) []))

theorem stem_recall : StemBareTerminalTest ↔ RecallTest

theorem stem_face_history : StemBareTerminalTest ↔ FaceHistoryTest

theorem four_face_history : FourTest ↔ FaceHistoryTest

theorem face_history_bo (t : FaceHistoryTest) : Ranked AstraA.Named.bo

theorem source_exists : ∃ U h b Z, Source U h b Z

```

### [ActivationCofinal.lean](../../../lean/LogicUnity/Lanes/AstraA7/ActivationCofinal.lean)

16 theorems

```lean
theorem first_read (hc : 8≤ i) (ad : U.length+1=i) (sz : D.length=k+1)
    (g : Near k w) (pre : [.ptr 7] <+: w)
    (v : Valid (U++narrow k i D w)) (s : Stable (U++narrow k i D w)) :
    ∃ z,Near k z ∧ Valid (U++narrow k i D (z++[.ptr 7])) ∧
      Stable (U++narrow k i D (z++[.ptr 7])) ∧
      Pick (U++narrow k i D w) (U++narrow k i D (z++[.ptr 7]))

theorem force_read (a : Segment h b c t i D) (hb : h<b) (bc : b<c) (ci : c< i)
    (hi : 8≤ i) (ad : U.length+1=i) (sz : D.length=k+1) (g : Near k w)
    (v : Valid (U++narrow k i D (w++[.ptr 7]))) (s : Stable (U++narrow k i D (w++[.ptr 7])))
    (N : ℕ) :
    let P := U++narrow k i D (w++[.ptr 7])
    ∃ Z,Exposes U h b c P Z ∧ Repeated N U h b c Z ∧ (Ranked (exposed Z h b c) → Ranked P)

theorem forced_exposure (a : Seen ⟨U,h,b,mixed,1⟩)
    (r : History (b+5) (beforeRow U h b++[translated h b (b+4) (b+5)]) V)
    (f : Fit V (b+5) (V.length+1) []) (N : ℕ) :
    let P := showAt V (b+5) (V.length+1) []
    ∃ Z, Exposes (beforeRow U h b) h b (b+4) P Z ∧
      Repeated N (beforeRow U h b) h b (b+4) Z ∧ (Ranked (exposed Z h b (b+4)) → Ranked P)

theorem stem_cofinal (N : ℕ) : StemBareTerminalTest ↔ CofinalTest N

theorem four_cofinal (N : ℕ) : FourTest ↔ CofinalTest N

theorem cofinal_bo (t : CofinalTest N) : Ranked AstraA.Named.bo

theorem cofinal_exists :
    ∃ U h b, Seen ⟨U,h,b,mixed,1⟩ ∧ ∀ N,∃ Z, Source U h b Z ∧
      Repeated N (beforeRow U h b) h b (b+4) Z ∧
      ∀ m,∃ A, Restored Z (b+4) (recallOutput Z b m) A ∧
        Relation.TransGen (StepR rawStep) (showAt A (b+4) (A.length+1) []) (Stages.startTape 2)

theorem LowSix.append (a : LowSix D) (z : LowSix E) : LowSix (D++E)

theorem low_arg (h b i w) : LowSix (arg h b i w)

theorem low_panel (h b c r) : LowSix (panel h b c r)

theorem low_full (h b r n) : LowSix (fullBlock h b r n)

theorem low_tree {r} (a : Has r h b D) : LowSix D

theorem Shape.low (a : Shape t h b c D) : LowSix D

theorem Source.no_earlier_shape (a : Source U h b Z)
    (r : Restored Z (b+4) (recallOutput Z b m) A) (j : ℕ) (le : j≤b) :
    ∀ t g k, ¬Shape t g k j (A.drop (j-1))

theorem Shape.leading (z : Shape t h b c D) (eq : b=c) :
    ∃ T,D=pt h b::T

theorem Source.no_full_cut (a : Source U h b Z)
    (r : Restored Z (b+4) (recallOutput Z b m) A) (j : ℕ) (le : j≤b+4) :
    ∀ t g, ¬Shape t g j j (A.drop (j-1))

```
