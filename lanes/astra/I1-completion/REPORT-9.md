# I1-completion, ninth run

**The two-name copy can be eliminated from the relative frontier. The two-pair rank and BO remain open.** There are two different exact remainders. For the two-pair target one may omit every head-zero, cut-2 transient. For BO alone there is a sharper reduction to a finite family of suffixes per ranked history. Each selected suffix still has to be repeated for arbitrarily large limit indices.

All new declarations are in `LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two`. Import `LogicUnity.Lanes.AstraA7.TwoSuffix` for the entire run. For the general substitution and relative frontier alone, import `TwoFrontier` in that directory. The [statement appendix](#lean-statements) includes all the declarations and links to the proofs.

## What remains at the read at 3

```lean
theorem frontier_remainder (N) : FrontierTest N ↔ Remainder N
theorem two_remainder (N) : Ranked (Stages.startTape 2) ↔ Remainder N
theorem remainder_bo (t : Remainder N) : Ranked AstraA.Named.bo
```

Keep the exact run-8 quantifiers over `Stock N V n`, `m ≥ N`, and `Under (shifted V n m)`. At a valid stable transient `Z++[t]` assume `Ranked Z`. The remaining implication is required only if `hd t ≠ 0 ∨ cutLo t ≠ 2`. This includes every other head or cut, even affine cases in this formulation. I have no exhaustiveness claim about widths of actual descendants.

The deleted cases include all seven-entry caps and all moved eight-entry faces of the specified shapes, including when the receiving names lie strictly inside a later block. The elimination is relative. For **each** such row, `reduce` needs only `Check` in the same call-closed class over extensions of its own strict prefix. For some `2 ≤ h < b ≤ V.length` these checks concern triples headed by `h` or `b`, or rows headed by `h` with lower cut `b` and length/step 4/1, 5/2 or 6/3. `Small.one` proves any moved reference equals the head. All these checks belong to the retained frontier since the heads are positive. This is enough to invoke `ranked_of_under` on each whole shifted child. Restricting the ranked-prefix hypothesis to the old selected terminals would still run into `assumed_bo_iff`.

## The simultaneous action

Write `P` for the history before the upper cut, `V` for the receiving prefix, and `c = V.length+1`. Set `f 0 = h`, `f 1 = b`, `f x = c+(x-2)` for `x ≥ 2`. The image is `V ++ tr f (P.drop 1)`. No entry of the copied row 2 is discarded. It becomes `(h,b,c,c+1)/1`.

* `from_two` recovers both names from successful copying of row 2 for *any* head-zero row of lower cut 2. `cap_face` specializes the exact equivalence to run 8's `largeCap` and `largeFace`. Given rank of the receiving strict prefix, rank of the transient is equivalent to rank of that leading pair over the prefix **and** `Boundary P V f`. Rank of the old history follows by prefix accessibility.
* `Assignment.action` works for any strictly increasing assignment affine from 2, with 0 moved up and the correct receiving length. `Route` permits popping a last row while keeping a valid prefix and taking an M call with lower cut at least 2. There are no limit children on this route. `Boundary` asks only about mapped successful M rows whose originals have lower cut below 2, with the original ranked, the mapped strict prefix ranked and both occurrences actual. `finite_route` bounds the source set by a finite list for each ranked source.
* The proof compares whole calls. `Assignment.entry` transports partial entry maps, including failure. `Assignment.edge` preserves predecessor edges from addresses at least 2. A suitable row has lower gap endpoint at least 1. Thus even a chain ending at 1 never needs its outgoing edge. `Assignment.gap` uses `Band.mirror_iff`, then `work`, `Assignment.attach` and `Assignment.call` transport every completion packet and all shifts of later packets. `Assignment.forward` also proves the reverse direction of successful call matching. Accessibility of the old history handles internal calls and pops. Mapped deletion uses the already ranked shorter image.
* For a mobile receiving interval `D` at `[b,c)`, `leading_call` reattaches `D` with `h` sent to `b`. `leading` makes the pair a `Stem` unconditionally. The uniform analogue of `Layer.child` is `simultaneous_child`. It absorbs a further arbitrary `Good` child at the translated 2. It has an extra `LocalTest` premise at non-root low reads. I could prove the internal step and all translated roots, but could not deduce this uniform premise just from rank. `Boundary` is the exact rank-level alternative.
* `Extension` acts on a layer, including repeated blocks and a pointer to a pointer. It proves `one_acts` for all of `Stages.startTape 1`, via the three internal calls through completion. `one_cap` is a check on a known small pair extension. `one_face` ranks moved faces of upper cut 5 at every later fresh root `h > 5` followed by an arbitrary mobile interval at `h+1`, over a ranked history extending that first tape and subject to validity and stability.

For the actual shifted cap let `U = front V n`, `a = U.length+1` and `W = U ++ [rt a, Stages.pair 2 a (a+1), pt a (a+2)]`. Under `Stock (N+1) V n` and `Ranked W`, `restart_iff` gives exactly

```lean
Ranked (U++restart a) ↔ Ranked (W++[pt (a+2) (a+3)]) ∧
  Boundary U W (rename a (a+2) (a+3))
```

Here the leading pair copies one pointer. The intervening pair between the root and the first pointer prevents applying the fresh-root argument below directly. `restart_requests` reduces the whole test to individual pointer appends if `LongTail U` holds. I have not proved this extra property for arbitrary stock. Neither `restart_iff` nor the general face or frontier equivalence assumes it.

## BO directly

Both `bo_cap` and `floor_cap` give actual two-name transients for **every** pair extension. The direct paths therefore encounter two-name copies. The bounded observations in A-R790 motivate separating these targets. The argument here uses no sampled restriction. I did not run a search.

```lean
theorem bo_suffix : Ranked Named.bo ↔
    ∀ n,Ranked (paired n) → SuffixTest (paired n) (5+2*n)

theorem floor_suffix : Ranked Named.bo ↔
    ∀ n,Ranked (Floor.bare (n+1)) → SuffixTest (Floor.bare (n+1)) (5+2*n)
```

The latter is also equivalent to rank of `Floor.F` by `Floor.floor_bo`. The bare history is the base followed by `n+1` root-and-pair blocks. It avoids the initial 6/2 row of the paired history. The proof uses the exact first move, the existing erasure `Floor.paired_iff`, and induction on the number of blocks starting from the ranked first history. `probe_iff` compares the local tests given the previous rank. No converse to `frontier_bo` is used.

Here is how to read the final test. Put `h = 5+2*n`, `P = Floor.bare (n+1)`. Start `Need` on `(P, P++[rt h], h, h+1)`. For each generated `(Z,p)` with `p > h+1` assume `Ranked Z`. For every natural `m`, rank the prefix of `Z` before address `p` followed by `2^(m+1)` shifted copies of the suffix from `p`. No further syntax, reachability or transient premise occurs. There is no seven-entry, eight-entry or 6/2 closure obligation in this formulation.

1. The first move creates the cap after a fresh root and one pointer. The next move is the two-name image with `b=h+1`, `c=b+1`. The root with the pointer is strong, and `leading` absorbs the first pair. This gives `seat_iff` and the boundary-only tests `bo_test`, `floor_test`.
2. Along `Route`, `LongTail` excludes triples after the base and forces all fours there to have second entry at least 2. The only exceptional source for a newly copied four is row 2. Copying it from lower cut 2 by a nontriple moves its 1 to at least 2. Packet insertion cannot create a short row. Thus every predecessor from address at least 3 is at least 2. Stability forces a five of low cut to have third entry 2, since a larger third entry would require completion above 1. By `low_row` the only low originals left are roots and `(0,1,x,y,i,i+1)/3` with `2 ≤ x < y < i`. Their images move only the head.
3. At a receiving context `V` just before `pt h b`, write `f = rename h b (b+1)`. A low read of `U++[t]` at `i=U.length+1` has translated prefix `Z = placed U V h b`. For a root take `x=y=2`. By `read_call`, append `pt (f y) (f i)` to `Z` and replay rows `[2,x)` with new names `f y, f i` and translated 2 at `f i+1`. For `x=2` this replay is empty. Otherwise `U.take (x-1)` is a strict accessible prefix in the old history. This is the descent through a second two-name substitution.
4. `Need` records the initial pointer and the pointer produced by the leading pair. It follows pops, internal M and these low reads recursively. `requests_iff` proves sufficiency by old accessibility, `Need.actual` proves every request occurs under the placed image, and `finite_need` gives a finite list covering all of them. `Need.location` isolates the two initial addresses. Strong closure of the fresh root under the first two pointers settles both. At every higher address `node_run` turns rank of the single appended pointer into precisely the displayed suffix test.

## What failed and where I would continue

Rank of a single history provides strict descent for internal copies. At an external read it gives rank of the translated prefix, with no proof that a suffix beginning at an internal pointer target tolerates arbitrary repetition. The new finite list bounds the number of places where this happens for fixed ranked `P`. It does not bound `m` or the complexity of the repeated histories. In particular it is not a rank algorithm.

My conjecture is that the useful strengthened induction concerns reusing the suffix starting at the **chosen target** `f y` while earlier translated rows stay fixed. The evidence is the exact change of receiver in `read_call`, the successful pointer-to-pointer construction in `one_acts`, and the elimination of the two outer requests in `suffix_iff`. I have no argument that arbitrary ranked suffixes admit this operation.

**Next step.** Work on `floor_suffix`. Carry a repetition property for the internal target through the `Need.read` constructor, starting with the case `x=2 < y` where there is no replay after the pointer. This isolates reuse of a translated interior suffix from the already controlled descent through the copied prefix. The property should retain the actual earlier context and allow arbitrary finite shifts of the suffix, as in `Extension.repeat`. Proving it for the generated requests would suffice directly for BO.

## Verification

On `work/i1-recovery-20261212` I added only this report and the 23 Lean sources listed below. No commit, push or shared gate. I compiled these modules in dependency order using the existing Lean build environment. All passed with no warnings. I checked the `#print axioms` output against all 118 named theorem declarations. The union was `propext`, `Classical.choice`, `Quot.sound`. There are no proof placeholders, native decisions or unfinished exploratory modules in this set.

To reproduce the module checks from the repository root, with the existing dependencies built, use

```bash
cd lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
d=LogicUnity/Lanes/AstraA7
for n in TwoMap TwoSweep TwoCall TwoAction TwoWindow \
  TwoFrontier TwoStem TwoLift TwoPoints TwoExample \
  TwoFinite TwoBO TwoFloor TwoRestart TwoRows \
  TwoLow TwoRead TwoNeed TwoDescent TwoList \
  TwoTests TwoActual TwoSuffix
do
  lean -j3 -o ".lake/build/lib/lean/$d/$n.olean" "$d/$n.lean" || exit 1
done
```

## Lean statements

The following declarations are copied from the new modules, with proofs omitted. The files supply the open namespaces and shared implicit variables.

### [TwoMap.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoMap.lean)

```lean
structure Assignment (d : ℕ) (f : ℕ → ℕ) : Prop where
  mono : StrictMono f
  up : ∀ x,2≤x → f x=x+d

theorem assignment (hb : h<b) (bc : b<c) : Assignment (c-2) (rename h b c)

theorem mapped (L : Row) (f : ℕ → ℕ) (z : i<L.length) :
    (L.map f).getD i 0=f (L.getD i 0)

theorem ending (L : Row) (f : ℕ → ℕ) (p : 0< i) (z : i≤L.length) :
    fromEnd (L.map f) i=f (fromEnd L i)

theorem index_map (L : Row) (inj : Function.Injective f) (x) :
    (L.map f).idxOf (f x)=L.idxOf x

theorem Assignment.entry (A : Assignment d f) (u : RowAt i t) (lo : 2≤cutLo t) (x) :
    apEntry (t.1.map f) t.2 (f x)=(apEntry t.1 t.2 x).map f

theorem Assignment.span (A : Assignment d f) (v : Valid U) (u : RowAt i t)
    (lo : 2≤cutLo t) (ad : V.length=d+1) :
    spanRows (V++tr f (U.drop 1)) (mapRow f t)=tr f (spanRows U t)

theorem Assignment.copy (A : Assignment d f) (v : Valid (U++[t])) (vu : Valid U)
    (lo : 2≤cutLo t) (ad : V.length=d+1)
    (w : Valid (V++tr f (U.drop 1)++[mapRow f t])) (wv : Valid (V++tr f (U.drop 1)))
    (ok : copied (V++tr f (U.drop 1)++[mapRow f t])≠none) :
    ∃ B,copied (U++[t])=some (U++B) ∧
      copied (V++tr f (U.drop 1)++[mapRow f t])=some (V++tr f (U.drop 1)++tr f B)
```

### [TwoSweep.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoSweep.lean)

```lean
def image (V : Pat) (f : ℕ → ℕ) (U : Pat) := V++tr f (U.drop 1)

theorem image_add (l : 1≤U.length) (V f B) :
    image V f (U++B)=image V f U++tr f B

theorem image_len (l : 1≤U.length) (ad : V.length=d+1) (f) :
    (image V f U).length=U.length+d

theorem Assignment.edge (A : Assignment d f) (v : Valid P) (ad : V.length=d+1)
    (l : 2≤ i) (z : i≤P.length) :
    predecessor (image V f P) (f i)=f (predecessor P i)

theorem Assignment.gap (A : Assignment d f) (v : Valid P) (ad : V.length=d+1)
    (w : Valid (image V f P)) (u : RowAt i r) (s : suitable r.1=true) (z : i≤P.length) :
    (inserted P (gapLo r) (gapHi r)).map f=
      inserted (image V f P) (gapLo (mapRow f r)) (gapHi (mapRow f r))

theorem Assignment.faceMap (A : Assignment d f) (lo : 2≤ i) (r : R) (L : Row) :
    tr f (Packets.faces r i L)=Packets.faces (mapRow f r) (i+d) (L.map f)

theorem Assignment.later (A : Assignment d f) (lo : 2≤ i) (k) :
    mapRow f ∘ laterRow i k=laterRow (i+d) k ∘ mapRow f

theorem Assignment.attach (A : Assignment d f) (lo : 1≤ i) (B : Pat) (p q : ℕ → R → Row)
    (work : ∀ k r,B[k]?=some r → suitable r.1=true →
      (p (i+k) r).map f=q (i+d+k) (mapRow f r)) :
    tr f (Packets.attach p i B)=Packets.attach q (i+d) (tr f B)
```

### [TwoCall.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoCall.lean)

```lean
theorem work (v : Valid (U++[t])) (s : Stable U) (run : copied (U++[t])=some (U++B))
    (e : B[k]?=some r) (su : suitable r.1=true) :
    Packets.plan U t (U.length+k) r=inserted (U++B) (gapLo r) (gapHi r)

theorem can_move (u : RowAt i t) (lo : 2≤cutLo t) (v : Valid U)
    (cp : copied (U++[t])≠none) : Raw.case (U++[t])=.M

theorem Assignment.call (A : Assignment d f) (ad : V.length=d+1)
    (v : Valid (U++[t])) (vu : Valid U) (s : Stable U) (lo : 2≤cutLo t)
    (w : Valid (image V f U++[mapRow f t])) (wv : Valid (image V f U))
    (sw : Stable (image V f U)) (ok : copied (image V f U++[mapRow f t])≠none) :
    ∃ Q, Raw.case (U++[t])=.M ∧ M (U++[t])=some Q ∧
      M (image V f U++[mapRow f t])=some (image V f Q)
```

### [TwoAction.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoAction.lean)

```lean
theorem strict (v : Valid (U++[t])) (s : Stable (U++[t])) (vu : Valid U)
    (r : Ranked (U++[t])) : Relation.TransGen (StepR rawStep) U (U++[t])

theorem base_or_more (v : Valid P) : P=base ∨ ∃ U t,P=U++[t] ∧ Valid U

theorem image_base (V h b c) : image V (rename h b c) base=V++[Stages.pair h b c]

theorem image_snoc (vu : Valid U) (V f t) :
    image V f (U++[t])=image V f U++[mapRow f t]

theorem transRank (ca : Raw.case P=.M) (ma : M P=some Q) : Ranked P ↔ Ranked Q

theorem high (_w : Valid (Z++[mapRow f t])) (vz : Valid Z) (u : RowAt i t)
    (A : Assignment d f) (pos : 0<f 0) (cp : copied (Z++[mapRow f t])≠none) :
    Raw.case (Z++[mapRow f t])=.M

inductive Route (P : Pat) : Pat → Prop
  | here : Route P P
  | pop {U : Pat} {t : R} : Route P (U++[t]) → Valid U → Route P U
  | call {U Q : Pat} {t : R} : Route P (U++[t]) → 2≤cutLo t → Raw.case (U++[t])=.M →
      M (U++[t])=some Q → Route P Q

theorem Route.under (x : Route P Q) : Under P Q

def Boundary (P V : Pat) (f : ℕ → ℕ) :=
  ∀ U t,Valid U → Route P (U++[t]) → Valid (U++[t]) → Stable (U++[t]) →
    Ranked (U++[t]) → cutLo t<2 →
    Under (image V f P) (image V f U++[mapRow f t]) →
    Valid (image V f U++[mapRow f t]) → Stable (image V f U++[mapRow f t]) →
    Raw.case (image V f U++[mapRow f t])=.M → Ranked (image V f U) →
    Ranked (image V f U++[mapRow f t])

theorem Assignment.action (A : Assignment d f) (ad : V.length=d+1) (pos : 0<f 0)
    (v : Valid P) (s : Stable P) (r : Ranked P) (w : Valid (image V f P))
    (l : Stable (image V f P)) :
    Ranked (image V f P) ↔ Ranked (image V f base) ∧ Boundary P V f
```

### [TwoWindow.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoWindow.lean)

```lean
theorem possible (m : Raw.case P=.M) : copied P≠none

theorem pair_rank (_v : Valid (V++[Stages.pair h b c])) (vv : Valid V) (rv : Ranked V)
    (m : Raw.case (V++[Stages.pair h b c])=.M → Ranked (V++[Stages.pair h b c])) :
    Ranked (V++[Stages.pair h b c])

theorem from_two (v : Valid (V++[t])) (vv : Valid V) (s : Stable V)
    (m : Raw.case (V++[t])=.M) (head : hd t=0) (l : cutLo t=2) :
    ∃ U h b, U <+: V ∧ U.length+1=cutHi t ∧ 2≤h ∧ h<b ∧ b<V.length+1 ∧
      M (V++[t])=some (image V (rename h b (V.length+1)) U)

theorem sub (k : Under P Q) (l : Under Q Z) : Under P Z

theorem window (v : Valid (V++[t])) (s : Stable (V++[t])) (r : Ranked V)
    (m : Raw.case (V++[t])=.M) (pre : U <+: V) (vu : Valid U)
    (hh : 0<h) (hb : h<b) (bc : b<c) (ad : V.length+1=c)
    (ma : M (V++[t])=some (image V (rename h b c) U)) :
    Ranked (V++[t]) ↔ Ranked (V++[Stages.pair h b c]) ∧ Boundary U V (rename h b c)

theorem cap_face (ad : U.length+1=a) (pre : U <+: V) (sz : V.length+1=c)
    (v : Valid (V++[t])) (s : Stable (V++[t])) (r : Ranked V)
    (shape : (t=largeCap h b ∧ a=h ∧ c=b+1) ∨ t=largeFace a h b c) :
    Ranked (V++[t]) ↔ Ranked (V++[Stages.pair h b c]) ∧ Boundary U V (rename h b c)
```

### [TwoFrontier.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoFrontier.lean)

```lean
def Small (h b : ℕ) (r : R) :=
  (r.1.length=3 ∧ (hd r=h ∨ hd r=b)) ∨
  (hd r=h ∧ cutLo r=b ∧
    ((r.1.length=4 ∧ r.2=1) ∨ (r.1.length=5 ∧ r.2=2) ∨ (r.1.length=6 ∧ r.2=3)))

theorem small (u : RowAt i t) (l : cutLo t<2) :
    Small h b (mapRow (rename h b c) t)

theorem Small.one (z : Small h b t) (u : RowAt i t)
    {x : ℕ} (ok : Dom t x) (lo : hd t≤x) (lt : x<cutLo t) : x=hd t

def Check (K : Pat → Prop) (Z : Pat) (t : R) :=
  K (Z++[t]) → Valid (Z++[t]) → Stable (Z++[t]) → Raw.case (Z++[t])=.M →
    Ranked Z → Ranked (Z++[t])

theorem reduce (K : Pat → Prop) (cl : CallClosed K) (head : hd t=0) (l : cutLo t=2)
    (single : ∀ Z r h b,2≤h → h<b → b≤V.length → Small h b r → V <+: Z → Check K Z r) :
    Check K V t

def Other (K : Pat → Prop) := ∀ Z t, (hd t≠0 ∨ cutLo t≠2) → Check K Z t

theorem other_iff (v : Valid P) (s : Stable P) :
    Ranked P ↔ Other (Under P)

def Remainder (N : ℕ) := ∀ V n,Stock N V n → ∀ m,N≤m → Other (Under (shifted V n m))

theorem frontier_remainder (N) : FrontierTest N ↔ Remainder N

theorem two_remainder (N) : Ranked (Stages.startTape 2) ↔ Remainder N

theorem remainder_bo (t : Remainder N) : Ranked AstraA.Named.bo

theorem direct_bo : Ranked AstraA.Named.bo ↔ Other (Under AstraA.Named.bo)

theorem direct_floor : Ranked AstraA.Named.bo ↔ Other (Under Floor.F)
```

### [TwoStem.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoStem.lean)

```lean
theorem leading_call (z : Good h b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (eq : b+D.length=c) (v : Valid (U++D++[Stages.pair h b c])) (s : Stable (U++D)) :
    Branch (U++D++[Stages.pair h b c]) (fun _=>U++D++tr (action h b c b) D)

theorem leading (h b c) : Stem h b c [Stages.pair h b c]

def body (h b c : ℕ) (P : Pat) := tr (rename h b c) (P.drop 1)

def ActsOn (P : Pat) := ∀ h b c,Stem h b c (body h b c P)

theorem body_add (v : Valid P) (h b c B) :
    body h b c (P++B)=body h b c P++tr (rename h b c) B

theorem body_len (v : Valid P) (h b c) : (body h b c P).length+1=P.length

theorem body_map (P : Pat) (a : Over h b c f) :
    tr f (body h b c P)=body (f h) (f b) (f c) P

theorem base_acts : ActsOn base

theorem safe_body (v : Valid P) (_hb : h<b) (bc : b<c) : Safe h b (body h b c P)

theorem root_acts (x : ActsOn P) (v : Valid P) : ActsOn (P++[rt (P.length+1)])

theorem acts_child (x : ActsOn P) (z : Good h b D) (ad : b+D.length=c)
    (y : Good c (c+(body h b c P).length) E) :
    Good h b (D++(body h b c P++E))
```

### [TwoLift.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoLift.lean)

```lean
theorem internal (vu : Valid U) (v : Valid (U++[t])) (s : Stable (U++[t]))
    (lo : 2≤cutLo t) (pre : ActsOn U)
    (next : ∀ Q,Raw.case (U++[t])=.M → M (U++[t])=some Q → ActsOn Q) :
    ActsOn (U++[t])

def LocalTest (P : Pat) :=
  ∀ U t,Route P (U++[t]) → Valid U → Valid (U++[t]) → Stable (U++[t]) →
    Ranked (U++[t]) → cutLo t<2 → t≠rt (U.length+1) → ActsOn U → ActsOn (U++[t])

theorem lift (v : Valid P) (s : Stable P) (r : Ranked P) (test : LocalTest P) :
    ActsOn P

theorem simultaneous_child (v : Valid P) (s : Stable P) (r : Ranked P) (test : LocalTest P)
    (z : Good h b D) (ad : b+D.length=c) (y : Good c (c+(body h b c P).length) E) :
    Good h b (D++(body h b c P++E))

theorem acting_rank (x : ActsOn P) (hh : 3<h) (ad : U.length+1=h)
    (parent : Strong h S) (sz : h+S.length=b) (z : Good h b D) (eq : b+D.length=c)
    (v : Valid (image (U++S++D) (rename h b c) P))
    (s : Stable (image (U++S++D) (rename h b c) P)) (r : Ranked U) :
    Ranked (image (U++S++D) (rename h b c) P)
```

### [TwoPoints.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoPoints.lean)

```lean
structure Higher (h b c i j : ℕ) (f : ℕ → ℕ) : Prop extends Move j f where
  pos : 3<f h
  lt : f h<f b
  bc : f b<f c
  ci : f c<f i
  ij : f i<f j

def Extension (h b c i j : ℕ) (B : Pat) :=
  0<B.length ∧ ∀ f,Higher h b c i j f → ∀ D S T : Pat,
    f b+D.length=f c → f c+S.length=f i → f i+T.length=f j →
    Good (f h) (f b) D → Stem (f h) (f b) (f c) S → Layer (f h) (f b) (f c) (f i) T →
    Safe (f h) (f b) (D++S++T++tr f B) ∧ Live (f h) (f b) (D++S++T++tr f B)

theorem Extension.map (x : Extension h b c i j B) (a : Higher h b c i j f) :
    Extension (f h) (f b) (f c) (f i) (f j) (tr f B)

theorem Extension.get (x : Extension h b c i j B) (r : Layer h b c i T) (ad : i+T.length=j) :
    Layer h b c i (T++B)

theorem Extension.repeat (x : Extension h b c i j B) (r : Layer h b c i T)
    (ad : i+T.length=j) (hh : 3<h) (hb : h<b) (bc : b<c) (ci : c< i) (n) :
    Layer h b c i (T++copies j B n)

def OnExt (j k : ℕ) (E : Pat) := ∀ h b c i (D S T B : Pat),3<h → h<b → b+D.length=c →
  c+S.length=i → i+T.length=j → j+B.length=k → Good h b D → Stem h b c S →
  Layer h b c i T → Extension h b c i j B → Live h b (D++S++T++B++E)

theorem Extension.extend (x : Extension h b c i j B) (y : Mobile OnExt j k E)
    (ad : j+B.length=k) : Extension h b c i j (B++E)

theorem Extension.many (x : Extension h b c i j B) (y : Mobile OnExt j k E)
    (ad : j+B.length=k) (hj : 3<j) (n) : Extension h b c i j (B++copies k E n)

theorem onExt (x : Live j k E) : OnExt j k E

theorem Extension.child (x : Extension h b c i j B) (y : Good j k E) (ad : j+B.length=k) :
    Extension h b c i j (B++E)

theorem first_point (h b c i j) : Extension h b c i j [pointRow h b c i j]

theorem Extension.point (x : Extension h b c i j B) (ad : j+B.length=k) :
    Extension h b c i j (B++[pointRow h b c j k])
```

### [TwoExample.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoExample.lean)

```lean
theorem one_acts : ActsOn (Stages.startTape 1)

theorem acted_row (x : ActsOn P) (ad : P.length+1=a) (pre : P <+: U++S++D)
    (hh : 3<h) (l : U.length+1=h) (parent : Strong h S) (sz : h+S.length=b)
    (z : Good h b D) (eq : b+D.length=c)
    (shape : (t=largeCap h b ∧ a=h ∧ c=b+1) ∨ t=largeFace a h b c)
    (v : Valid (U++S++D++[t])) (s : Stable (U++S++D++[t])) (r : Ranked U) :
    Ranked (U++S++D++[t])

theorem one_cap :
    Ranked (Stages.startTape 1++[rt 5,pt 5 6,largeCap 5 6])

theorem one_face (hh : 5<h) (ad : U.length+1=h) (pre : Stages.startTape 1 <+: U)
    (z : Good h (h+1) D) (eq : h+1+D.length=c)
    (v : Valid (U++[rt h]++D++[largeFace 5 h (h+1) c]))
    (s : Stable (U++[rt h]++D++[largeFace 5 h (h+1) c])) (r : Ranked U) :
    Ranked (U++[rt h]++D++[largeFace 5 h (h+1) c])
```

### [TwoFinite.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoFinite.lean)

```lean
def Covers (L : List Pat) :=
  ∀ X∈L,(Valid X.dropLast → X.dropLast∈L) ∧
    (Raw.case X=.M → ∀ Y,M X=some Y → Y∈L)

theorem cover (a : Acc (Relation.TransGen (StepR rawStep)) P) (v : Valid P) (s : Stable P) :
    ∃ L : List Pat,P∈L ∧ Covers L

theorem finite_route (v : Valid P) (s : Stable P) (r : Ranked P) :
    ∃ L : List Pat,∀ X,Route P X → X∈L
```

### [TwoBO.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoBO.lean)

```lean
def seat (P : Pat) (h : ℕ) := P++[rt h]++[pt h (h+1)]

def top (P : Pat) (h : ℕ) := seat P h++[largeCap h (h+1)]

def Probe (P : Pat) (h : ℕ) :=
  Boundary P (seat P h) (rename h (h+1) (h+2))

theorem seat_iff (hh : 3<h) (ad : P.length+1=h) (r : Ranked P)
    (v : Valid (top P h)) (s : Stable (top P h)) :
    Ranked (top P h) ↔ Probe P h

theorem pair_iff (hh : 3<h) (ad : P.length+1=h) (r : Ranked P)
    (v : Valid (P++Named.pair h)) (s : Stable (P++Named.pair h))
    (m : M (P++Named.pair h)=some (top P h)) :
    Ranked (P++Named.pair h) ↔ Probe P h

theorem paired_probe (r : Ranked (paired n)) :
    Ranked (paired (n+1)) ↔ Probe (paired n) (5+2*n)

theorem paired_under (n : ℕ) : Under Named.bo (paired n)

def BOTest := ∀ n,Ranked (paired n) → Probe (paired n) (5+2*n)

theorem bo_test : Ranked Named.bo ↔ BOTest

theorem bo_cap (n : ℕ) : Under Named.bo (top (paired n) (5+2*n)) ∧
    Raw.case (top (paired n) (5+2*n))=.M
```

### [TwoFloor.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoFloor.lean)

```lean
theorem bare_step (n : ℕ) :
    Floor.bare (n+1+1) = Floor.bare (n+1) ++ Named.pair (5+2*n)

theorem bare_under (n : ℕ) :
    Under Floor.F (Floor.bare n) ∧ Valid (Floor.bare n) ∧ Stable (Floor.bare n)

theorem bare_call (n : ℕ) :
    (Floor.bare (n+1)).length+1=5+2*n ∧
    M (Floor.bare (n+1+1))=some (top (Floor.bare (n+1)) (5+2*n))

theorem bare_probe (r : Ranked (Floor.bare (n+1))) :
    Ranked (Floor.bare (n+1+1)) ↔ Probe (Floor.bare (n+1)) (5+2*n)

theorem probe_iff (r : Ranked (paired n)) :
    Probe (paired n) (5+2*n) ↔ Probe (Floor.bare (n+1)) (5+2*n)

def FloorTest := ∀ n,Ranked (Floor.bare (n+1)) → Probe (Floor.bare (n+1)) (5+2*n)

theorem floor_test : Ranked Named.bo ↔ FloorTest

theorem floor_cap (n : ℕ) : Under Floor.F (top (Floor.bare (n+1)) (5+2*n)) ∧
    Raw.case (top (Floor.bare (n+1)) (5+2*n))=.M
```

### [TwoRestart.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoRestart.lean)

```lean
theorem singleton_leading (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++[pt h b]++[Stages.pair h b (b+1)])) (s : Stable (U++[pt h b])) :
    Ranked (U++[pt h b]++[Stages.pair h b (b+1)]) ↔ Ranked (U++[pt h b]++[pt b (b+1)])

theorem restart_iff (x : Stock (N+1) V n) :
    let U := front V n
    let a := U.length+1
    let W := U++[rt a,Stages.pair 2 a (a+1)]++[pt a (a+2)]
    Ranked W →
    (Ranked (U++restart a) ↔ Ranked (W++[pt (a+2) (a+3)]) ∧
      Boundary U W (rename a (a+2) (a+3)))
```

### [TwoRows.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoRows.lean)

```lean
def Long (r : R) := 4≤r.1.length ∧ (r.1.length=4 → 2≤r.1.getD 1 0)

def LongTail (P : Pat) := ∀ r∈P.drop 2,Long r

theorem Long.map (z : Long r) (g : ∀ x∈r.1,2≤x → 2≤f x) : Long (mapRow f r)

theorem Long.faces (z : Long r) (i : ℕ) (L : Row) (su : L≠[] → suitable r.1=true) :
    ∀ t∈Packets.faces r i L,Long t

theorem long_attach (plan : ℕ → R → Row) (l : ∀ r∈D,Long r) (i : ℕ) :
    ∀ r∈Packets.attach plan i D,Long r

theorem LongTail.snoc (l : LongTail (U++[t])) (vu : Valid U) : LongTail U ∧ Long t

theorem LongTail.move (l : LongTail (U++[t])) (v : Valid (U++[t])) (vu : Valid U)
    (s : Stable U) (lo : 2≤cutLo t) (ca : Raw.case (U++[t])=.M) (ma : M (U++[t])=some Q) :
    LongTail Q

theorem route_long (l : LongTail P) (v : Valid P) (s : Stable P) (r : Ranked P)
    (q : Route P Q) : LongTail Q
```

### [TwoLow.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoLow.lean)

```lean
theorem long_pred (l : LongTail P) (v : Valid P) (hi : 3≤ i) (bd : i≤P.length) :
    2≤predecessor P i

def Six (i : ℕ) (t : R) := ∃ x y,2≤x ∧ x<y ∧ y< i ∧ t=([0,1,x,y,i,i+1],3)

theorem low_row (l : LongTail (U++[t])) (vu : Valid U) (v : Valid (U++[t]))
    (s : Stable (U++[t])) (lo : cutLo t<2) :
    t=rt (U.length+1) ∨ Six (U.length+1) t

theorem long_pairs (i : ℕ) (b : 3≤ i) (n : ℕ) : ∀ r∈Named.pairs i n,Long r

theorem long_bare (n : ℕ) : LongTail (Floor.bare n)

theorem long_paired (n : ℕ) : LongTail (paired n)
```

### [TwoRead.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoRead.lean)

```lean
def ReadAt (i : ℕ) (t : R) (x y : ℕ) :=
  (t=rt i ∧ x=2 ∧ y=2) ∨ (2≤x ∧ x<y ∧ y< i ∧ t=([0,1,x,y,i,i+1],3))

def answer (U : Pat) (x p j : ℕ) :=
  [pt p j]++tr (rename p j (j+1)) ((U.drop 1).take (x-2))

theorem answer_eq (hh : 3<h) (hb : h<b) (U : Pat) (x p j : ℕ) :
    tr (action h b j p) ([pt h b]++(body h b (b+1) U).take (x-2))=answer U x p j

theorem read_call {x y : ℕ} (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (vu : Valid U) (a : ReadAt (U.length+1) t x y) :
    let f := rename h b (b+1)
    let Z := image (V++[pt h b]) f U
    Valid (Z++[mapRow f t]) → Stable (Z++[mapRow f t]) →
    Branch (Z++[mapRow f t]) (fun _=>Z++answer U x (f y) (f (U.length+1)))
```

### [TwoNeed.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoNeed.lean)

```lean
def placed (P V : Pat) (h b : ℕ) :=
  image (V++[pt h b]) (rename h b (b+1)) P

inductive Need : Pat → Pat → ℕ → ℕ → Pat → ℕ → Prop
  | start {P V : Pat} {h b : ℕ} : Need P V h b V h
  | lead {P V : Pat} {h b : ℕ} : 2≤P.length → Need P V h b (V++[pt h b]) b
  | pop {U V Z : Pat} {t : R} {h b p : ℕ} : Valid U → Need U V h b Z p → Need (U++[t]) V h b Z p
  | call {U V Q Z : Pat} {t : R} {h b p : ℕ} : 2≤cutLo t → Raw.case (U++[t])=.M → M (U++[t])=some Q →
      Need Q V h b Z p → Need (U++[t]) V h b Z p
  | read {U V Z : Pat} {t : R} {h b p x y : ℕ} : Valid U → ReadAt (U.length+1) t x y →
      Need (U.take (x-1)) (placed U V h b) (rename h b (b+1) y) (rename h b (b+1) (U.length+1)) Z p →
      Need (U++[t]) V h b Z p

theorem Route.need (q : Route P Q) (k : Need Q V h b Z p) : Need P V h b Z p

theorem Route.descend (q : Route P Q) (v : Valid P) (s : Stable P) (r : Ranked P)
    (d : Relation.TransGen (StepR rawStep) T Q) : Relation.TransGen (StepR rawStep) T P

theorem under_call (d : Relation.TransGen (StepR rawStep) Q P) : Under P Q

def Requests (P V : Pat) (h b : ℕ) :=
  ∀ Z p,Need P V h b Z p → Under (placed P V h b) (Z++[pt p (Z.length+1)]) →
    Ranked Z → Ranked (Z++[pt p (Z.length+1)])

theorem read_prefix {x : ℕ} (p j : ℕ) (U Z : Pat) :
    Z++answer U x p j=placed (U.take (x-1)) Z p j

theorem leading_need (v : Valid P) (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (w : Valid (placed P V h b)) (l : Stable (placed P V h b)) (k : Requests P V h b) (rv : Ranked V) :
    Ranked (placed base V h b)
```

### [TwoDescent.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoDescent.lean)

```lean
theorem take_long (l : LongTail P) (n : ℕ) : LongTail (P.take n)

theorem requests_iff (v : Valid P) (s : Stable P) (r : Ranked P) (l : LongTail P)
    (hh : 3<h) (hb : h<b) (ad : V.length+1=b) (rv : Ranked V)
    (w : Valid (placed P V h b)) (sw : Stable (placed P V h b)) :
    Ranked (placed P V h b) ↔ Requests P V h b
```

### [TwoList.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoList.lean)

```lean
theorem read_unique {x y z w : ℕ} (a : ReadAt i t x y) (b : ReadAt i t z w) :
    x=z ∧ y=w

def Listed (P V : Pat) (h b : ℕ) (L : List (Pat × ℕ)) :=
  ∀ Z p,Need P V h b Z p → (Z,p)∈L

theorem finite_need (v : Valid P) (s : Stable P) (r : Ranked P) (V : Pat) (h b : ℕ) :
    ∃ L,Listed P V h b L
```

### [TwoTests.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoTests.lean)

```lean
theorem probe_requests (v : Valid P) (s : Stable P) (r : Ranked P) (l : LongTail P)
    (hh : 3<h) (ad : P.length+1=h) (w : Valid (top P h)) (sw : Stable (top P h)) :
    Probe P h ↔ Requests P (P++[rt h]) h (h+1)

theorem post {X Y : Pat} (v : Valid X) (s : Stable X) (a : Under X Y) : Valid Y ∧ Stable Y

def Ask (P : Pat) (h : ℕ) := Requests P (P++[rt h]) h (h+1)

theorem bo_requests : Ranked Named.bo ↔ ∀ n,Ranked (paired n) → Ask (paired n) (5+2*n)

theorem floor_requests : Ranked Named.bo ↔
    ∀ n,Ranked (Floor.bare (n+1)) → Ask (Floor.bare (n+1)) (5+2*n)

theorem finite_floor (r : Ranked (Floor.bare (n+1))) :
    let P := Floor.bare (n+1)
    let h := 5+2*n
    ∃ L,Listed P (P++[rt h]) h (h+1) L

theorem cap_requests (ad : P.length+1=h) (pre : P <+: V) (sz : V.length+1=b)
    (hh : 3<h) (hb : h<b) (l : LongTail P)
    (v : Valid (V++[pt h b]++[largeCap h b])) (s : Stable (V++[pt h b]++[largeCap h b]))
    (r : Ranked (V++[pt h b])) :
    Ranked (V++[pt h b]++[largeCap h b]) ↔ Requests P V h b

theorem restart_requests (x : Stock (N+1) V n) (l : LongTail (front V n)) :
    let U := front V n
    let a := U.length+1
    let W := U++[rt a,Stages.pair 2 a (a+1)]
    Ranked (W++[pt a (a+2)]) → (Ranked (U++restart a) ↔ Requests U W a (a+2))
```

### [TwoActual.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoActual.lean)

```lean
theorem Assignment.forward (A : Assignment d f) (ad : V.length=d+1) (pos : 0<f 0)
    (v : Valid (U++[t])) (vu : Valid U) (s : Stable U) (lo : 2≤cutLo t)
    (ca : Raw.case (U++[t])=.M) (ma : M (U++[t])=some Q)
    (w : Valid (image V f (U++[t]))) (l : Stable (image V f (U++[t]))) :
    StepR rawStep (image V f Q) (image V f (U++[t]))

theorem Need.actual (n : Need P V h b Z p) (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (old : (Valid P ∧ Stable P) ∨ P=[([0,1,2],1)])
    (w : Valid (placed P V h b)) (l : Stable (placed P V h b)) :
    Under (placed P V h b) (Z++[pt p (Z.length+1)])
```

### [TwoSuffix.lean](../../../lean/LogicUnity/Lanes/AstraA7/TwoSuffix.lean)

```lean
theorem Need.location (n : Need P V h b Z p) (hb : h<b) :
    (Z=V ∧ p=h) ∨ (Z=V++[pt h b] ∧ p=b) ∨ b<p

def SuffixTest (P : Pat) (h : ℕ) :=
  ∀ Z p,Need P (P++[rt h]) h (h+1) Z p → h+1<p → Ranked Z →
    ∀ m : ℕ,Ranked (Z.take (p-1)++copies p (Z.drop (p-1)) (2^(m+1)))

theorem suffix_iff (v : Valid P) (s : Stable P) (r : Ranked P)
    (hh : 3<h) (ad : P.length+1=h) (w : Valid (top P h)) (sw : Stable (top P h)) :
    Ask P h ↔ SuffixTest P h

theorem bo_suffix : Ranked Named.bo ↔
    ∀ n,Ranked (paired n) → SuffixTest (paired n) (5+2*n)

theorem floor_suffix : Ranked Named.bo ↔
    ∀ n,Ranked (Floor.bare (n+1)) → SuffixTest (Floor.bare (n+1)) (5+2*n)
```
