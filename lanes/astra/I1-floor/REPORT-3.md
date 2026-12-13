# Floor lane, run 3

**Lean proves `Repetition`, `Ranked Named.bo` and `Residual`.** Import [Repeated.lean](../../../lean/LogicUnity/Lanes/AstraA9/Repeated.lean) for the target. The namespace is `LogicUnity.Lanes.AstraA9`. Import [Bridges.lean](../../../lean/LogicUnity/Lanes/AstraA9/Bridges.lean) for both equivalences and [Interrupted.lean](../../../lean/LogicUnity/Lanes/AstraA9/Interrupted.lean) for the simulation, mobile suffixes and dead cap.

```lean
theorem repetition : Repetition
theorem bo_ranked : Ranked Named.bo
theorem residual : Residual
theorem floor_ranked : Ranked Floor.F
```

The result is existence of a rank for the literal pattern with all raw limit indices. Its ordinal value, the two-pair start tape, general I-1 and Lineages I-1 remain outside this claim. The proof bypasses the need to exclude `BreakAtNode` globally. I have partial exclusions and a stronger necessary condition for that auxiliary question.

## How repetition closes

Use the new [completion lemma](../../../lean/LogicUnity/Lanes/AstraA7/ParamBase.lean) `Two.Param.bare_all`. The shorter bare book acts in every persistent world by induction on the original pair count. The two recursive uses in [ParamPairs](../../../lean/LogicUnity/Lanes/AstraA7/ParamPairs.lean) apply at the current world and with one more receiver saved. The ground instance gives ordinary uniform action. My proof depends on that work. Neither neighbor's final BO theorem enters this derivation.

For each n the premise of `Repetition` ranks the previous bare P. Put h = 5+2n. The first installation of P into its own frame acts by the result above, so `install_acts` ranks it. Reflect along the two block steps and use the forward direction of `block_repeat`. This is the whole proof of the target.

```lean
theorem repetition : Repetition := by
  intro n r
  have a := bare_under_block n
  have hh : 3<5+2*n := by omega
  obtain ⟨s,t,q⟩ := block_steps a
  exact (block_repeat hh a r).mp (q.mpr (install_acts hh (block_info a).2.1 r
    (Two.Param.bare_all _) (.step (.step a s) t)))
```

Now `bo_iff_repetition.mpr` yields BO. In turn `all_copies` ranks **every** finite count, including zero, for any actual block and any old root below its P. This uses `many_under` and rank inheritance. The two cross-lane equivalences compose through BO, so the transformations themselves require no positive rank result.

```lean
theorem repetition_insertions : Repetition ↔
    ∀ n, Ranked (Floor.bare (n+1)) → Two.Insertions (Floor.bare (n+1)) (5+2*n) :=
  bo_iff_repetition.symm.trans Two.floor_insertions

theorem repetition_frames : Repetition ↔ LongFrame ∧ OverFrame :=
  bo_iff_repetition.symm.trans bo_frame_tests
```

## What a second copy reads

In [RawTransientClosure](../../../lean/LogicUnity/CrossRepo/RawTransientClosure.lean), take H = frame P 0 1 2 h, so H.length+1 = h+2. Then the list built by `iterate` is exactly `many`. The cut in `limit_children` gives these same copies at powers of two. The relative `concatK` carries occurrence in K, which is available here by `many_under`. In the transient case of `concat` and `concatK` one still has to pay for the last row. A ranked shorter copy alone supplies no equality of the boundary reads.

[CopyStep](../../../lean/LogicUnity/Lanes/AstraA9/CopyStep.lean) fixes the original template U and allows the last old book X to evolve. After k earlier copies put b = h+1, c = h+2+|bodyAt h U|·k. The placement f sends 0 to h, 1 to b, and each x ≥ 2 to c+(x−2). The entire earlier history is retained. `append_last` identifies the placement of U with `many ... (k+1)`.

For old lower cut ≥ 2, `internal` proves exact equality of options at **every** raw index. A7's `Assignment.span` locates the ordinary read inside the new copy. Lifting the old fit to the translated span rules out a spurious deletion. `Assignment.call` reflects successful copying through the completion schedule. Thus deletion and completion are both covered. In `simulation` the same old Y supplies both output books. For adjacent counts k+2 and k+1 a successful step on the longer stack gives a literal step on the shorter, with the same index. The hypotheses require the old and both placed inputs to satisfy the grammar. At the initial comparison they follow from `actual_root`, `many_under` and `append_last`.

[CopyRead](../../../lean/LogicUnity/Lanes/AstraA9/CopyRead.lean) uses `G.low` and the separate base case. The following are the only crossings while that simulation is in force. Let i be the address of the acting row. Every crossing reads exactly [b,c), namely the single pointer at b and **all k completed copies**. None of the current copy is in the read span.

| Old row | Translated row | New image of h |
| --- | --- | --- |
| Second base row | W4(h,b,c) | b |
| Base root | W5(h,b,c,i) | c |
| Base node aimed at p | W6(h,b,c,f(p),i) | f(p) = c+(p−2) |

The interval is shifted from b to i. `across_read` gives both the literal `spanRows` equality and a `Branch` to the resulting history. Its Good hypothesis follows for the actual interval by `stored_good`. With an extra copy the interval has grown. This is exactly where the argument treating that copy as inert stops.

## Replacing transient closure and allowing interruptions

`StackAction.concat_rank` is a relative extension with **no floor occurrence premise**. Start with a ranked stack of k copies of any book U at an address h > 3 over P. Append any finite series of copies of a possibly different acting V. After each copy allow any number of Good blocks aimed at that copy's start. Their lengths enter the next shift. Validity and stability of the whole history suffice to conclude rank. `append_acting` specializes to one more identical copy when U acts. The incoming stack is mobile by `stored_enclosed` and A7's `enclosed_good`. The new body is a stem and every interruption preserves its action. The old P inherits rank and the initial strong root returns the result. This argument uses the given prefix rank directly.

The stack induction in StackAction, StackMobile, StackRead and StackTail marks an arbitrary list of earlier addresses. With no marks `Allows` is exactly A7's Stem. A push records the previous segment and a proof that the segment acts over the older stack. A mobile request at the current mark may itself make multiple copies. The pointer case repeats the last segment and preserves the earlier stack, and the step case iterates the smaller mobile requests. `levels.receive` collapses intervening levels until the desired aim is on top. `return_earlier` gives the same conclusion after arbitrarily interrupted replicas. `chart_acts` covers a chain of any length of roots and nodes appended to an acting book when the node targets are earlier addresses in the chain.

## Old-book induction and the remaining auxiliary question

The old root by itself takes a successor step to its prefix. A hypothesis about old descendants therefore controls the old prefix but does not provide action on an arbitrary receiver. I used induction on strict raw descent, including proper prefixes by completeness, to sharpen this approach. `Receive.minimize` and `break_minimal` show that any `BreakAtNode` under the floor gives a possibly deeper minimal failure at Y followed by a node aimed at p. **Every strict descendant acts**, including the old prefix and every finite old suffix spread at p by `Two.spread_strict`. The new witness lies under the original book. Its path can include limits, so I do not assert a `Two.Route` to this new witness.

The strengthened receiver test `Ready Y p` saves the earlier context and allows a series of arbitrary blocks with target f(p) in the pushed world. `Ready.node` uses the translated W6 as a mobile block there. `replica_ready` handles a target at the entry of **any** previous replica in `many P h U k` when P and U act in all persistent worlds. Split the stored block before that entry. The part through the preceding replica acts as a block, and all the replicas from that entry onwards compose as a single stem. This stem accepts the series at the marked aim. `bare_replica` rules out action failure there for arbitrary bare P and U, subject only to validity and the address hypotheses. `Minimal.no_chart` and `Minimal.no_replica` record the exclusions.

**What remains open here** is the blanket statement that no `BreakAtNode U` occurs for U under the floor. Uniform action quantifies over arbitrary Good inputs. The floor rank theorem controls actual occurrences. The old spread hypothesis only gives identical uninterrupted replicas. It does not give the decomposition used by `Ready.inside` at every syntactically live aim. I found no counterexample to uniform action.

**Next step.** I conjecture that a minimal failure cannot arise at an entry born in a copied interval. Track a marked entry backwards through the last internal copy, transporting the split into an earlier block and a stem from that entry onwards. The first test is the case where the copy starts before the marked entry and redirects its external name. The evidence is `replica_split` for entire copies and `Ready.inside` for any such split, including a nonempty earlier prefix. This is the missing transfer for general entries.

## Dead cap

A-R796's book is **outside `Under Floor.F`**. So are its proposed pair extension and its cap. Its prefix through address 5 is `firstEntry`. That prefix actually occurs by two calls from bare 1, as `Receive.firstEntry_occurs` verifies. `firstEntry_terminal` shows that any history below F beginning with it ends there. In the step case, preservation of the parent's strict prefix forces the parent to have length at most five. The grammar bounds the compatible M outputs at these lengths. For limit outputs the first two copies already contradict the required prefix in each possible small case, uniformly in the limit index. This is a proof with finite closed subcases checked by `decide`, with no bounded search assumption.

## Verification

On `work/i1-recovery-20261212` I added 13 proof modules, this report and [verify-3.sh](verify-3.sh). No commits, pushes or other-lane edits. From the project root with the earlier modules and dependencies compiled, run

```bash
bash lanes/astra/I1-floor/verify-3.sh
```

The script obtains LEAN_PATH from Lake and runs `lean -j3` on the lane modules. It checks both target types outside the proof namespace. All 13 compiled without Lean warnings. Lake printed existing local-change notices for dependency checkouts when supplying the path. The compiled ownership audit reported `I1_LANE_AUDIT 37 936 717 31`, covering all three floor runs, 936 declarations, 717 theorem declarations including generated ones and 31 private helpers. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The two neighboring BO theorems also passed explicit axiom checks. No placeholders, new axioms, native decisions or Python probes were used.

## Lean statements

Declarations follow in dependency order, copied from the modules with theorem proofs omitted. See the linked files for implicit variables and opens.

### [DeadCap.lean](../../../lean/LogicUnity/Lanes/AstraA9/DeadCap.lean)

```lean
def firstEntry := frame base 0 1 2 3++[w4 3 4 5]

private theorem small_M (g : G P) (c : Raw.case P=.M) (m : M P=some Q)
    (l : P.length≤5) (pre : P.dropLast <+: firstEntry) : Q.length≤5

private theorem small_limit (v : Valid P) (c : Raw.case P=.limit) {n : ℕ}
    (e : rawStep P n=some Q) (l : P.length≤5) (pre : P.dropLast <+: firstEntry)
    (out : firstEntry <+: Q) : False

theorem firstEntry_terminal (u : Under Floor.F P) (p : firstEntry <+: P) :
    P=firstEntry

theorem deadCap_excluded :
    ¬ Under Floor.F RawFloorDeadCap.book ∧
    ¬ Under Floor.F (RawFloorDeadCap.book++[w4 6 8 9]) ∧
    ¬ Under Floor.F RawFloorDeadCap.capped
```

### [StackAction.lean](../../../lean/LogicUnity/Lanes/AstraA9/StackAction.lean)

```lean
abbrev Env := ℕ → ℕ → List ℕ → Pat → Prop

def Allows (K : Env) (h b : ℕ) (L : List ℕ) (i : ℕ) (T : Pat) :=
  0<T.length ∧ ∀ f, Over h b i f → (∀ a∈L,f a<f i) → ∀ D : Pat, f b+D.length=f i →
    K (f h) (f b) (L.map f) D → Safe (f h) (f b) (D++tr f T) ∧
      Uniform.Live (f h) (f b) (D++tr f T)

def initial : Env := fun h b L D => L=[] ∧ Good h b D

def push (K : Env) : Env
  | h,b,c::L,D => b<c ∧ (∀ a∈L,a<c) ∧ ∃ A S, D=A++S ∧ b+A.length=c ∧
      K h b L A ∧ Allows K h b L c S
  | _,_,[],_ => False

theorem Allows.map (t : Allows K h b L i T) (a : Over h b i f) :
    Allows K (f h) (f b) (L.map f) (f i) (tr f T)

theorem Allows.apply (t : Allows K h b L i T) (hh : 3<h) (hb : h<b) (bi : b< i)
    (l : ∀ a∈L,a< i) (e : b+D.length=i) (k : K h b L D) :
    Safe h b (D++T) ∧ Uniform.Live h b (D++T)

theorem Allows.join (t : Allows (push K) h b (c::L) i T)
    (s : Allows K h b L c S) (e : c+S.length=i) : Allows K h b L c (S++T)

def levels : ℕ → Env
  | 0 => initial
  | n+1 => push (levels n)

theorem allows_nil :
    Allows (levels 0) h b [] i T ↔ Stem h b i T

theorem Allows.slide (t : Allows K h b L i T) (hh : 3<h) (hb : h<b) (bi : b< i)
    (l : ∀ a∈L,a< i) (d) : Allows K h b L (i+d) (tr (sh i d) T)

theorem Allows.more (t : Allows (levels n) h b L i T) (e : b+D.length=i) (k : levels n h b L D) :
    levels n h b L (D++T)

theorem Allows.repeat (t : Allows (levels n) h b L i T) (hh : 3<h) (hb : h<b)
    (bi : b< i) (l : ∀ a∈L,a< i) (e : b+D.length=i) (k : levels n h b L D) (m) :
    levels n h b L (D++copies i T m)

theorem levels.get (k : levels n h b L D) (hh : 3<h) (hb : h<b) :
    Safe h b D ∧ Uniform.Live h b D
```

### [StackMobile.lean](../../../lean/LogicUnity/Lanes/AstraA9/StackMobile.lean)

```lean
theorem levels.lower (k : levels n h b L D) : ∀ x∈L,b<x

theorem levels.map (k : levels n h b L D) (a : At h b f) :
    levels n (f h) (f b) (L.map f) (tr f D)

theorem levels.good (k : levels n h b L D) : Good h b D

def OnStack (i j : ℕ) (E : Pat) :=
  ∀ n h b L (D T : Pat), 3<h → h<b → b< i → (∀ a∈L,a< i) →
    b+D.length=i → i+T.length=j → levels n h b L D →
    Allows (levels n) h b L i T → Uniform.Live h b (D++T++E)

theorem Allows.extend (x : Allows (levels n) h b L i T) (y : Mobile OnStack i j E)
    (ad : i+T.length=j) : Allows (levels n) h b L i (T++E)

theorem Allows.many (x : Allows (levels n) h b L i T) (y : Mobile OnStack i j E)
    (ad : i+T.length=j) (hi : 3< i) (m) : Allows (levels n) h b L i (T++copies j E m)

theorem onStack (x : Uniform.Live i j E) : OnStack i j E

theorem Allows.child (x : Allows (levels n) h b L i T) (y : Good i j E) (ad : i+T.length=j) :
    Allows (levels n) h b L i (T++E)
```

### [StackRead.lean](../../../lean/LogicUnity/Lanes/AstraA9/StackRead.lean)

```lean
theorem levels.prefix (k : levels n h b L D) (m : c∈L) :
    ∃ A, A <+: D ∧ Good h b A ∧ b+A.length=c

theorem levels.receive (k : levels n h b L D) (m : p∈L) (e : b+D.length=i)
    (g : Good p i E) : Good h b (D++E)

theorem root_mark (m : c∈L) :
    Allows (levels n) h b L i [w5 h b c i]

theorem node_mark (m : c∈L) (u : p∈L) :
    Allows (levels n) h b L i [w6 h b c p i]
```

### [StackTail.lean](../../../lean/LogicUnity/Lanes/AstraA9/StackTail.lean)

```lean
inductive Chart (a : ℕ) : ℕ → Pat → Prop
  | nil (i : ℕ) : Chart a i []
  | step {i : ℕ} {r : R} {B : Pat} : (r=rt i ∨ ∃ p, a≤p ∧ p< i ∧ r=pt p i) →
      Chart a (i+1) B → Chart a i (r::B)

theorem chart_action (x : Chart a i B) (lo : 3≤a) (ai : a ≤ i) (m : c∈j::L)
    (marks : ∀ p, a≤p → p< i → rename h b c p∈j::L)
    (s : Allows (levels n) h b L j S) (len : j+S.length=rename h b c i) :
    Allows (levels n) h b L j (S++tr (rename h b c) B)

theorem chart_acts (v : Valid U) (act : Two.ActsOn U)
    (x : Chart (U.length+1) (U.length+1) B) : Two.ActsOn (U++B)
```

### [Repeated.lean](../../../lean/LogicUnity/Lanes/AstraA9/Repeated.lean)

```lean
theorem repetition : Repetition

theorem bo_ranked : Ranked Named.bo

theorem residual : Residual

theorem floor_ranked : Ranked Floor.F

theorem all_copies (hh : 3<h) (u : Under Floor.F (block P h))
    (a : Under P (U++[rt (U.length+1)])) (k : ℕ) : Ranked (many P h U k)
```

### [Bridges.lean](../../../lean/LogicUnity/Lanes/AstraA9/Bridges.lean)

```lean
theorem repetition_insertions : Repetition ↔
    ∀ n, Ranked (Floor.bare (n+1)) → Two.Insertions (Floor.bare (n+1)) (5+2*n)

theorem repetition_frames : Repetition ↔ LongFrame ∧ OverFrame
```

### [CopyStep.lean](../../../lean/LogicUnity/Lanes/AstraA9/CopyStep.lean)

```lean
def start (h : ℕ) (U : Pat) (k : ℕ) := h+2+(bodyAt h U).length*k

def last (P : Pat) (h : ℕ) (U : Pat) (k : ℕ) (X : Pat) :=
  Two.image (many P h U k) (rename h (h+1) (start h U k)) X

theorem address (ad : P.length+1=h) (U k) :
    (many P h U k).length+1=start h U k

theorem append_last (hh : 3<h) (P U k) :
    many P h U (k+1)=last P h U k U

theorem internal (A : Two.Assignment d f) (ad : V.length=d+1) (pos : 0<f 0)
    (v : Valid X) (g : G (X++[r])) (lo : 2≤cutLo r)
    (w : G (Two.image V f (X++[r]))) (m : ℕ) :
    rawStep (Two.image V f (X++[r])) m =
      (rawStep (X++[r]) m).map (Two.image V f)

theorem step_last (hh : 3<h) (ad : P.length+1=h)
    (v : Valid X) (g : G (X++[r])) (lo : 2≤cutLo r)
    (w : G (last P h U k (X++[r]))) (m : ℕ) :
    rawStep (last P h U k (X++[r])) m =
      (rawStep (X++[r]) m).map (last P h U k)

theorem simulation (hh : 3<h) (ad : P.length+1=h)
    (v : Valid X) (g : G (X++[r])) (lo : 2≤cutLo r)
    (a : G (last P h U k (X++[r]))) (b : G (last P h U (k+1) (X++[r])))
    (s : rawStep (last P h U (k+1) (X++[r])) n=some Q) :
    ∃ Y, rawStep (X++[r]) n=some Y ∧ Q=last P h U (k+1) Y ∧
      rawStep (last P h U k (X++[r])) n=some (last P h U k Y)
```

### [CopyRead.lean](../../../lean/LogicUnity/Lanes/AstraA9/CopyRead.lean)

```lean
def stored (h : ℕ) (U : Pat) (k : ℕ) :=
  [pt h (h+1)]++copies (h+2) (bodyAt h U) k

theorem many_stored (P h U k) : many P h U k=P++[rt h]++stored h U k

theorem stored_length (h U k) : h+1+(stored h U k).length=start h U k

theorem book_long (q : Book U) : Two.LongTail U

theorem stored_enclosed (hh : 3<h) (q : Book U) (k) :
    Two.Enclosed h (h+1) (stored h U k)

theorem stored_good (hh : 3<h) (u : Under Floor.F (block P h))
    (a : Under P (U++[rt (U.length+1)])) (k : ℕ) :
    Good h (h+1) (stored h U k)

inductive Across (h b c : ℕ) : ℕ → R → ℕ → Prop
  | entry : Across h b c c (w4 h b c) b
  | root (i : ℕ) : Across h b c i (w5 h b c i) c
  | node (j i : ℕ) : Across h b c i (w6 h b c j i) j

theorem classify (g : G X) (h b c : ℕ) :
    (X=base ∧ Across h b c c (mapRow (rename h b c) (w4 0 1 2)) b) ∨
    ∃ Y r, X=Y++[r] ∧ Valid Y ∧
      (2≤cutLo r ∨ ∃ y, Across h b c (rename h b c (Y.length+1))
        (mapRow (rename h b c) r) y)

theorem across_read (hh : 3<h) (ad : P.length+1=h) (d : Good h (h+1) (stored h U k))
    (l : Across h (h+1) (start h U k) i r y) (e : (many P h U k++T).length+1=i)
    (g : G (many P h U k++T++[r])) :
    spanRows (many P h U k++T) r=stored h U k ∧
    Branch (many P h U k++T++[r])
      (fun _=>many P h U k++T++tr (action h (h+1) i y) (stored h U k))
```

### [Receive.lean](../../../lean/LogicUnity/Lanes/AstraA9/Receive.lean)

```lean
def universal (P : Pat) := ∀ w, Persistent w → Acts w P

def names (l : Level w) := rename l.h l.b l.c

theorem offset (l : Level w) (lo : 2≤ i) (n : ℕ) :
    names l (i+n)=names l i+n

inductive Series (w : World) (l : Level w) (p i : ℕ) : Pat → Prop
  | nil : Series w l p i []
  | add {T E : Pat} : Series w l p i T → Block w.push l p (i+T.length) E →
      Series w l p i (T++E)

def Ready (P : Pat) (p : ℕ) :=
  ∀ w, Persistent w → ∀ (l : Level w) E,
    Series w l (names l p) (names l (P.length+1)) E →
    Two.Param.Stem w l.prev l.h l.b l.c (body l.h l.b l.c P++E)

theorem Ready.acts (q : Ready P p) (v : Valid P) : Two.ActsOn P

theorem root_ready (v : Valid P) (q : universal P) (ad : P.length+1=p) :
    Ready (P++[rt p]) p

theorem attached (x : Block w.push l p i D) (s : Series w l i (i+D.length) E) :
    Block w.push l p i (D++E)

theorem extend (x : Two.Param.Stem w.push l h b i S) (s : Series w l i (i+S.length) E) :
    Two.Param.Stem w.push l h b i (S++E)

def Patch (p i : ℕ) (D : Pat) :=
  ∀ w, Persistent w → ∀ l : Level w,
    Block w.push l (names l p) (names l i) (tr (names l) D)

theorem point (lo : 3≤ i) (p) : Patch p i [pt p i]

theorem Ready.attach (x : Ready P p) (v : Valid P) (ad : P.length+1=i)
    (t : Patch p i D) : Ready (P++D) i

theorem Ready.node (x : Ready P p) (v : Valid P)
    (w : Valid (P++[pt p (P.length+1)])) :
    Two.ActsOn (P++[pt p (P.length+1)])
```

### [Replica.lean](../../../lean/LogicUnity/Lanes/AstraA9/Replica.lean)

```lean
theorem stem_join {x : w.Ctx} (t : Two.Param.Stem w x h b c S)
    (u : Two.Param.Stem w x h b i T) (ad : c+S.length=i) :
    Two.Param.Stem w x h b c (S++T)

def Part (h b c : ℕ) (T : Pat) :=
  ∀ w, Persistent w → ∀ l : Level w, Two.Param.Stem w.push l
    (names l h) (names l b) (names l c) (tr (names l) T)

theorem Part.join (u : Part h b c S) (t : Part h b i T) (lo : 2≤c)
    (ad : c+S.length=i) : Part h b c (S++T)

theorem repeat_part (hh : 3<h) (u : universal U) (k) :
    Part h (h+1) (start h U k)
      (tr (sh (h+2) ((bodyAt h U).length*k)) (bodyAt h U))

theorem Patch.append (d : Patch h b D) (s : Part h b c S) (lo : 2≤b)
    (eq : b+D.length=c) : Patch h b (D++S)

theorem stored_patch (hh : 3<h) (u : universal U) (k) :
    Patch h (h+1) (stored h U k)

theorem replica_split (hh : 3<h) (u : universal U) (lt : j<k) :
    ∃ S, stored h U k=stored h U j++S ∧ Part h (h+1) (start h U j) S

theorem Ready.inside (q : Ready P h) (v : Valid P) (ad : P.length+1=b)
    (d : Patch h b D) (eq : b+D.length=c) (t : Part h b c T) :
    Ready (P++(D++T)) c

theorem replica_ready (hh : 3<h) (v : Valid P) (ad : P.length+1=h)
    (p : universal P) (u : universal U) (vr : Valid (P++[rt h])) (lt : j<k) :
    Ready (many P h U k) (start h U j)
```

### [NodeTest.lean](../../../lean/LogicUnity/Lanes/AstraA9/NodeTest.lean)

```lean
def Minimal (Y : Pat) (p : ℕ) :=
  let Z := Y++[pt p (Y.length+1)]
  Under Floor.F Z ∧ Book Y ∧ Live Y (.aim p) ∧ ¬ Ready Y p ∧
    ¬ Two.ActsOn Z ∧ Two.ActsOn Y ∧ (∀ k, Two.ActsOn (Two.spreadAt Y p k)) ∧
    ∀ Q, Relation.TransGen (StepR rawStep) Q Z → Two.ActsOn Q

theorem minimize (a : Under Floor.F P) (bad : ¬ Two.ActsOn P) :
    ∃ Y p, Under P (Y++[pt p (Y.length+1)]) ∧ Minimal Y p

theorem break_minimal (a : Under Floor.F U) (t : BreakAtNode U) :
    ∃ Y p, Under U (Y++[pt p (Y.length+1)]) ∧ Minimal Y p

theorem Minimal.no_chart (t : Minimal P p) (v : Valid H) (x : Two.ActsOn H)
    (e : P++[pt p (P.length+1)]=H++B) :
    ¬ StackAction.Chart (H.length+1) (H.length+1) B

theorem Minimal.no_replica (t : Minimal (many P h U k) (start h U j))
    (hh : 3<h) (ad : P.length+1=h) (pa : universal P) (u : universal U) : k≤j

theorem bare_replica (n m : ℕ) (ad : (Floor.bare n).length+1=h)
    (hh : 3<h) (lt : j<k) (v : Valid
      (many (Floor.bare n) h (Floor.bare m) k++[pt (start h (Floor.bare m) j)
        ((many (Floor.bare n) h (Floor.bare m) k).length+1)])) :
    Two.ActsOn (many (Floor.bare n) h (Floor.bare m) k++[pt (start h (Floor.bare m) j)
        ((many (Floor.bare n) h (Floor.bare m) k).length+1)])

theorem firstEntry_occurs : Under Floor.F firstEntry
```

### [Interrupted.lean](../../../lean/LogicUnity/Lanes/AstraA9/Interrupted.lean)

```lean
inductive Group (i : ℕ) (T : Pat) : ℕ → Pat → Prop
  | seed (d : ℕ) : Group i T (i+d) (tr (sh i d) T)
  | more {j : ℕ} {B E : Pat} : Group i T j B → Good j (j+B.length) E →
      Group i T j (B++E)

inductive Interrupted (i : ℕ) (T : Pat) : Pat → Prop
  | nil : Interrupted i T []
  | add {S B : Pat} : Interrupted i T S → Group i T (i+S.length) B →
      Interrupted i T (S++B)

theorem uninterrupted (i T n) : Interrupted i T (copies i T n)

theorem Allows.group (t : Allows (levels n) h b L i T) (hh : 3<h) (hb : h<b)
    (bi : b< i) (low : ∀ a∈L,a< i) (g : Group i T j B) : Allows (levels n) h b L j B

theorem Allows.interrupt (t : Allows (levels n) h b L i T) (hh : 3<h) (hb : h<b)
    (bi : b< i) (low : ∀ a∈L,a< i) (eq : b+D.length=i) (y : levels n h b L D)
    (g : Interrupted i T S) : levels n h b L (D++S)

theorem return_earlier (t : Allows (levels n) h b L i T) (hh : 3<h) (hb : h<b)
    (bi : b< i) (low : ∀ a∈L,a< i) (eq : b+D.length=i) (y : levels n h b L D)
    (g : Interrupted i T S) (mem : p∈L) (z : Good p (i+S.length) E) :
    Good h b (D++S++E)

theorem concat_rank (hh : 3<h) (ad : P.length+1=h) (q : Book U)
    (r : Ranked (many P h U k)) (act : Two.ActsOn V)
    (g : Interrupted (start h U k) (Two.body h (h+1) (start h U k) V) S)
    (v : Valid (many P h U k++S)) (s : Stable (many P h U k++S)) :
    Ranked (many P h U k++S)

theorem append_acting (hh : 3<h) (ad : P.length+1=h) (q : Book U)
    (r : Ranked (many P h U k)) (act : Two.ActsOn U)
    (v : Valid (many P h U (k+1))) (s : Stable (many P h U (k+1))) :
    Ranked (many P h U (k+1))
```
