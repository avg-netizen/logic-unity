# I1-completion, tenth run

**BO remains open.** I proved the exact descent at every internal `Need.read` below the floor. The root case leads to a second problem when a translated history is used more than once. The only copy rule needed there is W6 with a receiving interval of length greater than one. Its first output pointer and every plain repetition are already ranked. What remains is to append **one** shifted suffix after copies separated by other blocks. I found a literal example of the separation and no counterexample to rank.

Import `LogicUnity.Lanes.AstraA7.RepeatNeed` for the entire run. The namespace is `LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two`. [RepeatPointer](#repeatpointerlean) has the narrowest test. [RepeatSix](#repeatsixlean) and [RepeatBO](#repeatbolean) have the simpler one. The [appendix](#lean-statements) copies all statements.

## The requests from run 9

Keep the earlier receiver `V` fixed, with `V.length+1=b`. Use `f = rename h b (b+1)`. Then `placed U V h b` is `V ++ [pt h b] ++ tr f (U.drop 1)`. Write `spreadAt U p k` for the prefix through row `p-1` followed by `k` shifted copies of the remaining suffix.

* I used the floor lane's `AstraA9.Closed.under_floor`. At a low six, `Live.levelInfo` says that a level starting with 0 and 1 must be the base level, since any other level requires an edge with first name at least 3. Thus `no_long_read` gives `x=2` and there is no replay. The recursive request in `Need.read` uses just the first row of the old pattern. Only `Need.start` is possible there.
* `Need.source` locates every request above `b` after a single old `Route` followed by a read. At `b+1`, `need_head` gives exactly the old roots along those routes. Above `b+1`, the old row is `pt y (U.length+1)` for `y≥3`. The image makes one M call to a pointer at `f y`. Its full limit family agrees with the images of the old children by `internal_read`.
* The identity `Assignment.spread` holds for **every** finite count. At the old pointer, `spread_strict` takes a proper prefix of a sufficiently long dyadic child, using the old rank to turn that prefix into strict accessibility descent. This works even for zero copies. `Need.inner` therefore gives the following precise answer for the internal target.

```lean
theorem Need.inner (n : Need P V h b Z p) (u : Under Floor.F P) (r : Ranked P)
    (hb : h<b) (ad : V.length+1=b) (hi : b+1<p) (k) :
    ∃ Q,Relation.TransGen (StepR rawStep) Q P ∧ Under P Q ∧
      spreadAt Z p k=placed Q V h b
```

The predecessor has rank, but one still needs the induction hypothesis for its **image**. `repeat_iff` performs that induction. `Need.all_counts` then ranks all generated repetitions assuming the root tests and the initial placement. For BO the resulting equivalence is

```lean
theorem floor_roots :
    Ranked Named.bo ↔ ∀ n,Ranked (Floor.bare (n+1)) →
      ∀ U,RootAt (Floor.bare (n+1)) (5+2*n) U →
        ∀ k,Ranked (stackAt (Floor.bare (n+1)) (5+2*n) U k)
```

Here and below put `P = Floor.bare (n+1)`, `h = 5+2*n`, `b = h+1`, `V = host P h = P++[rt h]`. At a selected old root after U, repeat its entire translated body starting at `b+1` over `V++[pt h b]`. `RootAt` includes both occurrences and rank of the placed prefix. `RootAt.under` puts each stack under F. `RootAt.acts` settles every U satisfying run 9's `ActsOn`. Unlike the initial finite generator, this version can visit old histories below limit calls. I have no finiteness claim for the resulting set of roots.

## Moving the earlier copies

The new general result is `enclosed_good`. An interval D starting at b is `Enclosed h b` when it begins with `pt h b` and each later row satisfies one of two conditions.

1. It has at least four entries, all equal to h or at least b.
2. It is a six-entry base pointer with its last three names at least b.

For `3<h<b`, rank of a valid stable `U++D` with `U.length+1=b` implies `Good h b D`. This permits arbitrary forward shifts of D and a change of the external name h subject to `At`. There is no floor hypothesis. `enclosed_ind` gives the stronger induction principle for other tests and keeps the interval enclosed through the induction.

The first pointer is the only base pointer that can address h. A high call copying it must start its interval at b and redirect h into the interval of names at least b. Other internal pointers stay internal. For later high rows, the lower cut and, when suitable, lower gap endpoint are at least b. `zone_call` uses the wide lane's `Ren.mirror` for the copy, compares predecessor chains through `Band.mirror_iff`, then compares every completion packet with its shifted addresses. A limit pointing to b repeats the shorter enclosed prefix. Limits pointing beyond b commute with the mapping by `Ren.lay`. These facts allow induction on the accessible pattern, including when the receiver already contains previous copies.

`Local` keeps V fixed and allows arbitrary finite forward shifts of a body S. It quantifies over intervening enclosed intervals D of the matching length with `V++D` ranked, and only requires ranking the result when it occurs under F. `Local.repeat` iterates this property. `local_action` reattaches D after S with h sent to the start of S. Its proof uses `enclosed_ind` on D, with the pointed limit case supplied by `Local.repeat`.

## Only one W6 copy rule

```lean
theorem floor_six : Ranked Named.bo ↔
    ∀ n,Ranked (Floor.bare (n+1)) → LaterSix (Floor.bare (n+1)) (5+2*n)
```

`Carries V h b U` means that the translated body of U may be appended after any such D. `six_carries` proves this by old accessibility under the test `LaterSix`. The leading W4 follows from `enclosed_good`, `leading` and the fresh strong root. A W5 sends h to the start of the body, exactly `local_action` with the strict prefix induction hypothesis. A W6 over the singleton D is already covered by `internal_read`.

For a longer D let `c=b+D.length`. Suppose `U++[pt p (U.length+1)]` is under P, with U valid and `LongTail`, and `3≤p≤U.length`. `ReadyAt` includes the rank of this old limit and the induction hypothesis `Carries V h b (spreadAt U p k)` for **all** k. Put

```text
S = body h b c U                  Z = V ++ D ++ S
j = c + (p-2)                     i = c + S.length = Z.length+1
W = Z ++ [([h,b,c,j,i,i+1],3)]   X = Z ++ tr (action h b i j) D
```

Assume `Enclosed h b D`, `Ranked (V++D)`, `Ranked Z` and `Under Floor.F W`. The entire remaining test in `floor_six` is `Ranked X`. This W6 copies D, redirects h to j and shifts b to i. `six_branch` identifies the exact child. `ReadyAt.pointer` proves that `ask Z j` is under X, is ranked and has a live aim j in Z. Every `spreadAt Z j k` lies under this pointer and is ranked. This last fact uses the old induction hypothesis and commutation with the assignment starting at c.

## One shifted append after insertions

```lean
theorem floor_insertions : Ranked Named.bo ↔
    ∀ n,Ranked (Floor.bare (n+1)) → Insertions (Floor.bare (n+1)) (5+2*n)
```

Use the same W6 data. Split Z just before j as `H++B`. Consider a sequence G of copies of B. Each copy starts immediately after the preceding material and shifts the names from j forward accordingly. After each copy starting at address a, allow zero or more enclosed blocks whose first pointer addresses **a**, each block beginning at the next available address. This is `Sequence j B G`. The single append in question is

```text
Y = H ++ G ++ tr (sh j G.length) B
```

The history `H++G` is ranked. Only require `Ranked Y` if G differs from every plain stack, `Under X Y` holds and `Under (ask Z j) Y` fails. We can also exclude `Split h c j S`, meaning that S splits at j into a `Stem` and a `Layer`. The earlier context H and the addresses in the inserted blocks are literal.

* `Reuse` carries the append property at every forward shift. `Reuse.repeat` and `reuse_done` handle repetition at a pointer. `reuse_step` handles the other branches by extending a copy by another enclosed block. Applying `enclosed_ind` to D and redirecting h to j gives `mixed_action`. Plain G is supplied by `ReadyAt`. This proves `floor_interleaved`.
* `rank_stem` gives a rank extension over any ranked enclosed receiver following a fresh root, subject to validity and stability. At a split, `Layer.point` absorbs W6 and `rank_stem` ranks W itself. Hence every Y under X is ranked. This gives `floor_remaining`. In particular `group_split` handles a leading pair and then a translated root followed by any number of W6 rows pointing to that root.
* Finally `ReadyAt.pointer` and rank inheritance remove everything under the first output pointer. The reverse implication needed for exactness follows from rank inheritance under F. No argument here assumes the grammar by sampling.

## Failed shortcut and literal occurrence

It is false that the next copy must always follow a plain stack. From the repository root run

```bash
python3 -B lanes/astra/I1-completion/interleave.py
```

The script uses `blp.py`. It starts at `E(F,2) = bare(4)` and checks a short sequence of M calls, limit calls and prefix passages. Here is the W6 reached, with the base included.

```text
(0,1,2)/1 (0,1,2,3)/1
(0,1,2,3,4)/2 (2,3,4,5)/1
(0,1,2,5,6)/2 (2,5,6,7)/1
(0,1,2,7,8)/2 (2,7,8,9)/1
(0,1,2,9,10)/2 (0,1,2,9,10,11)/3
(9,10,11,12)/1 (9,10,11,12,13)/2 (11,12,13,14)/1
(9,10,11,14,15)/2 (11,14,15,16)/1
(9,10,16,17)/1 (9,10,16,17,18)/2 (9,10,16,17,18,19)/3
```

Here `P=bare(3)`, `h=9`, `b=10`, `c=16`, `j=17`, `i=18`, `p=3`, and `U=base++[rt 3]`. Below its child X the two suffixes from address 17 are

```text
plain  (9,10,16,17,18)/2 (9,10,16,18,19)/2
mixed  (9,10,16,17,18)/2 (0,1,2,17,18,19)/3 (9,10,16,19,20)/2
```

The pointer at 18 refers to 17, so the next root lands at 19. This is computational evidence about placement. The script establishes no ranks or non-reachability. The shape actually falls in `group_split` at k = 0, hence is covered under the ranked receiver premise. It is **not** a counterexample to repetition or an instance of the final unsolved test.

## Where the proof stops

I conjecture that the live aim permits the shifted append in `Insertions`. The evidence is the exact old descent for arbitrary plain counts, closure under reattaching an entire enclosed block at a body start, and the split case. A naive attempt to apply `Carries` again loses the intervening blocks. It moves the whole translated body forward, while at an interior target the rows between c and j must stay fixed. Nor do I know how to get `Layer` for an arbitrary suffix just from rank.

**Next step.** Prove a version of `Local` at a live aim j with H fixed. In the induction for a shifted copy, separate calls that read across j from calls contained in the copy. At the first crossing, use `AstraA9.Live.split` to constrain the earlier level or link that survived, and carry the insertion hypothesis for that older address as well. The needed conclusion is exactly the single append above. The current proof controls the external name h and a whole-body start c, but lacks this simultaneous hypothesis for interior addresses.

## Verification

On branch `work/i1-recovery-20261212` I added the 18 Lean modules below, [interleave.py](interleave.py) and this report. No commit or push. I used the other lane's compiled `LogicUnity.Lanes.AstraA9.Closed` in `RepeatFloor`. No other lane sources were edited. All 18 modules compiled with no warnings. I checked the `#print axioms` results by name against all 89 theorem declarations. The union was `propext`, `Classical.choice`, `Quot.sound`. No placeholders, native decisions or unfinished exploratory modules in the set.

To reproduce with the dependencies already built, run from the repository root

```bash
cd lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
d=LogicUnity/Lanes/AstraA7
for n in RepeatMap RepeatRead RepeatFrontier RepeatSeat RepeatFloor \
  RepeatRows RepeatPackets RepeatGap RepeatMobile RepeatLocal \
  RepeatImage RepeatSix RepeatBO RepeatIntervals RepeatMixed \
  RepeatLayer RepeatPointer RepeatNeed
do
  lean -j3 -o ".lake/build/lib/lean/$d/$n.olean" "$d/$n.lean" || exit 1
done
```

## Lean statements

The following declarations are copied with proofs omitted. The linked files supply the open namespaces and implicit variables.

### [RepeatMap.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatMap.lean)

```lean
def spreadAt (U : Pat) (p k : ℕ) :=
  U.take (p-1)++copies p (U.drop (p-1)) k

theorem Assignment.spread (A : Assignment d f) (ad : V.length=d+1)
    (lo : 2≤p) (hi : p≤U.length+1) (k) :
    spreadAt (image V f U) (f p) k=image V f (spreadAt U p k)

theorem spread_step (lo : 3≤p) (v : Valid (U++[pt p i])) (m) :
    StepR rawStep (spreadAt U p (2^(m+1))) (U++[pt p i])

theorem spread_prefix (U : Pat) (p k : ℕ) :
    spreadAt U p k <+: spreadAt U p (2^(k+1))

theorem spread_under (lo : 3≤p) (v : Valid (U++[pt p i])) (k) :
    Under (U++[pt p i]) (spreadAt U p k)

theorem spread_strict (lo : 3≤p) (v : Valid (U++[pt p i])) (s : Stable (U++[pt p i]))
    (r : Ranked (U++[pt p i])) (k) :
    Relation.TransGen (StepR rawStep) (spreadAt U p k) (U++[pt p i])

theorem LongTail.spread (l : LongTail U) (lo : 3≤p) (hi : p≤U.length) (k) :
    LongTail (spreadAt U p k)
```

### [RepeatRead.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatRead.lean)

```lean
theorem placed_size (v : Valid U) (hb : h<b) (ad : V.length+1=b) :
    (placed U V h b).length+1=rename h b (b+1) (U.length+1)

theorem no_replay (hh : 3<h) (hb : h<b) (ad : V.length+1=b) (v : Valid U)
    (a : ReadAt (U.length+1) t 2 p)
    (w : Valid (placed (U++[t]) V h b)) (s : Stable (placed (U++[t]) V h b)) :
    Branch (placed (U++[t]) V h b) (fun _=>ask (placed U V h b) (rename h b (b+1) p))

theorem placed_spread (hb : h<b) (ad : V.length+1=b)
    (lo : 2≤p) (hi : p≤U.length+1) (k) :
    spreadAt (placed U V h b) (rename h b (b+1) p) k=placed (spreadAt U p k) V h b

theorem internal_read (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (v : Valid U) (lo : 3≤p) (hi : p≤U.length)
    (w : Valid (placed (U++[pt p (U.length+1)]) V h b))
    (s : Stable (placed (U++[pt p (U.length+1)]) V h b)) :
    Branch (placed (U++[pt p (U.length+1)]) V h b)
      (fun m=>placed (spreadAt U p (2^(m+1))) V h b)

theorem ask_all (lo : 3≤p) (v : Valid (ask U p)) (s : Stable (ask U p)) :
    Ranked (ask U p) ↔ ∀ k,Ranked (spreadAt U p k)

theorem root_read (hh : 3<h) (hb : h<b) (ad : V.length+1=b) (v : Valid U)
    (w : Valid (placed (U++[rt (U.length+1)]) V h b))
    (s : Stable (placed (U++[rt (U.length+1)]) V h b)) :
    Ranked (placed (U++[rt (U.length+1)]) V h b) ↔
      ∀ k,Ranked (V++[pt h b]++copies (b+1) (body h b (b+1) U) k)
```

### [RepeatFrontier.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatFrontier.lean)

```lean
def AtRead (P V : Pat) (h b : ℕ) (U : Pat) (t : R) :=
  Valid U ∧ Under P (U++[t]) ∧ LongTail (U++[t]) ∧
  Under (placed P V h b) (placed (U++[t]) V h b) ∧ Ranked (placed U V h b)

def Roots (P V : Pat) (h b : ℕ) :=
  ∀ U,AtRead P V h b U (rt (U.length+1)) →
    ∀ k,Ranked (V++[pt h b]++copies (b+1) (body h b (b+1) U) k)

def Replays (P V : Pat) (h b : ℕ) :=
  ∀ U t x y,AtRead P V h b U t → ReadAt (U.length+1) t x y → 2<x →
    Ranked (placed (U++[t]) V h b)

theorem placed_pre (v : Valid P) (V h b) : placed base V h b <+: placed P V h b

theorem repeat_iff (v : Valid P) (s : Stable P) (r : Ranked P) (l : LongTail P)
    (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (w : Valid (placed P V h b)) (sw : Stable (placed P V h b))
    (start : Ranked (placed base V h b)) :
    Ranked (placed P V h b) ↔ Roots P V h b ∧ Replays P V h b
```

### [RepeatSeat.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatSeat.lean)

```lean
def home (P : Pat) (h : ℕ) := placed P (P++[rt h]) h (h+1)

theorem home_step (_hh : 3<h) (ad : P.length+1=h) (w : Valid (top P h)) (s : Stable (top P h)) :
    StepR rawStep (home P h) (top P h) ∧ (Ranked (top P h) ↔ Ranked (home P h))

theorem fresh_rank (hh : 3<h) (ad : P.length+1=h) (r : Ranked P)
    (x : ActsOn U) (w : Valid (placed U (P++[rt h]) h (h+1)))
    (s : Stable (placed U (P++[rt h]) h (h+1))) :
    Ranked (placed U (P++[rt h]) h (h+1))

theorem home_iff (v : Valid P) (s : Stable P) (r : Ranked P) (l : LongTail P)
    (hh : 3<h) (ad : P.length+1=h) (w : Valid (top P h)) (sw : Stable (top P h)) :
    Probe P h ↔ Roots P (P++[rt h]) h (h+1) ∧ Replays P (P++[rt h]) h (h+1)

theorem floor_home (n : ℕ) : Under Floor.F (home (Floor.bare (n+1)) (5+2*n))

theorem floor_repeat :
    Ranked Named.bo ↔ ∀ n,
    let P := Floor.bare (n+1)
    let h := 5+2*n
    Ranked P → Roots P (P++[rt h]) h (h+1) ∧
      Replays P (P++[rt h]) h (h+1)
```

### [RepeatFloor.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatFloor.lean)

```lean
theorem no_long_read {x y : ℕ} (u : Under Floor.F (U++[t])) (v : Valid U)
    (a : ReadAt (U.length+1) t x y) : x=2

theorem no_replays (u : Under Floor.F P) : Replays P V h b

def RootAt (P : Pat) (h : ℕ) (U : Pat) :=
  AtRead P (P++[rt h]) h (h+1) U (rt (U.length+1))

def stackAt (P : Pat) (h : ℕ) (U : Pat) (k : ℕ) :=
  seat P h++copies (h+2) (body h (h+1) (h+2) U) k

theorem floor_roots :
    Ranked Named.bo ↔ ∀ n,Ranked (Floor.bare (n+1)) →
      ∀ U,RootAt (Floor.bare (n+1)) (5+2*n) U →
        ∀ k,Ranked (stackAt (Floor.bare (n+1)) (5+2*n) U k)

theorem RootAt.under (a : RootAt P h U) (hh : 3<h) (ad : P.length+1=h)
    (z : Under Floor.F (home P h)) (k) : Under Floor.F (stackAt P h U k)

theorem RootAt.old (a : RootAt P h U) (v : Valid P) (s : Stable P) (r : Ranked P) :
    Stable U ∧ Ranked U ∧ LongTail U

theorem RootAt.acts (a : RootAt P h U) (hh : 3<h) (ad : P.length+1=h)
    (z : Under Floor.F (home P h)) (r : Ranked P) (x : ActsOn U) (k) :
    Ranked (stackAt P h U k)
```

### [RepeatRows.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatRows.lean)

```lean
def Tall (h b : ℕ) (r : R) := 4≤r.1.length ∧ ∀ x∈r.1,x=h ∨ b≤x

def Inside (h b : ℕ) (r : R) := Tall h b r ∨
  ∃ p i j,b≤p ∧ b≤ i ∧ b≤j ∧ r=([0,1,2,p,i,j],3)

def Zone (h b : ℕ) (x : ℕ) := x≤2 ∨ x=h ∨ b≤x

def Enclosed (h b : ℕ) (D : Pat) :=
  ∃ B,D=[pt h b]++B ∧ ∀ r∈B,Inside h b r

theorem Tall.map (z : Tall h b r) (m : ∀ x∈r.1,f x=h ∨ b≤f x) :
    Tall h b (mapRow f r)

theorem Tall.bounds (z : Tall h b r) (u : RowAt i r) (hb : h<b) :
    h≤hd r ∧ hd r<cutLo r ∧ b≤cutLo r ∧ (suitable r.1=true → b≤gapLo r)

theorem Inside.zone (z : Inside h b r) : ∀ x∈r.1,Zone h b x

theorem Enclosed.zone (z : Enclosed h b D) : OnRows (Zone h b) D

theorem Inside.move (z : Inside h b r)
    (lo : ∀ x,x≤2 → f x=x) (mid : f h=h ∨ b≤f h)
    (up : ∀ x,b≤x → b≤f x) : Inside h b (mapRow f r)

theorem Inside.applyRow (z : Inside h b r) (hh : 3<h) (hb : h<b)
    (u : RowAt i t) (tall : Tall h b t) (dm : ∀ x∈r.1,Dom t x) :
    Inside h b (mapRow (act t) r)

theorem inside_copy (z : Enclosed h b D) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (u : RowAt i t) (tall : Tall h b t) (fit : Fits t (spanRows (U++D) t)) :
    ∀ r∈tr (act t) (spanRows (U++D) t),Inside h b r
```

### [RepeatPackets.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatPackets.lean)

```lean
theorem Inside.faces (z : Inside h b r) (bi : b≤ i)
    (su : L≠[] → suitable r.1=true) (hi : ∀ x∈L,b≤x) :
    ∀ q∈Packets.faces r i L,Inside h b q

theorem At.renameZone (a : At h b f) (hh : 3<h) (hb : h<b)
    (ad : U.length+1=b) (eq : V.length+1=f b) : Ren U.length V.length (Zone h b) f

theorem At.packet (a : At h b f) (bi : b≤ i) (r : R) (hi : ∀ x∈L,b≤x) :
    tr f (Packets.faces r i L)=Packets.faces (mapRow f r) (i+(f b-b)) (L.map f)

theorem At.bumpRow (a : At h b f) (hh : 3<h) (hb : h<b) (bi : b≤ i) (k) (z : Inside h b r) :
    mapRow f (laterRow i k r)=laterRow (i+(f b-b)) k (mapRow f r)

theorem At.packets (a : At h b f) (hh : 3<h) (hb : h<b) (bi : b≤ i)
    (z : ∀ r∈B,Inside h b r) (p q : ℕ → R → Row)
    (work : ∀ k r,B[k]?=some r → suitable r.1=true →
      (p (i+k) r).map f=q (i+(f b-b)+k) (mapRow f r) ∧ ∀ x∈p (i+k) r,b≤x) :
    (∀ r∈Packets.attach p i B,Inside h b r) ∧
    tr f (Packets.attach p i B)=Packets.attach q (i+(f b-b)) (tr f B)
```

### [RepeatGap.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatGap.lean)

```lean
theorem zone_gap (F : Ren U.length V.length (Zone h b) f) (hb : h<b)
    (ad : U.length+1=b) (v : Valid (U++D)) (w : Valid (V++tr f D))
    (z : OnRows (Zone h b) D) (r0 : Inside h b r) (u : RowAt i r)
    (su : suitable r.1=true) (sz : i≤(U++D).length) :
    (inserted (U++D) (gapLo r) (gapHi r)).map f=
      inserted (V++tr f D) (gapLo (mapRow f r)) (gapHi (mapRow f r)) ∧
    ∀ x∈inserted (U++D) (gapLo r) (gapHi r),b≤x

theorem Enclosed.add (e : Enclosed h b D) (k : ∀ r∈B,Inside h b r) : Enclosed h b (D++B)

theorem zone_call (a : At h b f) (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (eq : V.length+1=f b) (z : Enclosed h b D) (tall : Tall h b t)
    (v : Valid (U++D++[t])) (s : Stable (U++D))
    (w : Valid (V++tr f D++[mapRow f t])) (l : Stable (V++tr f D))
    (ok : copied (V++tr f D++[mapRow f t])≠none) :
    ∃ E, Enclosed h b E ∧ StepR rawStep (U++E) (U++D++[t]) ∧
      Branch (V++tr f D++[mapRow f t]) (fun _=>V++tr f E)
```

### [RepeatMobile.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatMobile.lean)

```lean
theorem Enclosed.safe (z : Enclosed h b D) (_hh : 3<h) (hb : h<b)
    (v : Valid (U++D)) (a : At h b f) : Safe (f h) (f b) (tr f D)

theorem Enclosed.spread (z : Enclosed h b D) (hh : 3<h) (hb : h<b)
    (ad : U.length+1=b) (bp : b<p) (k) :
    Enclosed h b (D.take (p-1-U.length)++copies p ((U++D).drop (p-1)) k)

theorem Enclosed.map (z : Enclosed h b D) (a : At h b f) :
    Enclosed (f h) (f b) (tr f D)

def Bound (R : Test) : Test := fun h b D=>Enclosed h b D ∧ R h b D

theorem enclosed_ind (R : Test) (done : ∀ h b,R h b [pt h b])
    (step : ∀ h b D,Next (Bound R) h b D → R h b D)
    (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (z : Enclosed h b D) (v : Valid (U++D)) (s : Stable (U++D)) (r : Ranked (U++D)) :
    Mobile (Bound R) h b D

theorem enclosed_good (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (z : Enclosed h b D) (v : Valid (U++D)) (s : Stable (U++D)) (r : Ranked (U++D)) :
    Good h b D
```

### [RepeatLocal.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatLocal.lean)

```lean
def Local (V : Pat) (h b c : ℕ) (S : Pat) :=
  0<S.length ∧ ∀ d,
    (∀ r∈tr (sh c d) S,Inside h b r) ∧
    ∀ D : Pat,b+D.length=c+d → Enclosed h b D → Ranked (V++D) →
      Under Floor.F (V++D++tr (sh c d) S) → Ranked (V++D++tr (sh c d) S)

theorem Local.shift (a : Local V h b c S) (d) :
    Local V h b (c+d) (tr (sh c d) S)

theorem Local.get (a : Local V h b c S) (eq : b+D.length=c) (z : Enclosed h b D)
    (r : Ranked (V++D)) (u : Under Floor.F (V++D++S)) :
    Enclosed h b (D++S) ∧ Ranked (V++D++S)

theorem floor_pre {X Y : Pat} (a : Under Floor.F X) (p : Y <+: X) (l : 2≤Y.length) :
    Under Floor.F Y

theorem Local.repeat (a : Local V h b c S) (ad : V.length+1=b) (bc : 3<b)
    (eq : b+D.length=c) (z : Enclosed h b D) (r : Ranked (V++D)) (k)
    (u : Under Floor.F (V++D++copies c S k)) :
    Ranked (V++D++copies c S k)

theorem Enclosed.inner (a : Enclosed c i E) (bc : b≤c) (ci : c< i) (h) :
    ∀ r∈E,Inside h b r

def OnLocal (c i : ℕ) (E : Pat) :=
  ∀ (V D S : Pat) h b, V.length+1=b → 3<b → b+D.length=c → c+S.length=i →
    Enclosed h b D → Ranked (V++D) → Local V h b c S →
    Under Floor.F (V++D++S++E) → Ranked (V++D++S++E)

theorem Local.extend (a : Local V h b c S) (ad : V.length+1=b) (hi : 3<b) (bc : b≤c)
    (eq : c+S.length=i) (y : Mobile (Bound OnLocal) c i E) :
    Local V h b c (S++E)

theorem Local.many (a : Local V h b c S) (ad : V.length+1=b) (hi : 3<b) (bc : b≤c)
    (eq : c+S.length=i) (y : Mobile (Bound OnLocal) c i E) (n) :
    Local V h b c (S++copies i E n)

theorem local_done (c i) : OnLocal c i [pt c i]

theorem local_step (c i E) (e : Next (Bound OnLocal) c i E) : OnLocal c i E

theorem local_action (a : Local V h b c S) (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (eq : b+D.length=c) (z : Enclosed h b D) (r : Ranked (V++D))
    (l : c+S.length=i)
    (u : Under Floor.F (V++D++S++tr (action h b i c) D)) :
    Ranked (V++D++S++tr (action h b i c) D)
```

### [RepeatImage.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatImage.lean)

```lean
def Carries (V : Pat) (h b : ℕ) (X : Pat) :=
  ∀ (D : Pat) c,b+D.length=c → Enclosed h b D → Ranked (V++D) →
    Under Floor.F (image (V++D) (rename h b c) X) →
    Ranked (image (V++D) (rename h b c) X)

theorem body_shift (hh : 3<h) (hb : h<b) (bc : b<c) (X : Pat) (d) :
    tr (sh c d) (body h b c X)=body h b (c+d) X

theorem body_inside (v : Valid U) (l : LongTail U) (bc : b<c) :
    ∀ t∈body h b c U,Inside h b t

theorem Carries.localize (k : Carries V h b U) (hh : 3<h) (hb : h<b) (bc : b<c)
    (v : Valid U) (l : LongTail U) : Local V h b c (body h b c U)

theorem start_rank (hh : 3<h) (ad : P.length+1=h) (r : Ranked P)
    (eq : h+1+D.length=c) (z : Enclosed h (h+1) D) (rd : Ranked (P++[rt h]++D))
    (v : Valid (image (P++[rt h]++D) (rename h (h+1) c) base))
    (s : Stable (image (P++[rt h]++D) (rename h (h+1) c) base)) :
    Ranked (image (P++[rt h]++D) (rename h (h+1) c) base)

theorem root_output (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (eq : b+D.length=c) (z : Enclosed h b D) (rd : Ranked (V++D))
    (v : Valid U) (l : LongTail U) (k : Carries V h b U)
    (u : Under Floor.F (image (V++D) (rename h b c) U++
      [mapRow (rename h b c) (rt (U.length+1))])) :
    Ranked (image (V++D) (rename h b c) U++[mapRow (rename h b c) (rt (U.length+1))])
```

### [RepeatSix.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatSix.lean)

```lean
def host (P : Pat) (h : ℕ) := P++[rt h]

def ReadyAt (P : Pat) (h : ℕ) (U : Pat) (p : ℕ) :=
  Under P (U++[pt p (U.length+1)]) ∧ Valid U ∧ LongTail U ∧
    3≤p ∧ p≤U.length ∧ Ranked (U++[pt p (U.length+1)]) ∧
    ∀ k,Carries (host P h) h (h+1) (spreadAt U p k)

def LaterSix (P : Pat) (h : ℕ) :=
  ∀ U p,ReadyAt P h U p → ∀ (D : Pat) c,
    h+1+D.length=c → 1<D.length → Enclosed h (h+1) D →
    Ranked (host P h++D) →
    let S := body h (h+1) c U
    let i := c+S.length
    let j := c+(p-2)
    let Z := host P h++D++S
    Ranked Z → Under Floor.F (Z++[pointRow h (h+1) c j i]) →
      Ranked (Z++tr (action h (h+1) i j) D)

theorem point_eq (v : Valid U) (lo : 3≤p) :
    mapRow (rename h b c) (pt p (U.length+1))=
      pointRow h b c (c+(p-2)) (c+(body h b c U).length)

theorem six_branch (hh : 3<h) (ad : P.length+1=h)
    (eq : h+1+D.length=c) (z : Enclosed h (h+1) D) (rd : Ranked (host P h++D))
    (u : Under Floor.F (host P h++D++S++[pointRow h (h+1) c j i])) :
    Branch (host P h++D++S++[pointRow h (h+1) c j i])
      (fun _=>host P h++D++S++tr (action h (h+1) i j) D)

theorem six_output (hh : 3<h) (ad : P.length+1=h) (test : LaterSix P h)
    (a : ReadyAt P h U p) (eq : h+1+D.length=c) (z : Enclosed h (h+1) D)
    (rd : Ranked (host P h++D)) (rz : Ranked (image (host P h++D) (rename h (h+1) c) U))
    (u : Under Floor.F (image (host P h++D) (rename h (h+1) c) U++
      [mapRow (rename h (h+1) c) (pt p (U.length+1))])) :
    Ranked (image (host P h++D) (rename h (h+1) c) U++
      [mapRow (rename h (h+1) c) (pt p (U.length+1))])
```

### [RepeatBO.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatBO.lean)

```lean
theorem six_carries (u : Under Floor.F P) (r : Ranked P)
    (hh : 3<h) (ad : P.length+1=h) (test : LaterSix P h) :
    ∀ X,Under P X → LongTail X → Carries (host P h) h (h+1) X

theorem floor_six : Ranked Named.bo ↔
    ∀ n,Ranked (Floor.bare (n+1)) → LaterSix (Floor.bare (n+1)) (5+2*n)
```

### [RepeatIntervals.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatIntervals.lean)

```lean
inductive Chunk (j : ℕ) (B : Pat) (i : ℕ) : Pat → Prop
  | seed (d : ℕ) : j+d=i → Chunk j B i (tr (sh j d) B)
  | add {T E : Pat} : Chunk j B i T → Enclosed i (i+T.length) E → Chunk j B i (T++E)

inductive Sequence (j : ℕ) (B : Pat) : Pat → Prop
  | nil : Sequence j B []
  | add {G T : Pat} : Sequence j B G → Chunk j B (j+G.length) T → Sequence j B (G++T)

def Reuse (X H : Pat) (j : ℕ) (B : Pat) (i : ℕ) (S : Pat) :=
  0<S.length ∧ ∀ d, Chunk j B (i+d) (tr (sh i d) S) ∧
    ∀ G : Pat,Sequence j B G → j+G.length=i+d → Ranked (H++G) →
      Under X (H++G++tr (sh i d) S) → Ranked (H++G++tr (sh i d) S)

theorem Reuse.shift (a : Reuse X H j B i S) (d) :
    Reuse X H j B (i+d) (tr (sh i d) S)

theorem Reuse.get (a : Reuse X H j B i S) (g : Sequence j B G)
    (sz : j+G.length=i) (r : Ranked (H++G)) (u : Under X (H++G++S)) :
    Sequence j B (G++S) ∧ Ranked (H++G++S)

theorem Reuse.repeat (a : Reuse X H j B i S) (v : Valid X) (s : Stable X) (l : 2≤H.length)
    (g : Sequence j B G) (sz : j+G.length=i) (r : Ranked (H++G)) (n)
    (u : Under X (H++G++copies i S n)) :
    Ranked (H++G++copies i S n)

def OnReuse (i k : ℕ) (E : Pat) :=
  ∀ (X H G B S : Pat) j, Valid X → Stable X → 3<j → H.length+1=j → Sequence j B G →
    j+G.length=i → i+S.length=k → Ranked (H++G) → Reuse X H j B i S →
    Under X (H++G++S++E) → Ranked (H++G++S++E)

theorem Reuse.extend (a : Reuse X H j B i S) (v : Valid X) (s : Stable X)
    (hj : 3<j) (ad : H.length+1=j) (ji : j≤ i) (eq : i+S.length=k)
    (y : Mobile (Bound OnReuse) i k E) :
    Reuse X H j B i (S++E)

theorem Reuse.many (a : Reuse X H j B i S) (v : Valid X) (s : Stable X)
    (hj : 3<j) (ad : H.length+1=j) (ji : j≤ i) (eq : i+S.length=k)
    (y : Mobile (Bound OnReuse) i k E) (n) :
    Reuse X H j B i (S++copies k E n)

theorem reuse_done (i k) : OnReuse i k [pt i k]

theorem reuse_step (i k E) (e : Next (Bound OnReuse) i k E) : OnReuse i k E
```

### [RepeatMixed.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatMixed.lean)

```lean
def Mixed (X Z : Pat) (j : ℕ) :=
  let H := Z.take (j-1)
  let B := Z.drop (j-1)
  ∀ G : Pat,Sequence j B G → (∀ n,G≠copies j B n) →
    Ranked (H++G) → Under X (H++G++tr (sh j G.length) B) →
      Ranked (H++G++tr (sh j G.length) B)

theorem Mixed.reuse (mix : Mixed X Z j) (hj : 0<j) (pos : j≤Z.length)
    (pure : ∀ n,Under X (spreadAt Z j n) → Ranked (spreadAt Z j n)) :
    Reuse X (Z.take (j-1)) j (Z.drop (j-1)) j (Z.drop (j-1))

theorem mixed_action (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (z : Enclosed h b D) (v : Valid (V++D)) (s : Stable (V++D)) (r : Ranked (V++D))
    (rz : Ranked Z) (hi : b≤j) (pos : j≤Z.length) (eq : Z.length+1=i)
    (e : X=Z++tr (action h b i j) D) (w : Valid X) (l : Stable X)
    (mix : Mixed X Z j) (pure : ∀ n,Under X (spreadAt Z j n) → Ranked (spreadAt Z j n)) :
    Ranked X

def Interleaved (P : Pat) (h : ℕ) :=
  ∀ U p,ReadyAt P h U p → ∀ (D : Pat) c,
    h+1+D.length=c → 1<D.length → Enclosed h (h+1) D →
    Ranked (host P h++D) →
    let S := body h (h+1) c U
    let i := c+S.length
    let j := c+(p-2)
    let Z := host P h++D++S
    Ranked Z → Under Floor.F (Z++[pointRow h (h+1) c j i]) →
      Mixed (Z++tr (action h (h+1) i j) D) Z j

theorem six_iff_mixed (hh : 3<h) (ad : P.length+1=h) :
    LaterSix P h ↔ Interleaved P h

theorem floor_interleaved : Ranked Named.bo ↔
    ∀ n,Ranked (Floor.bare (n+1)) → Interleaved (Floor.bare (n+1)) (5+2*n)
```

### [RepeatLayer.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatLayer.lean)

```lean
theorem rank_stem (hh : 3<h) (ad : P.length+1=h) (eq : h+1+D.length=c)
    (z : Enclosed h (h+1) D) (rd : Ranked (host P h++D)) (a : Stem h (h+1) c S)
    (v : Valid (host P h++D++S)) (s : Stable (host P h++D++S)) :
    Ranked (host P h++D++S)

def Split (h c j : ℕ) (S : Pat) :=
  ∃ A B,S=A++B ∧ c+A.length=j ∧ Stem h (h+1) c A ∧ Layer h (h+1) c j B

theorem Split.point (a : Split h c j S) :
    Stem h (h+1) c (S++[pointRow h (h+1) c j (c+S.length)])

theorem group_split (h c k) :
    Split h c (c+1) ([Stages.pair h (h+1) c]++groupRows h (h+1) c k)

theorem mixed_of_split (hh : 3<h) (ad : P.length+1=h) (eq : h+1+D.length=c)
    (z : Enclosed h (h+1) D) (rd : Ranked (host P h++D)) (a : Split h c j S)
    (u : Under Floor.F (host P h++D++S++[pointRow h (h+1) c j (c+S.length)])) :
    Mixed (host P h++D++S++tr (action h (h+1) (c+S.length) j) D) (host P h++D++S) j

def Remaining (P : Pat) (h : ℕ) :=
  ∀ U p,ReadyAt P h U p → ∀ (D : Pat) c,
    h+1+D.length=c → 1<D.length → Enclosed h (h+1) D →
    Ranked (host P h++D) →
    let S := body h (h+1) c U
    let i := c+S.length
    let j := c+(p-2)
    let Z := host P h++D++S
    Ranked Z → Under Floor.F (Z++[pointRow h (h+1) c j i]) →
      ¬ Split h c j S → Mixed (Z++tr (action h (h+1) i j) D) Z j

theorem floor_remaining : Ranked Named.bo ↔
    ∀ n,Ranked (Floor.bare (n+1)) → Remaining (Floor.bare (n+1)) (5+2*n)
```

### [RepeatPointer.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatPointer.lean)

```lean
theorem acted_pre (hh : 3<h) (hb : h<b) (z : Enclosed h b D) (eq : Z.length+1=i) :
    ask Z j <+: Z++tr (action h b i j) D

theorem ReadyAt.pointer (a : ReadyAt P h U p) (hh : 3<h) (ad : P.length+1=h)
    (eq : h+1+D.length=c) (z : Enclosed h (h+1) D) (rd : Ranked (host P h++D))
    (e : Z=host P h++D++body h (h+1) c U) (l : c+(p-2)=j) (sz : Z.length+1=i)
    (u : Under Floor.F (Z++[pointRow h (h+1) c j i])) :
    Under (Z++tr (action h (h+1) i j) D) (ask Z j) ∧
    Ranked (ask Z j) ∧ AstraA9.Live Z (.aim j) ∧
    ∀ k,Under (ask Z j) (spreadAt Z j k) ∧ Ranked (spreadAt Z j k)

def Insertions (P : Pat) (h : ℕ) :=
  ∀ U p,ReadyAt P h U p → ∀ (D : Pat) c,
    h+1+D.length=c → 1<D.length → Enclosed h (h+1) D →
    Ranked (host P h++D) →
    let S := body h (h+1) c U
    let i := c+S.length
    let j := c+(p-2)
    let Z := host P h++D++S
    let X := Z++tr (action h (h+1) i j) D
    let H := Z.take (j-1)
    let B := Z.drop (j-1)
    Ranked Z → Under Floor.F (Z++[pointRow h (h+1) c j i]) →
    ¬ Split h c j S → AstraA9.Live Z (.aim j) → Under X (ask Z j) → Ranked (ask Z j) →
    ∀ G : Pat,Sequence j B G → (∀ n,G≠copies j B n) → Ranked (H++G) →
      let Y := H++G++tr (sh j G.length) B
      Under X Y → ¬ Under (ask Z j) Y → Ranked Y

theorem floor_insertions : Ranked Named.bo ↔
    ∀ n,Ranked (Floor.bare (n+1)) → Insertions (Floor.bare (n+1)) (5+2*n)
```

### [RepeatNeed.lean](../../../lean/LogicUnity/Lanes/AstraA7/RepeatNeed.lean)

```lean
theorem Need.single (n : Need P V h b Z p) (e : P=[([0,1,2],1)]) : Z=V ∧ p=h

theorem Need.source (n : Need Q V h b Z p) (u : Under Floor.F P) (q : Route P Q)
    (hb : h<b) (hi : b<p) :
    ∃ U t y,Valid U ∧ Route P (U++[t]) ∧ ReadAt (U.length+1) t 2 y ∧
      Z=placed U V h b ∧ p=rename h b (b+1) y

theorem Need.inner (n : Need P V h b Z p) (u : Under Floor.F P) (r : Ranked P)
    (hb : h<b) (ad : V.length+1=b) (hi : b+1<p) (k) :
    ∃ Q,Relation.TransGen (StepR rawStep) Q P ∧ Under P Q ∧
      spreadAt Z p k=placed Q V h b

theorem need_head (u : Under Floor.F P) (hb : h<b) :
    Need P V h b Z (b+1) ↔
      ∃ U,Valid U ∧ Route P (U++[rt (U.length+1)]) ∧ Z=placed U V h b

theorem Need.all_counts (n : Need P V h b Z p) (u : Under Floor.F P) (r : Ranked P)
    (l : LongTail P) (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (w : Valid (placed P V h b)) (s : Stable (placed P V h b))
    (start : Ranked (placed base V h b)) (roots : Roots P V h b) (k) :
    Ranked (spreadAt Z p k)
```
