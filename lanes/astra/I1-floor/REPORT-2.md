# Floor grammar · run 2

**One restricted root clause is sufficient and necessary.** It copies one
row. Its M child replaces the root by a genuine limit node pointing to
the first new entry. There is also a version asking only for one more
copy of a specified block. Both are equivalent to rank existence for BO.

**Still open.** I did not prove this last test, any of the four unrestricted
clauses unconditionally, or a rank for the floor or BO. The literal rank
question is one part of I-1.

Import [FixedRoot.lean](../../../lean/LogicUnity/Lanes/AstraA9/FixedRoot.lean)
for the run. All theorem headers and new definitions are copied in the
appendix. The namespace is `LogicUnity.Lanes.AstraA9`. The full A7 namespace
for `Two` is given in [Mirror.lean](../../../lean/LogicUnity/Lanes/AstraA9/Mirror.lean).

```lean
theorem small_split : SmallClosure ↔ EntryClosure ∧ PairClosure ∧ RootClosure ∧ NodeClosure

theorem small_iff_pair : SmallClosure ↔ PairClosure

theorem small_iff_root : SmallClosure ↔ RootClosure

theorem small_iff_fixed : SmallClosure ↔ FixedRoot

theorem bo_iff_fixed : Ranked Named.bo ↔ FixedRoot

theorem bo_iff_repetition : Ranked Named.bo ↔ Repetition

theorem bo_iff_residual : Ranked Named.bo ↔ Residual
```

## The single remaining call

```lean
def FixedRoot : Prop :=
  ∀ n U, let P := Floor.bare (n+1+1)
         let h := 5+2*(n+1)
         let Z := frame P 0 1 2 h++bodyAt h U
         let X := Z++[w5 h (h+1) (h+2) (Z.length+1)]
         Ranked P → Book U → Under P (U++[w5 0 1 2 (U.length+1)]) →
         Book Z → Live Z (.level h (h+1) (h+2)) →
         Under Floor.F X → Raw.case X=.M → Ranked Z →
         Ranked (Z++[w6 0 1 2 (h+2) (Z.length+1)])
```

Take a ranked bare history P with at least two root-and-pair blocks.
Put h at its next address, so h starts at 7. Take a Book U followed by
a base root under P. Keep P, add a base root at h and a base node aimed
at h at address h+1. Translate U starting at **row 2** by adding h to
every name. This is Z. Its first translated row is the entry
(h,h+1,h+2,h+3)/1. Its last row can be arbitrarily far from that entry.
The translated root over Z has consecutive triple (h,h+1,h+2). By
`fixed_child` it copies just the node at h+1. Thus its child is the limit
at h+2 over Z. Even though general roots recur directly, the restricted
root above has **no direct root in its added segment**.

The restrictions come from the proof. The initial bare pair at h=3
and the block at h=5 are already paid. `Examples.ranked_two` uses
A7's `one_cap`. The base pair step over any ranked pre-root P at h>3
in the floor is equivalent to `RootTest` by `block_iff`. Apply this to
the bare histories using A7's `floor_test`, `bare_probe` and `bare_under`.
This gives `bo_iff_bareRoots`. The earlier two-pair tape is never assumed
ranked. The equivalences with a whole single clause use this specific
family of actual tests. They do not assert that a general node call is
itself a root call.

## Fixed repetition and its restriction

```lean
def bodyAt (h : ℕ) (U : Pat) :=
  (U.drop 1).map (mapRow (rename h (h+1) (h+2)))

def many (P : Pat) (h : ℕ) (U : Pat) (n : ℕ) :=
  frame P 0 1 2 h++RawTransientClosure.copies (h+2) (bodyAt h U) n

def RepeatAtEntry (P : Pat) (h : ℕ) : Prop :=
  ∀ U, Under P (U++[rt (U.length+1)]) →
    ∀ k, Ranked (many P h U (k+1)) → Ranked (many P h U (k+2))

def Repetition : Prop :=
  ∀ n, Ranked (Floor.bare (n+1)) → RepeatAtEntry (Floor.bare (n+1)) (5+2*n)
```

Here `rt` is the base root. The new block includes the entry. Every
replica keeps h and h+1 fixed and shifts all names from h+2 up.
The test appends one block to at least one already ranked copy.
There is just one cut per receiver, independent of U. The price compared
with A7's `floor_suffix` is that old limit children are allowed when
selecting U. I have no finite list of U for fixed P. The version above
keeps the already settled h=5 case for indexing convenience.

* `install_root` gives the branch with dyadic copy counts. `many_under`
  proves **every** count occurs as a prefix under the actual pair,
  using cofinality of the dyadic counts and the lifted old path.
  Conversely start at the ranked Z in the root test and induct on
  the number of copies. This proves the local `block_repeat`.
* `many_acts` proves all counts when A7's `Two.ActsOn U` holds, by
  `Stem.iterate` over the first pointer and `Strong.child` over the
  fresh root. This covers the base, the one-pair tape and successive
  root appends to acting histories.
* In `Residual` the only sources left are ranked Books U that do not
  act uniformly. Each has a `BreakAtNode` witness. On A7's finite
  `Route` from U there is a ranked Y followed by a ranked base node
  aiming at a live p. Y acts uniformly, and Y with the node does not.
  This follows from `Two.lift` and `G.low`. It is a necessary condition
  on a potential failure. I have no witness that uniform action fails.
  The exact implication still to prove for such U is the same
  k+1 to k+2 step.

## Clause checks

| Clause | What closes | What the existing results leave |
| --- | --- | --- |
| Entry | `encoded_entry` appends a legal pair letter to an Allowed encoding and uses `pair_patterns_ranked`. `short_book` and `short_child` use the canonical RawShortRanked theorems. | A live link is born at a W6, so its Book is never all short. The first bare four has head 2, outside the pair-word alphabet. General live links need the mapped suffix from y in `EntryClosure`. |
| Pair | `fusion` gives two exact calls and a rank equivalence for every Book pair. `block_iff` pays the fresh frame and first entry on the base route. | The pair has positive head z. Its cap has head 0 and cut 2 only at the base level. `from_two`, `cap_face` and `reduce` use a ranked receiving prefix and leave positive-head obligations. `two_remainder` concerns a different tape. The precise floor pair clause is equivalent to `FixedRoot`. |
| Root | `root_not_six` proves that **no** transient grammar root is in Six. A non-base W5 is suitable, hence excluded by Clean. The base W5 is a successor. | The full root test is equivalent to just the consecutive triples above. A general root copies the interval from y up to z with x sent to z. |
| Node | `node_light` applies `three_jump_light` with its Six and Light premises. `floor_six_ranked` covers every Six pattern under the floor. `node_mirror` eliminates all translated base-node tests in the fixed frame. | For an arbitrary node, the receiving history may contain head-2 pairs and suitable non-base W5 rows. `NodeClosure` asks for the y-to-z copy sending x to the live aim j. It adds no independent conjunct once the restricted roots are paid. |

The formulas in [Clauses.lean](../../../lean/LogicUnity/Lanes/AstraA9/Clauses.lean)
are the exact hypotheses over Book and Live. In the pair clause P
includes the root, and `Book.rootEnd` recovers the preceding Book and live
level. `pair_case` supplies M automatically. `ranked_iff_child` gives
both directions of the split. `under_ranked` supplies ranks of saved
prefixes and of old descendants in the simulation.

There is a stronger common restriction. `saved_two` shows that, apart
from the initial limit, an unranked member of Under must retain
`Floor.bare 2`. Every first limit child has that prefix. A raw step keeps
the complete strict prefix. Once a prefix extraction reaches or goes
below bare 2, its rank pays all subsequent calls. Thus `saved_child`
closes **every** M child unless the strict prefix already extends bare 2.
This also proves the Six claim because the four at address 4 violates
Clean. In particular the wide lane's `Stationary.paid`, `bounded_cuts`
and `relative_cuts` cannot finish the remaining tests by direct
specialization. The latter needs Six, Stationary concerns a specified
kind of edge, and a bound on row width gives no bound on context length.
`many_not_six` checks the actual receiving histories for every copy count.

## Pair, frame and tail

For a general pair, write the history before the root as
H ++ [entry at z] ++ B. `fusion` retains the root, adds its node and
takes the cap call. On successful copying, append the new entry and
then the image of **B alone** by `double`. The theorem supplies the
support bound on B, the full `cap_sim` conclusion for the two contexts
just after the entry, and rank equivalence with the resulting Book.
On deletion the result is simply the frame. Assuming the cap is always M
fails for Books. In `deletion_example`, after root 3 and node 4 aiming
at 3 there are entries 5 and 6 on the same link. Root 7 uses entry 5.
Root 8 uses entry 6. Its pair makes a cap copying from 6, but row 7
mentions 5, which lies outside the support. This example makes no claim
of occurrence under the floor.

For rank transport the successful argument uses the base route, which
suffices for BO. Here is the extra step beyond syntactic replay.

1. For a fixed receiving pointer from b to h, map 0 to h, 1 to b,
   and every v≥2 to b+1+(v−2). `placed_iff` applies A7's
   `Assignment.action` at each old accessible source. Its internal
   simulation covers all high cuts, including pair completions.
2. By `G.low` the only low originals above the base are base roots
   and base nodes. If the old row is a node aimed at p≥3, A7's
   `read_call` appends exactly one pointer aimed at f(p). The replay
   after it is empty. `copies_assign` and `spread_image` commute the
   assignment with each repetition. Thus `node_mirror` matches each
   resulting branch to **the same index** on the old limit.
   `Route.descend` composes this strict old step with the preceding
   pops and internal M calls. This is the accessibility descent.
3. A translated base root produces a pointer to f(2). The old
   successor has no matching repetition. This is exactly the remaining
   test. `placed_under` independently lifts every old Under witness.
   At a successor it only needs truncation. `install_sim` transfers all
   live keys, even those born in the tail. No unconditional transport
   of ranks through a general non-base cap is claimed.

## Depth, recursion and a failed descent

`arbitrary_depth` gives all four actual transient kinds at unbounded
simultaneous live depth. `Stack` counts levels above the base linked by
the corresponding W6 rows. Each installation moves the entire chain
up and supplies one more level below it. `lift_bare` places the new
example under the next bare history. The depth theorem concerns occurrence.
It does not assume ranks at arbitrarily large depth.

The following are stronger recursions at small depth. The old and new
strict prefixes are both ranked Books, the second properly extends the
first, and both callers are actual M transients under the floor.
These are the four `Examples.*_return` theorems. Row addresses start at 1.

| Kind | Old address | New address | How the row occurs |
| --- | ---: | ---: | --- |
| Entry | 11 | 12 | New link (6,11) after a node at 11 |
| Root | 12 | 14 | New level (11,12,13) |
| Node | 13 | 16 | New level (12,13,14), aim 15 |
| Pair | 6 | 9 | Through the completed cap and its copy, at the new root 8 |

For the first three the new row is in the added segment of the very
first M child. A raw pair only adds its node and cap after the retained
root, so only the fused operation recurs. A new row need not be last
in the entire child. Under includes the prefix ending there.

Counting live keys cannot give a decreasing measure on the repetition
extensions. `next_block` shows that the new entry at j is followed
by a tail with every gate at least j+1. `live_growth` proves **strict
inclusion** of the old live set in the new one at each count, with
fresh level (h,h+1,j). The link (h,h+1) is used repeatedly. This
rules out paying for repetition by consuming that link.

## Next step

My conjecture is that uniform action can be recovered at the old node
in `BreakAtNode` by carrying a property of the suffix starting at its
live aim p. Try the stronger induction that the translated suffix can
receive a mobile block at its end aimed at the translated p, while
retaining the earlier translated prefix. The single-pointer case is
supported by `node_mirror` and the old limit descent. The missing step is
to handle an arbitrary A7 Good block there. Its own calls can produce
several copies, so the hypothesis must tolerate intervening blocks
between replicas of the suffix. The fixed singleton pointer argument
alone does not prove that. Eliminating `BreakAtNode` would suffice via
`bo_iff_residual`.

## Checks

Run from the project root with compiled dependencies and run 1 available.

```sh
bash lanes/astra/I1-floor/verify-2.sh
python3 -B lanes/astra/I1-floor/recursion.py 5000 70
python3 -B lanes/astra/I1-floor/recursion.py deletion
```

All 14 new modules compiled in order with `lean -j3 -o`, without Lean
warnings or errors. All 66 named theorem headers matched their individual
axiom prints. The A9-only ownership audit passed with
`I1_LANE_AUDIT 24 670 524 15`, including the ten modules from run 1.
Only `propext`, `Classical.choice` and `Quot.sound` occurred. No holes,
native decisions or unfinished proof files. The finite Lean examples
use kernel evaluation. Lake reported local changes in nine existing
dependency checkouts when fetching LEAN_PATH. Those were left untouched.
No shared gate, commit or push. Branch `work/i1-recovery-20261212`.

Python found examples among 8,678 distinct prefixes, counting 5,967
entry-to-entry, 4,997 root-to-root, 5,599 node-to-node and 10 fused
pair-to-pair matches. The deletion search found the seven-row extension
above the base. These counts are bounded evidence. The particular
examples used for the conclusions were checked separately in Lean.

## Statement appendix

The following headers omit proofs. Open namespaces and shared variables
are in the linked files. The recursion examples are in `AstraA9.Examples`.

<details>
<summary>Clauses.lean</summary>

[Source](../../../lean/LogicUnity/Lanes/AstraA9/Clauses.lean)

```lean
def EntryClosure : Prop :=
  ∀ P x y k, Book P → P.length+1=k → Live P (.link x y) →
    Under Floor.F (P++[w4 x y k]) → Raw.case (P++[w4 x y k])=.M → Ranked P →
    Ranked (P++(span P y k).map (mapRow (single x y y k)))

def PairClosure : Prop :=
  ∀ P H x y z i, Book P → P=H++[w5 x y z i] →
    Under Floor.F (P++[w4 z i (i+1)]) → Ranked P →
    Ranked (frame H x y z i++[w7 x y z i])

def RootClosure : Prop :=
  ∀ P x y z k, Book P → P.length+1=k → Live P (.level x y z) →
    Under Floor.F (P++[w5 x y z k]) → Raw.case (P++[w5 x y z k])=.M → Ranked P →
    Ranked (P++(span P y z).map (mapRow (single x y z k)))

def NodeClosure : Prop :=
  ∀ P x y z j k, Book P → P.length+1=k → Live P (.level x y z) → z<j →
    Live P (.aim j) → Under Floor.F (P++[w6 x y z j k]) →
    Raw.case (P++[w6 x y z j k])=.M → Ranked P →
    Ranked (P++(span P y z).map (mapRow (single x y j k)))

theorem small_split : SmallClosure ↔ EntryClosure ∧ PairClosure ∧ RootClosure ∧ NodeClosure

theorem short_book (p : Book P) (s : ∀ r∈P, r.1.length≤4) : Ranked P

theorem short_child (p : Book P) (s : ∀ r∈P, r.1.length≤4) (l : Line P r)
    (c : Raw.case (P++[r])=.M) (m : M (P++[r])=some Q) : Ranked Q

theorem encoded_entry (p : Book P) (l : Live P (.link x y)) (e : P.length+1=k)
    (c : Raw.case (P++[w4 x y k])=.M) {w : Word} (enc : P=encode w) (ok : Allowed w) :
    Ranked (P++(span P y k).map (mapRow (single x y y k)))
```

</details>

<details>
<summary>Mirror.lean</summary>

[Source](../../../lean/LogicUnity/Lanes/AstraA9/Mirror.lean)

```lean
def spread (U : Pat) (p m : ℕ) :=
  U.take (p-1)++copies p (U.drop (p-1)) (2^(m+1))

theorem copies_assign (a : Assignment d f) (hp : 2≤p) (B : Pat) (n : ℕ) :
    copies (f p) (tr f B) n = tr f (copies p B n)

theorem spread_image (a : Assignment d f) (ad : V.length=d+1)
    (hp : 2≤p) (le : p≤U.length) (m : ℕ) :
    spread (image V f U) (f p) m = image V f (spread U p m)

theorem node_mirror (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (vu : Valid U) (hp : 3≤p) (le : p≤U.length) :
    let f := rename h b (b+1)
    let t := pt p (U.length+1)
    let Z := placed U V h b
    Valid (Z++[mapRow f t]) → Stable (Z++[mapRow f t]) →
    Branch (Z++[mapRow f t]) (fun m => placed (spread U p m) V h b)
```

</details>

<details>
<summary>RootTest.lean</summary>

[Source](../../../lean/LogicUnity/Lanes/AstraA9/RootTest.lean)

```lean
theorem Live.low (q : Book P) (l : Live P (.level x y z)) (lo : y<2) :
    x=0 ∧ y=1 ∧ z=2

theorem G.low (g : G (U++[r])) (v : Valid U) (lo : cutLo r<2) :
    Book U ∧ (r=rt (U.length+1) ∨
      ∃ p, 3≤p ∧ p≤U.length ∧ Live U (.aim p) ∧ r=pt p (U.length+1))

theorem G.rootEnd (g : G (U++[w5 x y z i])) :
    Book U ∧ U.length+1=i ∧ Live U (.level x y z)

def translatedRoot (U V : Pat) (h b : ℕ) :=
  placed U V h b++[w5 h b (b+1) ((placed U V h b).length+1)]

theorem root_map (ad : V.length+1=b) (vu : Valid U) :
    placed U V h b++[mapRow (rename h b (b+1)) (rt (U.length+1))] =
      translatedRoot U V h b

def RootTest (P V : Pat) (h b : ℕ) : Prop :=
  ∀ U, Book U → Under P (U++[rt (U.length+1)]) → Ranked (U++[rt (U.length+1)]) →
    let Z := placed U V h b
    Book Z → Live Z (.level h b (b+1)) →
    Under (placed P V h b) (translatedRoot U V h b) →
    Raw.case (translatedRoot U V h b)=.M → Ranked Z → Ranked (translatedRoot U V h b)

theorem placed_iff (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (old : Under Floor.F P) (new : Under Floor.F (placed P V h b)) (r : Ranked P) :
    Ranked (placed P V h b) ↔ Ranked (placed base V h b) ∧ RootTest P V h b
```

</details>

<details>
<summary>Foundations.lean</summary>

[Source](../../../lean/LogicUnity/Lanes/AstraA9/Foundations.lean)

```lean
def block (P : Pat) (h : ℕ) := P++[w5 0 1 2 h]++[w4 2 h (h+1)]

def install (P : Pat) (h : ℕ) (U : Pat) := placed U (P++[rt h]) h (h+1)

theorem block_info (u : Under Floor.F (block P h)) :
    Book P ∧ P.length+1=h ∧ Live P (.level 0 1 2)

theorem block_steps (u : Under Floor.F (block P h)) :
    StepR rawStep (Two.top P h) (block P h) ∧
    StepR rawStep (install P h P) (Two.top P h) ∧
    (Ranked (block P h) ↔ Ranked (install P h P))

theorem install_acts (hh : 3<h) (ad : P.length+1=h) (r : Ranked P)
    (a : Two.ActsOn U) (u : Under Floor.F (install P h U)) :
    Ranked (install P h U)

theorem block_iff (hh : 3<h) (u : Under Floor.F (block P h)) (r : Ranked P) :
    Ranked (block P h) ↔ RootTest P (P++[rt h]) h (h+1)

theorem bare_under_block (n : ℕ) :
    Under Floor.F (block (Floor.bare (n+1)) (5+2*n))

def BareRoots : Prop :=
  ∀ n, let P := Floor.bare (n+1)
       let h := 5+2*n
       Ranked P → RootTest P (P++[rt h]) h (h+1)

theorem bo_iff_bareRoots : Ranked Named.bo ↔ BareRoots

theorem small_iff_pair : SmallClosure ↔ PairClosure

theorem small_iff_root : SmallClosure ↔ RootClosure
```

</details>

<details>
<summary>Embedding.lean</summary>

[Source](../../../lean/LogicUnity/Lanes/AstraA9/Embedding.lean)

```lean
theorem placed_pre (v : Valid U) (pre : U <+: P) (V h b) :
    placed U V h b <+: placed P V h b

theorem placed_step (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (g : G P) (w : G (placed P V h b)) (step : StepR rawStep Q P) :
    Under (placed P V h b) (placed Q V h b)

theorem placed_under (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (old : Under Floor.F P) (new : Under Floor.F (placed P V h b)) (u : Under P U) :
    Under (placed P V h b) (placed U V h b)

theorem install_under (hh : 3<h) (u : Under Floor.F (block P h)) (a : Under P U) :
    Under (install P h P) (install P h U)

theorem lift_bare (a : Under (Floor.bare (n+1)) U) :
    Under (Floor.bare (n+1+1)) (install (Floor.bare (n+1)) (5+2*n) U)
```

</details>

<details>
<summary>Repetition.lean</summary>

[Source](../../../lean/LogicUnity/Lanes/AstraA9/Repetition.lean)

```lean
def bodyAt (h : ℕ) (U : Pat) :=
  (U.drop 1).map (mapRow (rename h (h+1) (h+2)))

def many (P : Pat) (h : ℕ) (U : Pat) (n : ℕ) :=
  frame P 0 1 2 h++RawTransientClosure.copies (h+2) (bodyAt h U) n

theorem many_one (P h U) : many P h U 1=install P h U

theorem many_prefix (a : i≤j) : many P h U i <+: many P h U j

theorem install_root (hh : 3<h) (ad : P.length+1=h) (vu : Valid U)
    (g : G (install P h (U++[rt (U.length+1)]))) :
    Branch (install P h (U++[rt (U.length+1)])) (fun m => many P h U (2^(m+1)))

theorem actual_root (hh : 3<h) (u : Under Floor.F (block P h))
    (a : Under P (U++[rt (U.length+1)])) :
    Book U ∧ Under Floor.F (install P h (U++[rt (U.length+1)])) ∧
    Branch (install P h (U++[rt (U.length+1)])) (fun m => many P h U (2^(m+1)))

theorem many_under (hh : 3<h) (u : Under Floor.F (block P h))
    (a : Under P (U++[rt (U.length+1)])) (n : ℕ) :
    Under (block P h) (many P h U n)

def RepeatAtEntry (P : Pat) (h : ℕ) : Prop :=
  ∀ U, Under P (U++[rt (U.length+1)]) →
    ∀ k, Ranked (many P h U (k+1)) → Ranked (many P h U (k+2))

theorem block_repeat (hh : 3<h) (u : Under Floor.F (block P h)) (r : Ranked P) :
    Ranked (block P h) ↔ RepeatAtEntry P h

def Repetition : Prop :=
  ∀ n, Ranked (Floor.bare (n+1)) → RepeatAtEntry (Floor.bare (n+1)) (5+2*n)

theorem bo_iff_repetition : Ranked Named.bo ↔ Repetition
```

</details>

<details>
<summary>Depth.lean</summary>

[Source](../../../lean/LogicUnity/Lanes/AstraA9/Depth.lean)

```lean
abbrev raiseBy (h : ℕ) := rename h (h+1) (h+2)

theorem raise_eq (h v : ℕ) : raiseBy h v=h+v

theorem install_length (ad : P.length+1=h) (u : Book U) :
    (install P h U).length=h+U.length

theorem install_snoc (u : Book U) (P h r) :
    install P h (U++[r])=install P h U++[mapRow (raiseBy h) r]

theorem install_sim (a : Under Floor.F (block P h)) (u : Book U) :
    Book (install P h U) ∧ Sim U (install P h U) (fun _ => True) (raiseBy h) (U.length+1)

inductive Stack (P : Pat) : ℕ → ℕ → Prop
  | base : Live P (.level 0 1 2) → Stack P 0 0
  | next {d x j} : Stack P d x → x+2<j → w6 x (x+1) (x+2) j (j+1) ∈ P →
      Live P (.level j (j+1) (j+2)) → Stack P (d+1) j

theorem Book.seed (b : Book U) : Live U (.level 0 1 2)

theorem Stack.lift (a : Under Floor.F (block P h)) (u : Book U) (s : Stack U n x) :
    Stack (install P h U) (n+1) (h+x)
```

</details>

<details>
<summary>Occurrence.lean</summary>

[Source](../../../lean/LogicUnity/Lanes/AstraA9/Occurrence.lean)

```lean
structure Hit (n : ℕ) (U : Pat) (r : R) : Prop where
  book : Book U
  path : Under (Floor.bare (n+1)) (U++[r])
  high : 2≤cutLo r
  call : Raw.case (U++[r])=.M

theorem Hit.lift (t : Hit n U r) :
    Hit (n+1) (install (Floor.bare (n+1)) (5+2*n) U) (mapRow (raiseBy (5+2*n)) r)

def FourHits (n : ℕ) (U : Pat) (x i : ℕ) : Prop :=
  let W := U++[w5 x (x+1) (x+2) i]
  Hit n U (w5 x (x+1) (x+2) i) ∧
  Hit n W (w4 (x+2) i (i+1)) ∧
  Hit n W (w6 x (x+1) (x+2) i (i+1)) ∧
  Hit n (W++[w6 x (x+1) (x+2) i (i+1)]) (w4 i (i+1) (i+2))

theorem FourHits.lift (t : FourHits n U x i) :
    let h := 5+2*n
    FourHits (n+1) (install (Floor.bare (n+1)) h U) (h+x) (h+i)

theorem seed_hits : FourHits 1 (install (Floor.bare 1) 5 base) 5 8

theorem arbitrary_depth (n : ℕ) :
    ∃ U x i, Stack U (n+1) x ∧ FourHits (n+1) U x i
```

</details>

<details>
<summary>Residual.lean</summary>

[Source](../../../lean/LogicUnity/Lanes/AstraA9/Residual.lean)

```lean
theorem node_light (p : Book P) (l : Live P (.level 3 y z)) (d : z<j)
    (v : Live P (.aim j)) (e : P.length+1=k) (c : Raw.case (P++[w6 3 y z j k])=.M)
    (s : Six (P++[w6 3 y z j k])) (r : Ranked P) (t : Light j P) :
    Ranked (P++(span P y z).map (mapRow (single 3 y j k)))

theorem root_not_six (p : Book P) (l : Live P (.level x y z))
    (e : P.length+1=k) (c : Raw.case (P++[w5 x y z k])=.M) :
    ¬ Six (P++[w5 x y z k])

theorem many_not_six (n k : ℕ) (U : Pat) :
    ¬ Six (many (Floor.bare (n+1)) (5+2*n) U k)

theorem many_acts (hh : 3<h) (u : Under Floor.F (block P h)) (r : Ranked P)
    (a : Under P (U++[rt (U.length+1)])) (act : Two.ActsOn U) (k : ℕ) :
    Ranked (many P h U k)

def BreakAtNode (U : Pat) : Prop :=
  ∃ Y p, Book Y ∧ Live Y (.aim p) ∧
    Two.Route U (Y++[pt p (Y.length+1)]) ∧ Ranked (Y++[pt p (Y.length+1)]) ∧
    Two.ActsOn Y ∧ ¬ Two.ActsOn (Y++[pt p (Y.length+1)])

theorem break_of_nonacting (u : Under Floor.F U) (r : Ranked U) (fail : ¬ Two.ActsOn U) :
    BreakAtNode U

def Residual : Prop :=
  ∀ n, let P := Floor.bare (n+1)
       let h := 5+2*n
       Ranked P → ∀ U, Book U → Under P (U++[rt (U.length+1)]) →
         Ranked U → ¬ Two.ActsOn U → BreakAtNode U →
         ∀ k, Ranked (many P h U (k+1)) → Ranked (many P h U (k+2))

theorem bo_iff_residual : Ranked Named.bo ↔ Residual
```

</details>

<details>
<summary>Recursion.lean</summary>

[Source](../../../lean/LogicUnity/Lanes/AstraA9/Recursion.lean)

```lean
theorem ranked_two : Ranked (Floor.bare 2)

def walk (X : Pat) : ℕ → Option Pat
  | 0 => some X
  | j+1 => (walk X j).bind (fun Y => rawStep Y 0)

theorem walked (e : walk P n=some U) : Under P U

def A := install (Floor.bare 1) 5 base++[w5 5 6 7 8,w6 5 6 7 8 9,w5 5 6 7 10]

def B := A++[w4 5 6 11]

def C := B++[w5 5 6 11 12]

def D := C++[w6 5 6 11 12 13]

theorem reached : Under (Floor.bare 2) D

def Returns (P : Pat) (r : R) (Q : Pat) (s : R) (k : ℕ) : Prop :=
  Book P ∧ Book Q ∧ P <+: Q ∧ P.length<Q.length ∧ Ranked P ∧ Ranked Q ∧
  Under Floor.F (P++[r]) ∧ Under Floor.F (Q++[s]) ∧
  Raw.case (P++[r])=.M ∧ Raw.case (Q++[s])=.M ∧ ∃ T, walk (P++[r]) k=some (Q++[s]++T)

theorem returns_of_path {s : R} {T : Pat} (u : Under (Floor.bare 2) (P++[r]))
    (b : base <+: P) (p : P <+: Q) (l : P.length<Q.length)
    (c : Raw.case (P++[r])=.M) (d : Raw.case (Q++[s])=.M)
    (e : walk (P++[r]) k=some (Q++[s]++T)) : Returns P r Q s k

theorem entry_return :
    Returns A (w4 5 6 11) (A++[pt 6 11]) (w4 6 11 12) 1

theorem root_return :
    Returns B (w5 5 6 11 12) (B++[pt 11 12,w4 11 12 13]) (w5 11 12 13 14) 1

theorem node_return :
    Returns C (w6 5 6 11 12 13)
      (C++[pt 12 13,w4 12 13 14,w5 12 13 14 15]) (w6 12 13 14 15 16) 1

theorem pair_return :
    Returns (Floor.bare 1++[rt 5]) (w4 2 5 6)
      (Floor.bare 1++[rt 5]++[pt 5 6,w4 5 6 7,w5 5 6 7 8]) (w4 7 8 9) 2
```

</details>

<details>
<summary>Fusion.lean</summary>

[Source](../../../lean/LogicUnity/Lanes/AstraA9/Fusion.lean)

```lean
def fused (P : Pat) (x y z i : ℕ) (B : Pat) :=
  let F := frame P x y z i
  if Raw.case (F++[w7 x y z i])=.M then
    F++[w4 i (i+1) (i+2)]++B.map (mapRow (double x y z i))
  else F

theorem fusion (p : Book (H++[w4 x y z]++B)) (d : H.length+1=z)
    (l : Live (H++[w4 x y z]++B) (.level x y z)) (e : (H++[w4 x y z]++B).length+1=i) :
    let P := H++[w4 x y z]++B
    let L := P++[w5 x y z i]++[w4 z i (i+1)]
    let C := frame P x y z i++[w7 x y z i]
    let Q := fused P x y z i B
    StepR rawStep C L ∧ StepR rawStep Q C ∧ Book Q ∧ (Ranked L ↔ Ranked Q) ∧
      (Raw.case C=.M → Supports (twoDom x y z) B ∧
        ∀ n, Sim (H++[w4 x y z]) (frame P x y z i++[w4 i (i+1) (i+2)])
          (twoDom x y z) (double x y z i) n)

def extra := base++[w5 0 1 2 3,w6 0 1 2 3 4,w4 3 4 5,w4 3 4 6,w5 3 4 5 7]

theorem deletion_example :
    Book extra ∧ Live extra (.level 3 4 6) ∧
      Raw.case (frame extra 3 4 6 8++[w7 3 4 6 8])=.del
```

</details>

<details>
<summary>Saved.lean</summary>

[Source](../../../lean/LogicUnity/Lanes/AstraA9/Saved.lean)

```lean
theorem saved_two (a : Under Floor.F P) : P=Floor.F ∨ Ranked P ∨ Floor.bare 2 <+: P

theorem floor_six_ranked (a : Under Floor.F P) (s : Six P) : Ranked P

theorem saved_child (a : Under Floor.F (P++[r])) (c : Raw.case (P++[r])=.M)
    (m : M (P++[r])=some Q) (short : ¬ Floor.bare 2 <+: P) : Ranked Q
```

</details>

<details>
<summary>Growth.lean</summary>

[Source](../../../lean/LogicUnity/Lanes/AstraA9/Growth.lean)

```lean
theorem next_block (ad : P.length+1=h) (u : Book U) (k : ℕ) :
    let W := many P h U k
    let j := W.length+1
    ∃ T, many P h U (k+1)=W++[w4 h (h+1) j]++T ∧ High (j+1) T

theorem live_growth (hh : 3<h) (u : Under Floor.F (block P h))
    (a : Under P (U++[rt (U.length+1)])) (k : ℕ) :
    let W := many P h U k
    let Z := many P h U (k+1)
    let t := Key.level h (h+1) (W.length+1)
    (∀ key, Live W key → Live Z key) ∧ Live Z t ∧ ¬ Live W t
```

</details>

<details>
<summary>FixedRoot.lean</summary>

[Source](../../../lean/LogicUnity/Lanes/AstraA9/FixedRoot.lean)

```lean
theorem fixed_child (ad : P.length+1=h) (hh : 3<h)
    (p : Book (frame P 0 1 2 h++B))
    (l : Live (frame P 0 1 2 h++B) (.level h (h+1) (h+2)))
    (e : (frame P 0 1 2 h++B).length+1=k)
    (c : Raw.case (frame P 0 1 2 h++B++[w5 h (h+1) (h+2) k])=.M) :
    let Z := frame P 0 1 2 h++B
    M (Z++[w5 h (h+1) (h+2) k])=some (Z++[pt (h+2) k]) ∧
      Raw.case (Z++[pt (h+2) k])=.limit

def FixedRoot : Prop :=
  ∀ n U, let P := Floor.bare (n+1+1)
         let h := 5+2*(n+1)
         let Z := frame P 0 1 2 h++bodyAt h U
         let X := Z++[w5 h (h+1) (h+2) (Z.length+1)]
         Ranked P → Book U → Under P (U++[w5 0 1 2 (U.length+1)]) →
         Book Z → Live Z (.level h (h+1) (h+2)) →
         Under Floor.F X → Raw.case X=.M → Ranked Z →
         Ranked (Z++[w6 0 1 2 (h+2) (Z.length+1)])

theorem bo_iff_fixed : Ranked Named.bo ↔ FixedRoot

theorem small_iff_fixed : SmallClosure ↔ FixedRoot
```

</details>
