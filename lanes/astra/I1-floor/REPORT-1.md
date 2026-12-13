# Floor grammar · run 1

**All three targets are proved.** Every pattern in `Under Floor.F` satisfies
the grammar below. Every row has at most seven entries. Only a pair
immediately after its root can trigger completion. It inserts one row.
Only a final row can be a cap. The bounded map missed no row shape or
completion under this floor.

The cap test follows from the pair clause of the smaller-row test.
This gives the following exact reduction for both the floor and p_BO.

```lean
theorem floor_iff : Ranked Floor.F ↔ SmallClosure ∧ CapClosure

theorem cap_of_small (s : SmallClosure) : CapClosure

theorem floor_iff_small : Ranked Floor.F ↔ SmallClosure

theorem bo_iff_small : Ranked Named.bo ↔ SmallClosure
```

**Open.** The proof does not establish `SmallClosure`, a rank for either
pattern, or general I-1. The two-name substitution still occurs inside
the pair clause. The row bound here is for `Under Floor.F` only. The BO
equivalence uses `AstraA7.Floor.floor_bo` and makes no claim that all BO
descendants satisfy this grammar.

Import [Frontier.lean](../../../lean/LogicUnity/Lanes/AstraA9/Frontier.lean).
The namespace is `LogicUnity.Lanes.AstraA9`. The ten modules are in
[the new lane](../../../lean/LogicUnity/Lanes/AstraA9/). All changes are
uncommitted on `work/i1-recovery-20261212` for integration.

## The grammar

A `Book` starts with the base, which supplies level (0,1,2).
Keep three sets while reading left to right. They hold links (x,y),
levels (x,y,z), and addresses j available as targets. A W6 at k with
pointer j removes all previous links and levels ending at or above j.
It removes targets strictly above j, keeping j. Then it adds (j,k)
and target k. This is the nesting condition. A later W6 can close an
outer interval, but it cannot reach back inside a closed one.

| Row at k | Permission needed | Added after reading |
| --- | --- | --- |
| W4 entry (x,y) | Live link (x,y) | Level (x,y,k) and target k |
| W4 pair (z,i) | The immediately preceding row is a W5 at i with third name z | Nothing |
| W5 root (x,y,z) | Live level (x,y,z) | Target k |
| W6 node (x,y,z,j) | Live level (x,y,z), live target j, z < j | Apply the cut above, then add link and target |

The table suppresses the two owned entries. `G` permits one additional
form, a cap after a root at i and a node pointing to i at i+1, with the
same triple on all three rows. It is the last row. The grammar is an
inductive overapproximation. No converse to `under_floor` is assumed.

In [Grammar.lean](../../../lean/LogicUnity/Lanes/AstraA9/Grammar.lean),
`Live` is expressed by a birth row and a suffix whose gates all meet the
key's bound. The bound is the endpoint plus one for a link or level,
the endpoint itself for an aim. A W6 has gate j and other rows have
gate k. The strict inequality is what stops x from being read as an old
level entry after a W6 has redirected it.

```lean
inductive Line (P : Pat) : R → Prop
  | entry {x y k} : P.length+1=k → Live P (.link x y) → Line P (w4 x y k)
  | root {x y z k} : P.length+1=k → Live P (.level x y z) → Line P (w5 x y z k)
  | node {x y z j k} : P.length+1=k → Live P (.level x y z) → z<j →
      Live P (.aim j) → Line P (w6 x y z j k)
  | pair {z i} : P.length=i → LastRoot P z i → Line P (w4 z i (i+1))

/-- Cap-free prefixes, including the base. -/
inductive Book : Pat → Prop
  | base : Book base
  | snoc {P r} : Book P → Line P r → Book (P ++ [r])

/-- A cap may occur only as the final row after its root and node. -/
inductive G : Pat → Prop
  | plain {P} : Book P → G P
  | cap {P x y z i} : Book P → P.length+1=i → Live P (.level x y z) →
      G (P ++ [w5 x y z i] ++ [w6 x y z i (i+1)] ++ [w7 x y z i])

theorem floor_book : Book Floor.F

theorem closed : CallClosed G

theorem under_floor : ∀ X, Under Floor.F X → G X

theorem G.valid (g : G P) : Valid P

theorem G.stable (g : G P) : Stable P

theorem G.strict (g : G Q) (p : P <+: Q) (baseP : base <+: P) (ne : P≠Q) : Book P
```

## Shape and pointers

A non-base triple points **exactly** to the node at y targeting x and the
entry at z using (x,y). Its node's own level ends strictly below x by
`Live.edgeInfo`. Applying this again gives successively earlier levels.
The W7 parameter i is the address of the root, two before the cap.

```lean
def Triple (P : Pat) (x y z : ℕ) :=
  (x=0 ∧ y=1 ∧ z=2) ∨
  (3≤x ∧ x<y ∧ y<z ∧ Points P x y ∧ w4 x y z ∈ P)

def Shape (P : Pat) (k : ℕ) (r : R) :=
  (∃ x y, r=w4 x y k) ∨
  ∃ x y z, Triple P x y z ∧
    (r=w5 x y z k ∨ (∃ j, r=w6 x y z j k) ∨ ∃ i, k=i+2 ∧ r=w7 x y z i ∧ k=P.length)

theorem G.shape (g : G P) (m : r ∈ P) (d : 3 ≤ fromEnd r.1 2) :
    Shape P (fromEnd r.1 2) r

theorem Triple.read (g : G P) (t : Triple P x y z) :
    (x=0 ∧ y=1 ∧ z=2) ∨ (3≤x ∧ x<y ∧ y<z ∧
      (∃ a b c, P[y-1]?=some (w6 a b c x y)) ∧ P[z-1]?=some (w4 x y z))

theorem floor_shape (h : Under Floor.F P) (lo : 3≤k) (hi : k≤P.length) :
    Shape P k P[k-1]

theorem width_bound (h : Under Floor.F P) (r : R) (m : r ∈ P) :
    r.1.length ≤ 7
```

## Why copying works

[Replay.lean](../../../lean/LogicUnity/Lanes/AstraA9/Replay.lean) transports
a segment by a map increasing on the names it uses. At the first row
only live keys meeting the first gate need to transfer. After one row
the simulation covers all live supported keys, including newly born
ones. A later pair follows the image of its own root. A pair cannot
start a replay at a live target.

* A limit repeats a segment whose first gate may be below its start.
  Requiring its start to stay available as a target during every
  repetition is too strong. Each replica preserves all names needed
  through the first gate. `copies_book` proves this for every copy count.
* A one-name copy starts at y with gate x. Live keys ending strictly
  below x stay fixed. The only other key that can pass that gate is
  target x. Its image y, z or j is already a target.
* A cap copies from z, which can be row 2. The first image is the
  entry (i,i+1) at i+2. `Live.levelCut` leaves only five possible
  supported keys ending at or above x just after the old entry. They
  are the three targets x,y,z, the link (x,y) and the level (x,y,z).
  The receiving frame and the new entry supply all five.
* In every Book, a suitable row is a W5 whose third name z points to
  the entry with predecessor y. Its chain stops immediately. A cap
  is also stable because the root at i has predecessor z. The only
  unstable intermediate copy is the pair move. It copies its root
  to (x,y,i,i+1,i+2)/2, reads the chain [i,z,y], and inserts exactly z.
  The resulting W6 and W7 are both accounted for before the sweep
  returns through the retained stable prefix.

## Exact M children

The formulas are in [Single](../../../lean/LogicUnity/Lanes/AstraA9/Single.lean),
[Completion](../../../lean/LogicUnity/Lanes/AstraA9/Completion.lean) and
[Cap](../../../lean/LogicUnity/Lanes/AstraA9/Cap.lean). The raw case premise
ensures the source interval is supported. The total functions below are
used only on those names, as proved by `copy_rule`. `span` uses one-based
half-open intervals.

```lean
def w4 (x y k : ℕ) : R := ([x,y,k,k+1],1)
def w5 (x y z k : ℕ) : R := ([x,y,z,k,k+1],2)
def w6 (x y z j k : ℕ) : R := ([x,y,z,j,k,k+1],3)
def w7 (x y z i : ℕ) : R := ([x,y,z,i,i+1,i+2,i+3],3)

def span (P : Pat) (i j : ℕ) := (P.drop (i-1)).take (j-i)
/-- Total extension of the one-name move. On a successful copy,
every entry of the source segment lies in oneDom. -/
def single (x y t k v : ℕ) := if v<x then v else if v<y then t else k+v-y
/-- The cap sends x to i and y to i+1. Only values on twoDom matter. -/
def double (x y z i v : ℕ) := if v<x then v else if v=y then i+1 else
    if v<z then i else i+2+v-z
def oneDom (x y v : ℕ) : Prop := v≤x ∨ y≤v
def twoDom (x y z v : ℕ) : Prop := v≤x ∨ v=y ∨ z≤v

def frame (P : Pat) (x y z i : ℕ) :=
  P++[w5 x y z i]++[w6 x y z i (i+1)]

theorem M_entry (p : Book P) (l : Live P (.link x y)) (e : P.length+1=k)
    (c : Raw.case (P++[w4 x y k]) = .M) :
    let Q := P++(span P y k).map (mapRow (single x y y k))
    M (P++[w4 x y k])=some Q ∧ Book Q

theorem M_pair (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    M (P++[w5 x y z i]++[w4 z i (i+1)]) =
      some (frame P x y z i++[w7 x y z i])

theorem M_w5 (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=k)
    (c : Raw.case (P++[w5 x y z k]) = .M) :
    let Q := P++(span P y z).map (mapRow (single x y z k))
    M (P++[w5 x y z k])=some Q ∧ Book Q

theorem M_w6 (p : Book P) (l : Live P (.level x y z)) (lt : z<j)
    (v : Live P (.aim j)) (e : P.length+1=k)
    (c : Raw.case (P++[w6 x y z j k]) = .M) :
    let Q := P++(span P y z).map (mapRow (single x y j k))
    M (P++[w6 x y z j k])=some Q ∧ Book Q

theorem M_w7 (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i)
    (c : Raw.case (frame P x y z i++[w7 x y z i]) = .M) :
    let F := frame P x y z i
    let Q := F++(span F z i).map (mapRow (double x y z i))
    M (F++[w7 x y z i])=some Q ∧ Book Q
```

## Frontier and provenance

```lean
def SmallClosure : Prop :=
  ∀ (P : Pat) (r : R), Book P → Line P r → Under Floor.F (P++[r]) →
    Raw.case (P++[r])=.M → Ranked P → Ranked (P++[r])

/-- A terminal W7 in its unique position after a root and a node. -/
def CapClosure : Prop :=
  ∀ (P : Pat) (x y z i : ℕ), Book P → P.length+1=i → Live P (.level x y z) →
    let H := frame P x y z i
    let X := H++[w7 x y z i]
    Under Floor.F X → Raw.case X=.M → Ranked H → Ranked X

inductive Result : Pat → Pat → Prop
  | plain {P Q : Pat} : Book Q → Result P Q
  | formed {P : Pat} {x y z i : ℕ} : Book P → P.length+1=i → Live P (.level x y z) →
      Result (P++[w5 x y z i]++[w4 z i (i+1)]) (frame P x y z i++[w7 x y z i])

theorem G.result (g : G P) (s : StepR rawStep Q P) : Result P Q

theorem origin (h : Under Floor.F Q) :
    Book Q ∨ ∃ P, Under Floor.F P ∧ Result P Q

theorem pair_case (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    Raw.case (P++[w5 x y z i]++[w4 z i (i+1)])=.M
```

For the forward direction, rank passes to calls and to stable prefixes.
For the reverse direction, apply `ranked_of_under` and invert `G`.
The hypotheses of the two tests express membership in G by its
constructors, so validity and stability need no separate premises.

The extra reduction uses `origin`. The initial floor and all strict
base-containing prefixes are Books. A step has a Book child except
when a pair completes. Thus an actual cap in Under has an actual
predecessor pair in Under. Given the ranked strict prefix of the cap,
truncate it to the end of the root. Apply SmallClosure to the pair over
this shorter ranked prefix. Its M child is precisely the cap, hence
ranked. This use of the rank premise does not assume the floor ranked.

## Checks and failed variants

Run from the repository root.

```sh
bash lanes/astra/I1-floor/verify.sh
python3 tracks/A-reflection-algebra/code/i1_floor_invariant.py local 2
python3 lanes/astra/I1-floor/check.py local 7
python3 lanes/astra/I1-floor/check.py reach 10000 100
python3 lanes/astra/I1-floor/check.py weaken 5
```

All ten modules compiled with `lean -o` in dependency order using the
existing dependency build. No Lean errors or warnings, no proof holes
and no native decisions. The fourteen explicit axiom prints in
Frontier list only `propext`, `Classical.choice` and `Quot.sound`. The
verification script also runs the repository's ownership audit restricted
to A9 in a temporary file. It passed with
`I1_LANE_AUDIT 10 409 313 8` (modules, declarations, theorem declarations
including generated ones, private helpers). Lake reported local changes
in nine existing dependency checkouts while obtaining LEAN_PATH. I left
those untouched. No shared verification gate was run.

The Python checks are bounded evidence. The original shape rule loses
5 of 32 local patterns at K=2. The new generator passed all 12,202
patterns at K=7 and 10,000 sampled descendants up to 100 rows. The
local test included 338 W4 completions and 56 cap calls. The reach walk
uses E at 1 and 2. Both tests additionally check the original local
harness's children, including E at 2 and 4.

`weaken` disables one of the three W6 restrictions at a time. Each
variant fails. Keeping expired links fails at K=4. Above the base take
root 3, nodes 4 and 5 both targeting 3, then (3,4,6,7)/1. Reusing the
expired link (3,4) copies row 4 to a node at 6 targeting 4, which row
5 already closed. Keeping expired levels or targets fails at K=5.
These are counterexamples to the weakened rules, outside Under.

## Next step

My conjecture is that a useful rank argument should compare the pair
and its completed frame as one operation. Try a rank-preserving version
of `cap_sim` for the tail **after** the entry, under the ranked root
prefix and simultaneous substitution for precisely the five supported
keys of `Live.levelCut`. The finite list of keys and the exact pair
origin are evidence for this formulation. The missing argument is a
descent for repeated changes of receiving frame. Syntactic replay alone
does not give it.

## Other checked statements

The following source headers include the auxiliary lemmas for reuse.
They use the implicit variables of the indicated module.

<details>
<summary>Grammar.lean</summary>

```lean
theorem High.mono (h : High n B) (le : m ≤ n) : High m B

theorem High.app : High n (P++Q) ↔ High n P ∧ High n Q

theorem Live.more (l : Live P a) (h : High a.bound B) : Live (P++B) a

theorem Live.add (l : Live P a) (h : a.bound ≤ gate r) : Live (P++[r]) a

theorem Live.fresh (e : P.length+1=a.endAt) (b : Born P r a) : Live (P++[r]) a

theorem Live.le (l : Live P a) : a.endAt ≤ P.length

theorem Live.split (l : Live (P++B) a) (h : a.endAt ≤ P.length) :
    Live P a ∧ High a.bound B

theorem Live.last (l : Live (P++[r]) a) :
    Born P r a ∧ P.length+1=a.endAt ∨ Live P a ∧ a.bound ≤ gate r

theorem Live.points (l : Live P (.link x y)) : Points P x y

theorem Book.starts (b : Book P) : Raw.base <+: P

theorem Book.size (b : Book P) : 2 ≤ P.length

theorem Book.unsnoc (b : Book (P++[r])) (h : 2 ≤ P.length) : Book P ∧ Line P r

theorem Book.pre (b : Book Q) (p : P <+: Q) (h : 2 ≤ P.length) : Book P

theorem Live.line (b : Book P) (l : Live P a) (h : 3 ≤ a.endAt) :
    ∃ H r B, P = H ++ [r] ++ B ∧ H.length+1 = a.endAt ∧ Born H r a ∧
      High a.bound B ∧ Book H ∧ Line H r

theorem Live.baseCases (b : Book P) (l : Live P a) (h : a.endAt < 3) :
    a = .level 0 1 2

theorem Live.edgeInfo (b : Book P) (l : Live P (.link x y)) :
    ∃ H a b' c B, P = H ++ [w6 a b' c x y] ++ B ∧ H.length+1=y ∧
      High (y+1) B ∧ Book H ∧ Live H (.level a b' c) ∧ c<x ∧ Live H (.aim x)

theorem Live.aimLo (b : Book P) (l : Live P (.aim j)) : 3 ≤ j

theorem Live.edgeOrd (b : Book P) (l : Live P (.link x y)) : 3 ≤ x ∧ x < y

theorem Book.member (b : Book P) (t : r ∈ P) :
    ∃ H B, P=H++[r]++B ∧ H.length+1=fromEnd r.1 2

theorem Book.unique {s : R} (b : Book P) (t : r ∈ P) (v : s ∈ P)
    (e : fromEnd r.1 2 = fromEnd s.1 2) : r=s

theorem Live.levelInfo (b : Book P) (l : Live P (.level x y z)) :
    (x=0 ∧ y=1 ∧ z=2) ∨
    ∃ H B, P=H++[w4 x y z]++B ∧ H.length+1=z ∧ High (z+1) B ∧ Book H ∧
      Live H (.link x y)

theorem Live.ord (b : Book P) (l : Live P (.level x y z)) : x < y ∧ y < z

theorem Live.bounds (b : Book P) (l : Live P a) :
    a.endAt ≤ P.length ∧ a.bound ≤ P.length+1 ∧ a.onNames (· ≤ a.endAt)

theorem LastRoot.noPoints (b : Book P) (p : LastRoot P z i) : ¬ Points P z i

theorem Live.seed : Live Raw.base (.level 0 1 2)

theorem Live.entryRow (b : Book P) (l : Live P (.level x y z)) : w4 x y z ∈ P

theorem Book.stable (b : Book P) : Stable P
```

</details>

<details>
<summary>Replay.lean</summary>

```lean
theorem Born.first (b : Book P) (g : Born P r (.aim j)) : First P r

theorem gate_mem (l : Line P r) : gate r ∈ r.1

theorem gate_map (l : Line P r) (f : ℕ → ℕ) : gate (mapRow f r) = f (gate r)

theorem Sim.step (p : Book P) (q : Book Q) (l : Line P r)
    (s : ∀ x ∈ r.1, S x) (o : StrictMonoOn f {x | S x})
    (k0 : f (P.length+1)=Q.length+1) (k1 : f (P.length+1+1)=Q.length+1+1)
    (u : Sim P Q S f (gate r))
    (pr : ∀ z i, r=w4 z i (i+1) → P.length=i → LastRoot P z i →
      Q.length=f i ∧ LastRoot Q (f z) (f i)) :
    Book (Q++[mapRow f r]) ∧ Sim (P++[r]) (Q++[mapRow f r]) S f (P.length+2)

theorem replay (p : Book P) (q : Book Q) (b : Book (P++B))
    (s : Supports S B) (o : StrictMonoOn f {x | S x})
    (shift : ∀ n, f (P.length+1+n)=Q.length+1+n)
    (init : ∀ r D, B=r::D → Sim P Q S f (gate r) ∧
      (∀ z i, r=w4 z i (i+1) → P.length=i → LastRoot P z i →
        Q.length=f i ∧ LastRoot Q (f z) (f i))) :
    Book (Q++B.map (mapRow f))
```

</details>

<details>
<summary>Limits.lean</summary>

```lean
theorem Book.rootEnd (b : Book (P++[w5 x y z i])) :
    Book P ∧ P.length+1=i ∧ Live P (.level x y z)

theorem Book.valid (b : Book P) : Valid P

theorem Key.fixed {f : ℕ → ℕ} (l : a.onNames (· ≤ a.endAt))
    (h : ∀ n ≤ a.endAt, f n = n) : a.rename f = a

theorem Book.lineMem (p : Book P) (b : Book (P++B)) (t : r∈B) :
    ∃ H, Line H r

theorem copies_book (p : Book P) (b : Book (P++B)) (e : P.length+1=j)
    (start : ∀ r D, B=r::D → First P r ∧ High (gate r) B) (n : ℕ) :
    Book (P++copies j B n)

theorem limit_book (b : Book P) (l : Live P (.aim j)) (m : ℕ) :
    Book (P.take (j-1)++copies j (P.drop (j-1)) (2^(m+1)))
```

</details>

<details>
<summary>Copy.lean</summary>

```lean
theorem span_eq (e : H.length+1=i) (d : H.length+1+B.length=j) (D : Pat) :
    span (H++B++D) i j = B

theorem act4 (_h : x<y) (d : y<k) : Action (w4 x y k) (oneDom x y) (single x y y k)

theorem act5 (_h : x<y) (d : y<z) (q : z<k) :
    Action (w5 x y z k) (oneDom x y) (single x y z k)

theorem act6 (_h : x<y) (d : y<z) (q : z<j) (u : j<k) :
    Action (w6 x y z j k) (oneDom x y) (single x y j k)

theorem act7 (h : x<y) (d : y<z) (q : z < i) :
    Action (w7 x y z i) (twoDom x y z) (double x y z i)

theorem actionRows (a : Action r S f) {C : Pat}
    (e : optMap (fun t : R => (ap t.1 r.1 r.2).map (fun s => (s,t.2))) B=some C) :
    Supports S B ∧ C=B.map (mapRow f)

theorem copy_rule (a : Action r S f) (lo : fromEnd r.1 (r.2+2)=i)
    (hi : fromEnd r.1 (r.2+1)=j) (pos : 0 < i) (fit : j ≤ P.length+1) (c : Raw.case (P++[r]) = .M) :
    Supports S (span P i j) ∧
    copied (P++[r]) = some (P++(span P i j).map (mapRow f))
```

</details>

<details>
<summary>Single.lean</summary>

```lean
theorem single_book (p : Book P) (q : Book (P++D)) (l : Live P (.link x y))
    (d : High y D) (v : Live (P++D) (.aim t)) (h : y ≤ t)
    (e : P.length+1=z) (u : (P++D).length+1=k)
    (s : Supports (oneDom x y) (span (P++D) y z)) :
    Book ((P++D)++(span (P++D) y z).map (mapRow (single x y t k)))

theorem Book.finish (b : Book Q) (c : copied P=some Q) :
    M P=some Q ∧ Book Q

theorem level_single (p : Book P) (l : Live P (.level x y z)) (pos : x≠0)
    (v : Live P (.aim t)) (h : z≤t) (u : P.length+1=k)
    (s : Supports (oneDom x y) (span P y z)) :
    Book (P++(span P y z).map (mapRow (single x y t k)))
```

</details>

<details>
<summary>Completion.lean</summary>

```lean
theorem frame_book (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    Book (frame P x y z i)

theorem pair_copy (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    copied (P++[w5 x y z i]++[w4 z i (i+1)]) =
      some (P++[w5 x y z i]++[w5 x y i (i+1)])

theorem pair_complete (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    let U := P++[w5 x y z i]
    fullcomp (U++[w5 x y i (i+1)]) (U.length+1) =
      frame P x y z i++[w7 x y z i]

theorem finish_last (p : Stable P) (c : copied Q=some (P++[r]))
    (s : suitable r.1=true) (h : fullcomp (P++[r]) (P.length+1)=P++B) :
    M Q=some (P++B)
```

</details>

<details>
<summary>Cap.lean</summary>

```lean
theorem Live.edgeCut (p : Book P) (l : Live P (.link x y)) (v : Live P a)
    (s : a.onNames (twoDom x y z)) (d : P.length+1=z) :
    a.endAt<x ∨ a = .aim x ∨ a = .aim y ∨ a = .link x y

theorem Live.levelCut (p : Book (H++[w4 x y z])) (d : H.length+1=z)
    (l : Live (H++[w4 x y z]) (.level x y z)) (v : Live (H++[w4 x y z]) a)
    (s : a.onNames (twoDom x y z)) :
    a.endAt<x ∨ a = .aim x ∨ a = .aim y ∨ a = .link x y ∨
      a = .aim z ∨ a = .level x y z

theorem cap_sim (p : Book (H++[w4 x y z])) (d : H.length+1=z)
    (l : Live (H++[w4 x y z]) (.level x y z))
    (g : High (z+1) B) (e : (H++[w4 x y z]++B).length+1=i)
    (n : ℕ) :
    Sim (H++[w4 x y z]) (frame (H++[w4 x y z]++B) x y z i++[w4 i (i+1) (i+2)])
      (twoDom x y z) (double x y z i) n

theorem cap_book (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i)
    (s : Supports (twoDom x y z) (span (frame P x y z i) z i)) :
    Book (frame P x y z i++(span (frame P x y z i) z i).map (mapRow (double x y z i)))
```

</details>

<details>
<summary>Closed.lean</summary>

```lean
theorem G.pre (g : G Q) (p : P <+: Q) (b : base <+: P) : G P

theorem Result.good (h : Result P Q) : G Q

theorem G.M_result (g : G P) (c : Raw.case P=.M) (e : M P=some Q) : Result P Q

theorem G.node (g : G (P++[nodeRow j (P.length+1)])) (h : 3≤j) :
    Book P ∧ Live P (.aim j)

theorem G.M_closed (g : G P) (c : Raw.case P=.M) (e : M P=some Q) : G Q

theorem G.step (g : G P) (s : StepR rawStep Q P) : G Q
```

</details>

<details>
<summary>Shape.lean</summary>

```lean
theorem Live.triple (p : Book P) (l : Live P (.level x y z)) (h : P <+: Q) :
    Triple Q x y z

theorem Book.shape (b : Book P) (h : P <+: Q) (m : r ∈ P)
    (d : 3 ≤ fromEnd r.1 2) : Shape Q (fromEnd r.1 2) r
```

</details>

<details>
<summary>Frontier.lean</summary>

```lean
theorem ranked_pre (g : G P) (p : P <+: Q) (r : Ranked Q) : Ranked P

theorem ranked_under (r : Ranked Floor.F) (h : Under Floor.F P) : Ranked P
```

</details>
