# I1-floor · Run 4 · The two-pair tape

**Closed in Lean.** The grammar, exact M children, rank split and rank itself hold on `work/i1-recovery-20261212`. All files for integration are new. I left commits and pushes to the integrating collaborator.

```lean
theorem under_two : ∀ X, Under (Stages.startTape 2) X → G₂ X
theorem width_two (u : Under (Stages.startTape 2) P) (m : r∈P) :
    r.1.length≤9 ∧ r.2≤4
theorem last_split : Ranked (Stages.startTape 2) ↔
    Outstanding .entry ∧ Outstanding .root ∧ Outstanding .node ∧ Long .cap ∧ Long .face
theorem all_trees (t : Tree 5 7 8 9 10 T) : Ranked (eight++[w5 5 7 8 9]++T)
theorem two_ranked : Ranked (Stages.startTape 2)
theorem under_two_ranked (u : Under (Stages.startTape 2) P) : Ranked P
```

The first two declarations are in `LogicUnity.Lanes.AstraA9`, the rest in its `Tape` namespace. Import [TapeRank](../../../lean/LogicUnity/Lanes/AstraA9/TapeRank.lean) for the proofs and [TapeWitness](../../../lean/LogicUnity/Lanes/AstraA9/TapeWitness.lean) for literal occurrences. The rank proof uses the completion lane's new [OrbitPanel](../../../lean/LogicUnity/Lanes/AstraA7/OrbitPanel.lean) and its marked worlds. It does not call that lane's `Orbit.two_ranked` result from `OrbitTwo.lean`. The two proofs share substantial infrastructure. The grammar and split stand separately from the tree argument.

## 1. What survives a row

A book starts with the two base rows. Addresses start at 1. Write a row as its entries followed by /step, and suppress its last two entries `k,k+1` when naming its parameters. A link `(h,b)` means a node **at b aimed at h**. A level `(x,y,z)` remembers the interval `[y,z)` and the entry at z. The initial level is `(0,1,2)`. An aim is an address that a subsequent node can still name.

| Row at k | Required before appending | Gate | Keys born |
|---|---|---|---|
| W4 entry `x,y` /1 | link `(x,y)` | k | level `(x,y,k)`, aim k |
| W4 pair `z,i` /1 | immediately after a W5 with third name z at i | k | none |
| W5 root `x,y,z` /2 | level `(x,y,z)` | k | aim k |
| W6 node `x,y,z,j` /3 | that level and aim j with z < j | j | link `(j,k)`, aim k |
| W7 cap `x,y,z,h,b` /3 | that level and link `(h,b)` with z < h | b | none |
| W8 face `x,y,z,a,h,b` /4 | that level, aim a, link `(h,b)` with z < a < h | k | level `(h,b,k)`, aim k |

Old links and levels survive if their final address is strictly below the gate. Aims survive equality too. The cap uses the link **before** closing it. That accounts for `need = gate+1` at W7 in the replay proof. At W8 the old level tells us where the face reads, a tells us where to stop, and the link gives the new names. The new entry has predecessor b. Following the old level backwards reaches a W4 or another W8 at a strictly smaller address. This nesting permits several levels on the same link.

My first Python candidate failed at the root `[5,7,8,9,10]/2`. Recording the face as an aim alone lost its level `(5,7,8)`. The corrected rule preserves the old level and creates the new one. A second pitfall is treating the pair as an entry. The pair follows a root at i, whereas a link ending at i requires a node there. Uniqueness by address separates them.

`G₂` requires validity, stability and either a book or one of three literal opening tapes. Every proper prefix containing the base of each exception is a book. `Sim.step` transports the live keys needed by the next copied row. `replay` iterates this, including for arbitrary limit indices in `limit_book`. `Book.step` also handles deletion and successor by prefix closure. Thus `closed` proves the invariant for arbitrary interleavings of calls and prefixes. We only need the implication from occurrence to grammar. After three M calls, `post_under` gives ordinary books throughout.

`Grammar.width` sharpens the bound. The only possible width-nine occurrence is the last row of `third`, which is reached. `names_at` and `moves_iff` identify **exactly** the moved external names on any M call as the entries before the lower cut. They all occur together in one source row. There are one or two, except for the three on that single W9.

## 2. Exact calls

The exceptions in `opening` are finite equalities checked with Lean's `decide`.

1. Start with the base, root 3, pair 4 and `[2,3,5,6]/1`. The last row copies the root and pair to `w5 0 1 3 5` and `w4 3 5 6`. Completion leaves the first four rows, adds node 5 aimed at 3 and cap 6, then `[3,5,7,8]/1`. This is `second`.
2. The last row reads `[5,7)`. It copies node `[0,1,2,5,7,8]/3` and cap `[0,1,2,5,7,8,9]/3`. Completion at 8 fills the missing 3, giving face `[0,1,2,3,5,7,8,9]/4` and terminal `[0,1,2,3,5,7,8,9,10]/4`. This is `third`.
3. W9 reads `[3,5)`, moving `0,1,2` to `5,7,8`. Its copy is already complete. The result `post` ends in root 9 on the face level and pair 10.

For an ordinary M row at k, retain its strict prefix P and append the following image. Intervals are half-open. Names below x stay fixed, and addresses from the lower cut onwards translate so that the lower cut goes to k. The pair has its own completion rule.

| Clause | Span | Redirection or completed suffix |
|---|---|---|
| entry | `[y,k)` | x ↦ y |
| root | `[y,z)` | x ↦ z |
| node | `[y,z)` | x ↦ j |
| pair after root i | `[i,i+1)` | raw copy `w5 x y i (i+1)` completes to `w6 x y z i (i+1)` and `w7 x y z i` |
| cap | `[z,h)` | x,y ↦ h,b |
| face | `[z,a)` | x,y ↦ h,b |

`Rule.call` proves these formulas over the grammar with validity, stability and the M hypothesis. An unsupported read may delete. The pair always has case M. For the remaining five clauses `copied` already equals M. To see why, the first node in a one-name read closes levels ending at the moved name. A two-name read starts at the level entry. In the rest of either span, a suitable W5 needs a supported level and a suitable W7 needs a live link. Its second address must exceed the cut, so the intervening node gate forces its first address above the cut too. `Clear.dry` excludes moving gap endpoints and `AstraA8.Five.scheduled` finishes. Including both opening completions, `completion_bound` gives either the unchanged copy or exactly one additional row.

## 3. The strict-prefix split and the p_BO contribution

`Test c` means that at an actual M occurrence `P++[r]` under the start, `Ranked P` implies rank of the exact child Q in clause c. `two_iff` has all six tests. The reverse direction first passes the three exceptional calls by rank equivalence and then applies `ranked_of_under` at `post`. The forward direction uses downward closure. No converse to `frontier_bo` is used.

* `local_iff` uses A7's `Two.other_iff` to remove the base two-name window (head 0, lower cut 2), and restricts occurrence to `Under post`.
* `Rest.pair` derives the pair test. At the base level with i = 3 it uses the floor. For i > 3 a strong root and pointer give the frame. In the cap window `Two.reduce` cannot return a small pair, since its preceding root would coincide with the retained node. At higher levels apply the node test and then the cap test, allowing deletion at either stage.
* `Covered.rank` and `Rule.covered` apply the old results to **any clause** when the acting tape or its output has a certificate in the following table. The bare case uses the ranked strict prefix to rank the history before the strong parent.
* `one_row` reduces a higher singleton double read to an entry or a face on a strictly earlier level over the same prefix. `Wide.double` inducts on the lower cut. At the base face, `Singles.base_face` uses A7's fixed window with the second name at a node, again preventing a pair.

| Certificate | Theorem paying for it |
|---|---|
| `Under AstraA.Named.bo X` | `AstraA8.Transform.under_bo_ranked` |
| `Under Floor.F X` | `ranked_under floor_ranked` |
| `many H h U k` with h > 3, `Under Floor.F (block H h)` and the actual root occurrence under H | `all_copies` |
| valid stable image of `Floor.bare n` at the specified addresses with a strong parent, good receiver and earlier prefix of P | `Two.Param.bare_all` via `Two.acting_rank` |

This leaves `last_split` with three one-name tests and two double tests of length at least two. All five require head ≥ 3 and exclude certificates on either side. Width alone supplies no such certificate. The two long shapes really occur. `long_cap` reads `[13,20)` at `[11,12,13,20,21,22,23]/3`. `long_face` reads `[20,27)` at `[17,19,20,27,29,31,32,33]/4`. Each copies seven rows, a translated `Two.body` of `eight`. The witnesses make no claim of noncoverage.

## 4. Where the A-R802 world assumptions change

All occurrences below are proved under `post` in TapeWitness, hence under the start by `at_post` and transitivity.

* **One external name fails for the source of a face.** At address 20, `[11,13,14,15,17,19,20,21]/4` reads `[14,15)`, exactly `[11,13,14,15]/1`. Both 11 and 13 are external and above 3. `two_external` rules out `Safe h 14` for every h. This also answers the cap-only question. The face moves two names and its exact child ends in `[17,19,20,21]/1`. The opening W9 goes further and moves three.
* **In-place clearance alone is insufficient.** That child reads `[19,20)`, the node `[11,13,14,17,19,20]/3`. It passes `Param.Clear 17 19` in place, yet `receiver` rules out a ground block by `ground_safe`. Saving `(11,13,14)` makes this same receiver a block in the pushed world (`pushed_receiver`). There is also an actual failure of the gap condition in `second`. Its read `[5,7)` contains `[0,1,2,3,5,6,7]/3` with gapHi 3, violating `Param.Clear 3 5`.
* **One interval per level survives, with a qualification about nesting.** Each grammar level still designates one interval. A single chain of successively pushed A-R802 levels cannot encode all live levels in order. In `twins` the consecutive faces `[0,1,2,3,5,7,8,9]/4` and `[0,1,2,3,5,7,9,10]/4` leave both `(5,7,8)` and `(5,7,9)` live. Their intervals are `[7,8)` and `[7,9)`. The next push would require 8 < 5 by `Level.hh` (`no_push_twins`). This is an obstruction to that particular encoding. The marked-world construction retains the old read separately from the new level.
* **One extra row per completion survives everywhere.** The opening and pair examples attain the bound. The face-producing completion is the second opening call. Ordinary faces themselves copy without inserting a row.

## 5. Closing the split

The p_BO reductions above isolate the remaining tests. The additional rank argument uses A7's marked worlds to prove a stronger statement at a common ancestor of the tests.

`Tree h b c i j T` describes a nonempty finite tree of W6 rows in preorder, starting at j with aim i. Attach a subtree at the next address with aim j. `Tree.map` transports the tree under tail translations. `Tree.block` uses the node rule and the child rule recursively in a pushed world. `tree_panel` places it after a root. `face_tree` attaches the panel to a marked face, and `tree_layer` joins it to the preceding cap and pair. Applying this layer to the seed gives rank. `Tree.append` supplies validity and stability, so `all_trees` requires only the tree derivation.

Four M calls from `post` reach `chainTwo` by a literal equality proved with `decide`. Its final rows are the root at 9 and the chain 10 → 9, 11 → 10. This is a two-node instance of `all_trees`, reached before the first limit. `AstraA6.moves_rank_iff` gives `post_ranked`. By downward closure and `Rule.rank`, every exact child under `post` is ranked. This proves the five tests of `last_split` and hence `two_ranked`. Finally `all_tests` recovers all six original tests and `under_two_ranked` covers all occurrences. There is no circular appeal to the rank of the start to prove the five tests.

For comparison, A7's [OrbitTwo](../../../lean/LogicUnity/Lanes/AstraA7/OrbitTwo.lean) ranks the family `first m` through a group of nodes and uses the limit branch. Here the finite-tree lemma allows the proof to stop the literal calculation earlier. Neither an ordinal value nor the general I-1 assertion is claimed here.

**Conjecture and single next step.** I expect a second saved mark to let the same tree construction handle the extra pair produced by the W9 read in [OrbitNine.nine_gap](../../../lean/LogicUnity/Lanes/AstraA7/OrbitNine.lean). The evidence is the transport of arbitrary subtrees after the first mark and the strictly earlier face in `one_row`. The concrete next test is to build a marked stem for the suffix `[6,9,10,11,12]/2`, `[10,11,12,13]/1`, `[10,11,13,14]/1` over that literal prefix, preserving the predecessor at 10. The second pair is outside `Tree`. This extension remains conjectural.

## 6. Reproduction and verification

From the repository root, with the other lanes' dependencies compiled through OrbitPanel and OverFrame, run

```bash
python3 lanes/astra/I1-floor/check4.py 90
python3 lanes/astra/I1-floor/check4.py 32 --prefixes
bash lanes/astra/I1-floor/verify-4.sh
```

The Python checks are bounded evidence. [check4.py](check4.py) imports the existing `check.py` and uses limit indices 1 and 2. It tests the gates outside the exceptional final rows, the exact moved names and their simultaneous occurrence, and the extra-row count. The first run checked 10,867 distinct states with no pending states within those bounds. The second also followed every proper prefix containing the base. It checked 50,000 states and stopped at the budget with 40,439 queued. Both passed.

[verify-4.sh](verify-4.sh) compiled the 18 new modules individually with `lean -j3`. It used the compiled-module collector from `verification/i1/LaneAxiomAudit.lean` restricted to `AstraA9.Tape*`. Result `I1_LANE_AUDIT 18 547 400 1` means 18 modules, 547 declarations, 400 theorem declarations including generated ones and one private helper. No disallowed axiom appeared. The explicit checks for `under_two`, `last_split`, `all_trees` and `two_ranked` each report just `propext`, `Classical.choice` and `Quot.sound`. No sorry or native_decide. The only warnings came from Lake reporting local changes in dependency checkouts while obtaining LEAN_PATH.

## 7. Exact Lean statements

The following copies include the source variables, definitions and all 137 written theorem signatures. Proof terms are omitted. The module links give the imports and open namespaces.

### [TapeGrammar.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeGrammar.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

def seven (x y z i j k : ℕ) : R := ([x,y,z,i,j,k,k+1],3)

def face (x y z a h b c : ℕ) : R := ([x,y,z,a,h,b,c,c+1],4)

def gate (r : R) : ℕ :=
  if r.1.length = 6 ∨ r.1.length = 7 then fromEnd r.1 3 else fromEnd r.1 2

def High (n : ℕ) (B : Pat) := ∀ r ∈ B, n ≤ gate r

inductive Born (H : Pat) : R → Key → Prop
  | base : Born H (w4 0 1 2) (.level 0 1 2)
  | entry {x y k} : Points H x y → Born H (w4 x y k) (.level x y k)
  | start {x y k} : Points H x y → Born H (w4 x y k) (.aim k)
  | root {x y z k} : Born H (w5 x y z k) (.aim k)
  | node {x y z j k} : Born H (w6 x y z j k) (.aim k)
  | edge {x y z j k} : Born H (w6 x y z j k) (.link j k)

  | faceAim {x y z a h b c} : Born H (face x y z a h b c) (.aim c)
  | faceLevel {x y z a h b c} : Born H (face x y z a h b c) (.level h b c)

def Live (P : Pat) (a : Key) : Prop :=
  ∃ H r B, P = H ++ [r] ++ B ∧ H.length+1 = a.endAt ∧ Born H r a ∧ High a.bound B

def LastRoot (P : Pat) (z i : ℕ) : Prop := ∃ H x y, P = H ++ [w5 x y z i]

inductive Line (P : Pat) : R → Prop
  | entry {x y k} : P.length+1=k → Live P (.link x y) → Line P (w4 x y k)
  | root {x y z k} : P.length+1=k → Live P (.level x y z) → Line P (w5 x y z k)
  | node {x y z j k} : P.length+1=k → Live P (.level x y z) → z<j →
      Live P (.aim j) → Line P (w6 x y z j k)
  | pair {z i} : P.length=i → LastRoot P z i → Line P (w4 z i (i+1))

  | sealRow {x y z i j k} : P.length+1=k → Live P (.level x y z) → z< i →
      Live P (.link i j) → Line P (seven x y z i j k)
  | faceRow {x y z a h b c} : P.length+1=c → Live P (.level x y z) → z<a →
      Live P (.aim a) → a<h → Live P (.link h b) → Line P (face x y z a h b c)

inductive Book : Pat → Prop
  | base : Book base
  | snoc {P r} : Book P → Line P r → Book (P ++ [r])

variable {P Q H B : Pat} {r : R} {a : Key} {x y z i j k n m : ℕ}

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

inductive Entry (x y z : ℕ) : R → Prop
  | four : Entry x y z (w4 x y z)
  | eight (u v w a : ℕ) : Entry x y z (face u v w a x y z)

theorem Live.levelInfo (b : Book P) (l : Live P (.level x y z)) :
    (x=0 ∧ y=1 ∧ z=2) ∨
    ∃ H B r, P=H++[r]++B ∧ H.length+1=z ∧ High (z+1) B ∧ Book H ∧
      Live H (.link x y) ∧ Entry x y z r

theorem Live.ord (b : Book P) (l : Live P (.level x y z)) : x < y ∧ y < z

theorem Live.bounds (b : Book P) (l : Live P a) :
    a.endAt ≤ P.length ∧ a.bound ≤ P.length+1 ∧ a.onNames (· ≤ a.endAt)

theorem LastRoot.noPoints (b : Book P) (p : LastRoot P z i) : ¬ Points P z i

theorem Live.seed : Live Raw.base (.level 0 1 2)

theorem Live.entryRow (b : Book P) (l : Live P (.level x y z)) :
    ∃ r ∈ P, Entry x y z r

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapeReplay.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeReplay.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

variable {P Q H B : Pat} {r : R} {a : Key} {x y z i j k n m : ℕ}
  {S : ℕ → Prop} {f : ℕ → ℕ}

def Sim (P Q : Pat) (S : ℕ → Prop) (f : ℕ → ℕ) (n : ℕ) :=
  ∀ a : Key, Live P a → a.onNames S → a.bound ≤ n → Live Q (a.rename f)

def First (P : Pat) (r : R) :=
  ∀ z i, r = w4 z i (i+1) → P.length=i → LastRoot P z i → False

theorem Born.first (b : Book P) (g : Born P r (.aim j)) : First P r

theorem gate_mem (l : Line P r) : gate r ∈ r.1

theorem gate_map (l : Line P r) (f : ℕ → ℕ) : gate (mapRow f r) = f (gate r)

def need (r : R) := if r.1.length=7 then gate r+1 else gate r

theorem gate_le (r : R) : gate r ≤ need r

theorem Sim.step (p : Book P) (q : Book Q) (l : Line P r)
    (s : ∀ x ∈ r.1, S x) (o : StrictMonoOn f {x | S x})
    (k0 : f (P.length+1)=Q.length+1) (k1 : f (P.length+1+1)=Q.length+1+1)
    (u : Sim P Q S f (need r))
    (pr : ∀ z i, r=w4 z i (i+1) → P.length=i → LastRoot P z i →
      Q.length=f i ∧ LastRoot Q (f z) (f i)) :
    Book (Q++[mapRow f r]) ∧ Sim (P++[r]) (Q++[mapRow f r]) S f (P.length+2)

theorem replay (p : Book P) (q : Book Q) (b : Book (P++B))
    (s : Supports S B) (o : StrictMonoOn f {x | S x})
    (shift : ∀ n, f (P.length+1+n)=Q.length+1+n)
    (init : ∀ r D, B=r::D → Sim P Q S f (need r) ∧
      (∀ z i, r=w4 z i (i+1) → P.length=i → LastRoot P z i →
        Q.length=f i ∧ LastRoot Q (f z) (f i))) :
    Book (Q++B.map (mapRow f))

theorem Book.rootEnd (b : Book (P++[w5 x y z i])) :
    Book P ∧ P.length+1=i ∧ Live P (.level x y z)

theorem Book.lineMem (p : Book P) (b : Book (P++B)) (t : r∈B) :
    ∃ H, Line H r

theorem copies_book (p : Book P) (b : Book (P++B)) (e : P.length+1=j)
    (start : ∀ r D, B=r::D → First P r ∧ need r=gate r ∧ High (gate r) B) (n : ℕ) :
    Book (P++copies j B n)

theorem limit_book (b : Book P) (l : Live P (.aim j)) (m : ℕ) :
    Book (P.take (j-1)++copies j (P.drop (j-1)) (2^(m+1)))

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapeGaps.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeGaps.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

variable {P Q H B : Pat} {r : R} {x y z i j k n m : ℕ} {S : ℕ → Prop}

def Clear (x i : ℕ) (S : ℕ → Prop) (P : Pat) :=
  (∀ u v w, Live P (.level u v w) → S w → w<x ∨ i≤w) ∧
  (∀ h b, Live P (.link h b) → i<b → i<h)

def Dry (x i : ℕ) (B : Pat) :=
  ∀ r∈B, suitable r.1=true → gapHi r<x ∨ i≤gapHi r

theorem Clear.next (d : Clear x i S P) (_l : Line P r) (len : i≤P.length)
    (hi : i<gate r) : Clear x i S (P++[r])

theorem Clear.dry (d : Clear x i S P) (p : Book P) (b : Book (P++B))
    (len : i≤P.length) (hi : High (i+1) B) (s : Supports S B) : Dry x i B

theorem Dry.finish (d : Dry x i (span P i j)) (v : Valid (P++[r])) (s : Stable P)
    (a : r.1.headD 0=x) (lo : cutLo r=i) (hi : cutHi r=j)
    (cp : copied (P++[r])=some Q) : M (P++[r])=some Q

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapeSingle.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeSingle.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

variable {P Q H B D : Pat} {r : R} {a : Key} {x y z i j k n m t : ℕ}

theorem single_book (p : Book P) (q : Book (P++D)) (l : Live P (.link x y))
    (d : High y D) (v : Live (P++D) (.aim t)) (h : y ≤ t)
    (e : P.length+1=z) (u : (P++D).length+1=k)
    (s : Supports (oneDom x y) (span (P++D) y z)) :
    Dry x y (span (P++D) y z) ∧
    Book ((P++D)++(span (P++D) y z).map (mapRow (single x y t k)))

theorem M_entry (p : Book P) (l : Live P (.link x y)) (e : P.length+1=k)
    (st : Stable P) (v₀ : Valid (P++[w4 x y k]))
    (c : Raw.case (P++[w4 x y k]) = .M) :
    let Q := P++(span P y k).map (mapRow (single x y y k))
    M (P++[w4 x y k])=some Q ∧ Book Q ∧ copied (P++[w4 x y k])=some Q

theorem level_single (p : Book P) (l : Live P (.level x y z)) (pos : x≠0)
    (v : Live P (.aim t)) (h : z≤t) (u : P.length+1=k)
    (s : Supports (oneDom x y) (span P y z)) :
    Dry x y (span P y z) ∧ Book (P++(span P y z).map (mapRow (single x y t k)))

theorem M_w5 (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=k)
    (st : Stable P) (v₀ : Valid (P++[w5 x y z k]))
    (c : Raw.case (P++[w5 x y z k]) = .M) :
    let Q := P++(span P y z).map (mapRow (single x y z k))
    M (P++[w5 x y z k])=some Q ∧ Book Q ∧ copied (P++[w5 x y z k])=some Q

theorem M_w6 (p : Book P) (l : Live P (.level x y z)) (lt : z<j)
    (v : Live P (.aim j)) (e : P.length+1=k)
    (st : Stable P) (v₀ : Valid (P++[w6 x y z j k]))
    (c : Raw.case (P++[w6 x y z j k]) = .M) :
    let Q := P++(span P y z).map (mapRow (single x y j k))
    M (P++[w6 x y z j k])=some Q ∧ Book Q ∧ copied (P++[w6 x y z j k])=some Q

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapeDouble.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeDouble.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

variable {P Q H B D : Pat} {r : R} {a : Key} {x y z i j k n m t : ℕ}

theorem Live.edgeCut (p : Book P) (l : Live P (.link x y)) (v : Live P a)
    (dom : twoDom x y z a.endAt) (d : P.length+1=z) :
    a.endAt<x ∨ a = .aim x ∨ a = .aim y ∨ a = .link x y

def place (x y z h b k v : ℕ) :=
  if v<x then v else if v=y then b else if v<z then h else k+v-z

variable {h b : ℕ}

theorem Live.aims (p : Book P) (l : Live P (.link h b)) :
    Live P (.aim h) ∧ Live P (.aim b)

theorem Live.door (p : Book P) (l : Live P (.level x y z)) :
    ∃ H r B, P=H++[r]++B ∧ H.length+1=z ∧ High (z+1) B ∧ Entry x y z r ∧
      (z=2 ∨ Book H ∧ Live H (.link x y))

theorem double_book (p : Book P) (l : Live P (.level x y z))
    (v : Live P (.link h b)) (zh : z<h) (zi : z< i)
    (e : P.length+1=k) (s : Supports (twoDom x y z) (span P z i)) :
    Dry x z (span P z i) ∧ Book (P++(span P z i).map (mapRow (place x y z h b k)))

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapeChildren.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeChildren.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

variable {P Q H B : Pat} {r : R} {x y z i j k : ℕ}

def frame (P : Pat) (x y z i : ℕ) :=
  P++[w5 x y z i]++[w6 x y z i (i+1)]

theorem frame_book (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    Book (frame P x y z i)

theorem pair_copy (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    copied (P++[w5 x y z i]++[w4 z i (i+1)]) =
      some (P++[w5 x y z i]++[w5 x y i (i+1)])

theorem pair_complete (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    let U := P++[w5 x y z i]
    fullcomp (U++[w5 x y i (i+1)]) (U.length+1) =
      frame P x y z i++[w7 x y z i]

theorem M_pair (st : Stable (P++[w5 x y z i])) (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    M (P++[w5 x y z i]++[w4 z i (i+1)]) =
      some (frame P x y z i++[w7 x y z i])

theorem pair_case (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    Raw.case (P++[w5 x y z i]++[w4 z i (i+1)])=.M

theorem pair_book (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    Book (frame P x y z i++[w7 x y z i])

theorem act7 {h b : ℕ} (xy : x<y) (yz : y<z) (zh : z<h) (hb : h<b) (bk : b<k) :
    Action (seven x y z h b k) (twoDom x y z) (place x y z h b k)

theorem M_seven {h b : ℕ} (p : Book P) (l : Live P (.level x y z)) (zh : z<h)
    (v : Live P (.link h b)) (e : P.length+1=k)
    (st : Stable P) (ok : Valid (P++[seven x y z h b k]))
    (c : Raw.case (P++[seven x y z h b k])=.M) :
    let Q := P++(span P z h).map (mapRow (place x y z h b k))
    M (P++[seven x y z h b k])=some Q ∧ Book Q ∧ copied (P++[seven x y z h b k])=some Q

theorem act8 {h b a : ℕ} (xy : x<y) (yz : y<z) (za : z<a) (ah : a<h) (hb : h<b) (bk : b<k) :
    Action (face x y z a h b k) (twoDom x y z) (place x y z h b k)

theorem M_face {h b a : ℕ} (p : Book P) (l : Live P (.level x y z)) (za : z<a) (ah : a<h)
    (v : Live P (.link h b)) (e : P.length+1=k)
    (st : Stable P) (ok : Valid (P++[face x y z a h b k]))
    (c : Raw.case (P++[face x y z a h b k])=.M) :
    let Q := P++(span P z a ).map (mapRow (place x y z h b k))
    M (P++[face x y z a h b k])=some Q ∧ Book Q ∧ copied (P++[face x y z a h b k])=some Q

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapeOpening.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeOpening.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

def four := base++[w5 0 1 2 3]++[w4 2 3 4]

def six := four++[w6 0 1 2 3 5]++[seven 0 1 2 3 5 6]

def eight := six++[w6 0 1 2 5 7]++[face 0 1 2 3 5 7 8]

def nine : R := ([0,1,2,3,5,7,8,9,10],4)

def second := six++[w4 3 5 7]

def third := eight++[nine]

def post := eight++[w5 5 7 8 9]++[w4 8 9 10]

theorem opening :
    Stages.startTape 2=four++[w4 2 3 5] ∧
    Raw.case (Stages.startTape 2)=.M ∧
    copied (Stages.startTape 2)=some (four++[w5 0 1 3 5,w4 3 5 6]) ∧
    M (Stages.startTape 2)=some second ∧
    Raw.case second=.M ∧
    copied second=some (six++[w6 0 1 2 5 7,seven 0 1 2 5 7 8]) ∧
    fullcomp (six++[w6 0 1 2 5 7,seven 0 1 2 5 7 8]) 8=third ∧
    M second=some third ∧ Raw.case third=.M ∧ copied third=some post ∧ M third=some post

theorem opening_steps : StepR rawStep second (Stages.startTape 2) ∧
    StepR rawStep third second ∧ StepR rawStep post third

theorem four_book : Book four

theorem six_book : Book six ∧ Live six (.level 0 1 2) ∧
    Live six (.aim 3) ∧ Live six (.aim 5)

theorem eight_book : Book eight ∧ Live eight (.level 5 7 8)

theorem post_book : Book post

inductive Grammar : Pat → Prop
  | book {P} : Book P → Grammar P
  | first : Grammar (Stages.startTape 2)
  | next : Grammar second
  | last : Grammar third

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapeRules.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeRules.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

variable {P Q H B : Pat} {r : R} {x y z i j k : ℕ}

inductive Clause where
  | entry | pair | root | node | cap | face
  deriving DecidableEq

inductive Rule : Clause → Pat → R → Pat → Prop
  | entry {P : Pat} {x y k} : Book P → P.length+1=k → Live P (.link x y) →
      Rule .entry P (w4 x y k) (P++(span P y k).map (mapRow (single x y y k)))
  | pair {P : Pat} {x y z i} : Book P → P.length+1=i → Live P (.level x y z) →
      Rule .pair (P++[w5 x y z i]) (w4 z i (i+1)) (frame P x y z i++[w7 x y z i])
  | root {P : Pat} {x y z k} : Book P → P.length+1=k → Live P (.level x y z) →
      Rule .root P (w5 x y z k) (P++(span P y z).map (mapRow (single x y z k)))
  | node {P : Pat} {x y z j k} : Book P → P.length+1=k → Live P (.level x y z) →
      z<j → Live P (.aim j) →
      Rule .node P (w6 x y z j k) (P++(span P y z).map (mapRow (single x y j k)))
  | cap {P : Pat} {x y z h b k} : Book P → P.length+1=k → Live P (.level x y z) →
      z<h → Live P (.link h b) →
      Rule .cap P (seven x y z h b k) (P++(span P z h).map (mapRow (place x y z h b k)))
  | faceRow {P : Pat} {x y z a h b k} : Book P → P.length+1=k → Live P (.level x y z) →
      z<a → Live P (.aim a) → a<h → Live P (.link h b) →
      Rule .face P (face x y z a h b k) (P++(span P z a).map (mapRow (place x y z h b k)))

theorem Rule.call {c} (t : Rule c P r Q) (v : Valid (P++[r])) (s : Stable (P++[r]))
    (m : Raw.case (P++[r])=.M) :
    M (P++[r])=some Q ∧ Book Q ∧
      (copied (P++[r])=some Q ∨
        c=.pair ∧ ∃ C, copied (P++[r])=some C ∧ Q.length=C.length+1)

theorem Book.rule (q : Book H) (m : Raw.case H=.M) :
    ∃ c P r Q, H=P++[r] ∧ Rule c P r Q

theorem Book.step (p : Book P) (v : Valid P) (s : Stable P) (call : StepR rawStep Q P) :
    Book Q

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapeClosed.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeClosed.lean)

```lean
namespace LogicUnity.Lanes.AstraA9

variable {P Q H : Pat} {r : R}

def G₂ (P : Pat) : Prop := Valid P ∧ Stable P ∧ Tape.Grammar P

namespace Tape

theorem strict (b : Book P) (p : H <+: P++[r]) (lo : base <+: H)
    (ne : H≠P++[r]) : Book H

theorem Grammar.pre (g : Grammar Q) (p : P <+: Q) (b : base <+: P) : Grammar P

theorem Grammar.step (g : Grammar P) (v : Valid P) (s : Stable P)
    (call : StepR rawStep Q P) : Grammar Q

theorem closed : CallClosed G₂

theorem start : G₂ (Stages.startTape 2)

theorem at_post : Under (Stages.startTape 2) post

theorem Book.width (b : Book P) (m : r∈P) : r.1.length≤8 ∧ r.2≤4

theorem Grammar.width (g : Grammar P) (m : r∈P) :
    (r.1.length≤8 ∧ r.2≤4) ∨ (P=third ∧ r=nine)

end Tape

theorem under_two : ∀ X, Under (Stages.startTape 2) X → G₂ X

theorem width_two (u : Under (Stages.startTape 2) P) (m : r∈P) :
    r.1.length≤9 ∧ r.2≤4

namespace Tape

theorem post_under : ∀ X, Under post X → Book X

theorem completion_bound (u : Under (Stages.startTape 2) P) (m : Raw.case P=.M) :
    ∃ C Q, copied P=some C ∧ M P=some Q ∧
      (Q=C ∨ Q.length=C.length+1)

end Tape

end LogicUnity.Lanes.AstraA9
```

### [TapeSplit.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeSplit.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

variable {P Q H : Pat} {r : R} {c : Clause}

theorem post_iff : Ranked (Stages.startTape 2) ↔ Ranked post

def Test (c : Clause) :=
  ∀ P r Q, Rule c P r Q → Under (Stages.startTape 2) (P++[r]) →
    Raw.case (P++[r])=.M → Ranked P → Ranked Q

theorem Rule.rank (t : Rule c P r Q) (u : Under (Stages.startTape 2) (P++[r]))
    (m : Raw.case (P++[r])=.M) : Ranked (P++[r]) ↔ Ranked Q

theorem split_all : Ranked (Stages.startTape 2) ↔ ∀ c, Test c

theorem two_iff : Ranked (Stages.startTape 2) ↔
    Test .entry ∧ Test .pair ∧ Test .root ∧ Test .node ∧ Test .cap ∧ Test .face

def LocalTest (c : Clause) :=
  ∀ P r Q, Rule c P r Q → Under post (P++[r]) → (r.1.headD 0≠0 ∨ cutLo r≠2) →
    Raw.case (P++[r])=.M → Ranked P → Ranked Q

theorem local_iff : Ranked (Stages.startTape 2) ↔ ∀ c, LocalTest c

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapeReduce.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeReduce.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

variable {P Q H : Pat} {r : R} {c : Clause} {x y z i j k : ℕ}

def Rest := ∀ c, c≠.pair → LocalTest c

theorem Rest.pay (all : Rest) (t : Rule c P r Q) (np : c≠.pair) (ne : hd r≠0)
    (lo : 2≤cutLo r) (u : Under post (P++[r])) (a : Ranked P) :
    Ranked (P++[r])

theorem Rest.window (all : Rest) (V : Pat) (x y z i j : ℕ) (t : R)
    (head : hd t=0) (lo : cutLo t=2) :
    Two.Check (Under post) (V++[w6 x y z i j]) t

theorem Rest.pair (all : Rest) : LocalTest .pair

theorem reduced : Ranked (Stages.startTape 2) ↔ Rest

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapeBO.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeBO.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

variable {P Q H X : Pat} {r : R} {c : Clause} {x y z i j k : ℕ}

inductive Covered (P : Pat) : Pat → Prop
  | bo {X : Pat} : Under AstraA.Named.bo X → Covered P X
  | floor {X : Pat} : Under Floor.F X → Covered P X
  | copies {H U : Pat} {h : ℕ} (k : ℕ) : 3<h → Under Floor.F (block H h) →
      Under H (U++[rt (U.length+1)]) → Covered P (many H h U k)
  | bare {U S D : Pat} {h b k : ℕ} (n : ℕ) : U <+: P → 3<h → U.length+1=h →
      Strong h S → h+S.length=b → Good h b D → b+D.length=k →
      Covered P (Two.image (U++S++D) (rename h b k) (Floor.bare n))

theorem Covered.rank (a : Covered P X) (v : Valid P) (s : Stable P)
    (p : Ranked P) (w : Valid X) (t : Stable X) : Ranked X

theorem Rule.covered (l : Rule c P r Q) (u : Under post (P++[r]))
    (m : Raw.case (P++[r])=.M) (a : Ranked P)
    (old : Covered P (P++[r]) ∨ Covered P Q) : Ranked Q

theorem Live.base_or_high (p : Book P) (l : Live P (.level x y z)) :
    (x=0 ∧ y=1 ∧ z=2) ∨ 3≤x

theorem Rule.high (l : Rule c P r Q) (np : c≠.pair)
    (m : Raw.case (P++[r])=.M) (ne : hd r≠0 ∨ cutLo r≠2) : 3≤hd r

def Outstanding (c : Clause) :=
  ∀ P r Q, Rule c P r Q → Under post (P++[r]) → 3≤hd r →
    Raw.case (P++[r])=.M → Ranked P →
    ¬ Covered P (P++[r]) → ¬ Covered P Q → Ranked Q

theorem outstanding_iff : Ranked (Stages.startTape 2) ↔ ∀ c, c≠.pair → Outstanding c

theorem frontier : Ranked (Stages.startTape 2) ↔ Outstanding .entry ∧
    Outstanding .root ∧ Outstanding .node ∧ Outstanding .cap ∧ Outstanding .face

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapeNames.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeNames.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

variable {P Q H : Pat} {r t : R} {c : Clause} {x y z i j k : ℕ}

def names (r : R) := r.1.take (r.1.length-(r.2+2))

def MovesName (P : Pat) (r : R) (x : ℕ) :=
  Band.moved r x ∧ ∃ t ∈ spanRows P r, x∈t.1

def Hits (P : Pat) (r : R) := ∃ t ∈ spanRows P r, names r ⊆ t.1

theorem hits_at (p : Book P) (m : t∈P) (lo : fromEnd t.1 2=cutLo r)
    (lt : cutLo r<cutHi r) (sub : names r ⊆ t.1) : Hits P r

theorem Live.hits_link (p : Book P) (l : Live P (.link x y)) (eq : cutLo r=y)
    (lt : cutLo r<cutHi r) (one : names r=[x]) : Hits P r

theorem Live.hits_level (p : Book P) (l : Live P (.level x y z)) (eq : cutLo r=z)
    (lt : cutLo r<cutHi r) (two : names r=[x,y]) : Hits P r

theorem Rule.hits (t : Rule c P r Q) (m : Raw.case (P++[r])=.M)
    (lt : cutLo r<cutHi r) : Hits P r ∧ 1≤(names r).length ∧ (names r).length≤2

theorem names_at (u : Under (Stages.startTape 2) (P++[r])) (m : Raw.case (P++[r])=.M) :
    Hits P r ∧ 1≤(names r).length ∧
      ((names r).length≤2 ∨ (P=eight ∧ r=nine ∧ names r=[0,1,2]))

theorem moves_iff (u : Under (Stages.startTape 2) (P++[r])) (m : Raw.case (P++[r])=.M)
    (x : ℕ) : MovesName P r x ↔ x∈names r

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapeWindow.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeWindow.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

variable {P Q H Z : Pat} {r : R} {c : Clause} {x y z i j k a h b : ℕ}

def Singles := ∀ c, c=.entry ∨ c=.root ∨ c=.node → LocalTest c

theorem Singles.entry (s : Singles) (p : Book P) (e : P.length+1=k)
    (l : Live P (.link h b)) (u : Under post (P++[w4 h b k])) (a : Ranked P) :
    Ranked (P++[w4 h b k])

theorem Singles.small (s : Singles) (p : Book P) (l : Live P (.link h b))
    (sm : Two.Small h b r) (pre : P <+: Z) : Two.Check (Under post) Z r

theorem Singles.base_face (s : Singles) (p : Book P) (e : P.length+1=k)
    (lo : 2<a) (ah : a<h) (l : Live P (.link h b))
    (u : Under post (P++[face 0 1 2 a h b k])) (r : Ranked P) :
    Ranked (P++[face 0 1 2 a h b k])

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapePeel.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapePeel.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

variable {P Q H Z : Pat} {r : R} {c : Clause} {x y z i j k a h b : ℕ}

theorem one_row (p : Book P) (l : Live P (.level x y z)) (hx : 3≤x) (h b k : ℕ) :
    let D := (span P z (z+1)).map (mapRow (place x y z h b k))
    D=[w4 h b k] ∨ ∃ u v w a, w<z ∧ D=[face u v w a h b k]

def Long (c : Clause) :=
  ∀ P r Q, Rule c P r Q → Under post (P++[r]) → 3≤hd r →
    Raw.case (P++[r])=.M → Ranked P → cutLo r+1<cutHi r →
    ¬ Covered P (P++[r]) → ¬ Covered P Q → Ranked Q

def Wide := Singles ∧ Long .cap ∧ Long .face

theorem Wide.double (d : Wide) (t : Rule c P r Q) (isD : c=.cap ∨ c=.face)
    (u : Under post (P++[r])) (high : 3≤hd r ∨ c=.face)
    (m : Raw.case (P++[r])=.M) (a : Ranked P) : Ranked Q

theorem last_split : Ranked (Stages.startTape 2) ↔
    Outstanding .entry ∧ Outstanding .root ∧ Outstanding .node ∧ Long .cap ∧ Long .face

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapeWitness.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeWitness.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

variable {P Q : Pat}

def twins := eight++[face 0 1 2 3 5 7 9]

def restart := eight++[w5 0 1 2 9,w4 2 9 10,w6 0 1 2 9 11,
    seven 0 1 2 9 11 12,w6 0 1 2 11 13,face 0 1 2 9 11 13 14]

def inner := restart.dropLast++[w4 11 13 14,w5 11 13 14 15,w4 14 15 16,
    w6 11 13 14 15 17,seven 11 13 14 15 17 18,w6 11 13 14 17 19]

def inside := inner++[face 11 13 14 15 17 19 20]

private theorem crop (u : Under post P) (n : ℕ)
    (e : (rawStep P 0).map (List.take n)=some Q) (b : base <+: Q) : Under post Q

theorem twins_under : Under post twins

theorem twins_live : Live twins (.level 5 7 8) ∧ Live twins (.level 5 7 9)

theorem no_push_twins (l : Two.Param.Level Two.Param.ground)
    (m : Two.Param.Level Two.Param.ground.push) (prev : m.prev=l)
    (c : l.c=8) : m.h≠5

theorem return_three : Under post (eight++[w6 0 1 2 3 9])

theorem restart_under : Under post restart

theorem inside_under : Under post inside

theorem inside_read :
    Raw.case inside=.M ∧ span inner 14 15=[w4 11 13 14] ∧
    M inside=some (inner++[w4 17 19 20]) ∧
    span inner 19 20=[w6 11 13 14 17 19] ∧
    M (inner++[w4 17 19 20])=some (inner++[w6 11 13 14 19 20])

theorem two_external (h : ℕ) : ¬ Safe h 14 (span inner 14 15)

theorem receiver :
    Two.Param.Clear 17 19 (span inner 19 20) ∧
    ¬ Two.Param.Block Two.Param.ground () 17 19 (span inner 19 20)

theorem second_gap : ¬ Two.Param.Clear 3 5 (span six 5 7)

def saved : Two.Param.Level Two.Param.ground :=
  ⟨(),11,13,14,by decide,by decide,by decide⟩

theorem pushed_receiver :
    Two.Param.Block Two.Param.ground.push saved 17 19 (span inner 19 20)

def longBase := restart++[w5 0 1 2 15,w4 2 15 16,w6 0 1 2 15 17,
    seven 0 1 2 15 17 18,w6 0 1 2 17 19,face 0 1 2 15 17 19 20]

def longFacePrefix := longBase.dropLast++Two.body 17 19 20 eight++
    [w5 17 19 20 27,w4 20 27 28,w6 17 19 20 27 29,seven 17 19 20 27 29 30,w6 17 19 20 29 31]

def longCapPrefix := eight++[w5 0 1 2 9,w4 2 9 10,w5 0 1 2 11,w6 0 1 2 11 12]++
    Two.body 11 12 13 eight++[w5 11 12 13 20,w6 11 12 13 20 21]

theorem long_face :
    let X := longFacePrefix++[face 17 19 20 27 29 31 32]
    Under post X ∧ Raw.case X=.M ∧ M X=some (longFacePrefix++Two.body 29 31 32 eight)

theorem long_cap :
    let X := longCapPrefix++[seven 11 12 13 20 21 22]
    Under post X ∧ Raw.case X=.M ∧ M X=some (longCapPrefix++Two.body 20 21 22 eight)

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapeTrees.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeTrees.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

variable {h b c i j k : ℕ} {S D T : Pat} {w : World}

inductive Tree (h b c : ℕ) : ℕ → ℕ → Pat → Prop
  | tip (i j : ℕ) : Tree h b c i j [w6 h b c i j]
  | attach {i j : ℕ} {D E : Pat} : Tree h b c i j D → Tree h b c j (j+D.length) E →
      Tree h b c i j (D++E)

theorem Tree.map (t : Tree h b c i j D) {f : ℕ → ℕ} (a : Tail j f) :
    Tree (f h) (f b) (f c) (f i) (f j) (tr f D)

theorem push_per (w : World) : Persistent w.push

theorem Tree.block (per : Persistent w) (l : Level w) (t : Tree l.h l.b l.c i j D) :
    Block w.push l i j D

def branch (h b c : ℕ) (T : Pat) := [w5 h b c (c+1)]++T

theorem tree_panel (per : Persistent w) (l : Level w)
    (t : Tree l.h l.b l.c (l.c+1) (l.c+2) T) :
    Panel w l (l.c+1) (branch l.h l.b l.c T)

theorem face_tree (x : Mark) (t : Tree h b c (c+1) (c+2) T) :
    Stem marked x h b c ([faceRow x.site x.aim h b c]++branch h b c T)

theorem tree_layer (t : Tree 5 7 8 9 10 T) :
    Layer .start [] 3 ([w5 0 1 2 3,w4 2 3 4,w6 0 1 2 3 5,seven 0 1 2 3 5 6,
      w6 0 1 2 5 7,face 0 1 2 3 5 7 8,w5 5 7 8 9]++T)

theorem tree_ranked (t : Tree 5 7 8 9 10 T) (v : Valid (eight++[w5 5 7 8 9]++T))
    (s : AstraA2.Stable (eight++[w5 5 7 8 9]++T)) :
    Ranked (eight++[w5 5 7 8 9]++T)

theorem Tree.positive (t : Tree h b c i j D) : 0<D.length

theorem Tree.append (t : Tree 5 7 8 i j D) (hi : 8< i) (ij : i<j)
    (ad : S.length+1=j) (v : Valid S) (s : AstraA2.Stable S) :
    Valid (S++D) ∧ AstraA2.Stable (S++D)

theorem all_trees (t : Tree 5 7 8 9 10 T) : Ranked (eight++[w5 5 7 8 9]++T)

def chainTwo := eight++[w5 5 7 8 9]++[w6 5 7 8 9 10,w6 5 7 8 10 11]

theorem post_ranked : Ranked post

end LogicUnity.Lanes.AstraA9.Tape
```

### [TapeRank.lean](../../../lean/LogicUnity/Lanes/AstraA9/TapeRank.lean)

```lean
namespace LogicUnity.Lanes.AstraA9.Tape

variable {P Q : Pat} {r : R} {c : Clause}

theorem Rule.child_ranked (t : Rule c P r Q) (u : Under post (P++[r]))
    (m : Raw.case (P++[r])=.M) : Ranked Q

theorem tests (c : Clause) : Outstanding c

theorem long_tests (c : Clause) : Long c

theorem two_ranked : Ranked (Stages.startTape 2)

theorem all_tests (c : Clause) : Test c

theorem under_two_ranked (u : Under (Stages.startTape 2) P) : Ranked P

end LogicUnity.Lanes.AstraA9.Tape
```
