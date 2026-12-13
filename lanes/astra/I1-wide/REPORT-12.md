# I1-wide, run 12

**The arbitrary-width copy and completion rules are proved.** They give the exact domain and output, including all insertions and their effects on the suffix. Lean also proves a rank theorem for every k ≥ 2 with k distinct external sources actually moved by a single transient. A different family gives arbitrarily many insertions with a six-entry caller.

**Clean Six remains open.** The persistent-world argument gives a new exact reduction to one transfer condition. Neither `Squares` nor `TwoDonors` is proved unconditionally. Their statements are unchanged. General I-1 and reachability of the new examples from p_init remain outside these results.

Import [WideMany](../../../lean/LogicUnity/Lanes/AstraA8/WideMany.lean) and [WideBurst](../../../lean/LogicUnity/Lanes/AstraA8/WideBurst.lean) for all 15 modules. Names below are in `LogicUnity.Lanes.AstraA8.Wide` or `LogicUnity.Lanes.AstraA8.Transform.History`. The [appendix](#lean-statements) copies the declarations with links to the proofs.

## Clean Six

```lean
def Fresh :=
  ∀ (Γ : List ℕ) W q, Real Γ W → Saved Γ q → Horizon Γ q →
    Six (W++[q]) → 3≤hd q → q.1.length=6 → Raw.case (W++[q])=.M →
    (∃ t∈spanRows W q, src t<cutLo q ∧ cutLo q<act q (src t) ∧
      ∀ y∈Γ, y<act q (src t)) → Ranked (W++[q])

theorem fresh_iff : LateClosure Six ↔ Fresh
theorem tests_iff : Squares ∧ TwoDonors ↔ Fresh
```

An obstruction here must **use the transferred name as a source** in the actual read. Write the high caller as [a,b,c,d,n,n+1]. At step two it reads [c,d) and must send b to d. At step three it reads [b,c) and must send a to d. In both cases d lies strictly above all saves. Merely finding d in the caller, or the transferred name among the entries of a donor, would give a weaker test. The two shapes follow from `StepAllowed` and the copy rule below.

### What the induction saves

1. A context Γ is a decreasing list of addresses. `Real [] W` requires length at least two and raw accessibility. Saving i requires the earlier world at the prefix before i and at W, and a certified block from i to the current end. `stage` recurses on the number of saves. The prefix condition forces all earlier saves below i.
2. `Moves` tests every prefix of the block at every realizing history under a strictly increasing map g fixing 0,1,2 and translating the entire internal interval. It reindexes every saved name. Accessibility is tested whenever the result is Six. This is the semantic test used here in place of A7's grammar-specific `Red`. `Clear` permits base entries, saves, internal addresses, and external mentions above all saves provided the mention is not the source of that row. An ordinary root can retain its gap endpoint 2.
3. `Block.join` proves that an initial block D followed by a block over the extra save at D's start is still a block. In the long-prefix case the transformed prefix followed by the transformed D realizes the pushed world. The second block can use that very history. Induction on Γ proves `persistent` for extensions by certified blocks. This is the extension property needed here. A7 can allow arbitrary extensions for its fixed receivers. The present receiver grows with the history. `Stem`, `Layer` and `Layer.child` specialize the construction at one and two extra saves.
4. `Real.duplicate` proves the conclusion of Squares at every saved cut. `Real.many` gives all positive counts of the translated suffix. `moving` excludes every failure at a saved source except a high non-affine call with head strictly below source. In particular limit replication and affine reads stop here.

### Why there is descent

`action` takes a ranked clean donor interval and a renaming on its support. It inducts on actual accessibility and uses the earlier `terminal` result to pass internal calls to smaller patterns. It also applies the induction hypothesis to the proper prefix preceding a terminal. Persistence certifies that prefix in the reindexed world. The remaining test `Exits` is on external sources in that history, with the original source, head and width data supplied by `Mark`. This step allows the prefix to have changed during evaluation.

`Saved` covers the caller's entries from 3 through the source. `Horizon` puts all other unsaved nonbase entries above all saves. If no source in the donor span moves to a missing target, `offer` and the source mark in `Obstruction.descend` suffice for `action`. The new failure still has Saved and Horizon. Its saved names at or above the old head, pulled back along the reindexing, occur in the old caller and are strictly above its head. In particular the old head disappears. Assign a bit to each save, highest address most significant. The strict loss dominates all gains below the old head. `Real.decrease` compares the two bit strings even when the histories and numerical addresses differ. This is descent between possible obstructions, with no assertion that every literal step decreases that number.

`Obstruction.escape` iterates until a source has an unsaved image. `Obstruction.wide` forces width six and case M. Conversely, assuming Fresh, every singleton over all earlier saves is a block, by the obstruction argument applied at every reindexing. Induction on the length of a Six history now saves every address from 3 onwards. This proves `fresh_iff`. The only use of run 11's cut-test equivalence is the final composition in `tests_iff`.

### Failed extensions and a witness

Testing only shifts of the current block loses the external name of a child when the parent moves. Quantifying over changes of the whole context fixes this. Requiring every external mention to be saved made even an unused target count as missing. The relaxed Clear above works because a mention below the saved head is still forced to be saved or in the base by `Real.exposed`.

The next idea, to push the target alone, is false. In `unsaved`, W₆ has a root at 3 and successive limit pointers 4→3, 5→4, 6→5. The caller [3,4,5,6,7,8]/3 reads row 4, taking source 3 to 6. W₆ realizes [4,3] and satisfies the premises of Fresh. It cannot realize [6,4,3] because the source 5 at row 6 is missing. It does realize [6,5,4,3], and Lean proves the rank. This refutes a proposed extension of the context. It supplies no counterexample to rank existence.

## Arbitrary width

Use one-based row addresses and zero-based entry indices. For a terminal (s,l) owned by n, set k = |s| − (l+2), b = s[k], c = s[k+1]. Well-formedness gives l in {k,k+1,k+2}. A slot may be unused.

| Entry x | Action |
| --- | --- |
| x below s[0] | Keep x |
| x = s[j] for 0 ≤ j < k | Send to s[l+j], in [b,n) |
| b ≤ x ≤ c | Send to n+x−b |
| Any other x | Undefined |

`dispatch` proves the biconditional entry rule. `copy_iff` says that for a valid snoc with at least two preceding rows the copy exists precisely when b is positive and every entry in rows [b,c) is allowed. Append those rows to the old prefix with the indicated action and the same steps. The entry c is included even though the row at c is excluded. `M_iff` applies the following schedule to this ordinary copy C.

* Process suitable rows of C, odd widths greater than three, in descending address order. At row i put L = s[l−1], H = s[l]. Starting at H follow the third entry from the end of the row at each visited address until the first address ≤ L. Drop the starting and stopping addresses and reverse the remaining list to obtain increasing T of length u. `names_sorted` justifies using reverse for the implementation's sort.
* For j from 1 through u emit a row of step l+j. Its entries are the first l entries of s, the first j names of T, the remaining entries of s except its last, and the consecutive addresses i+1 through i+j. Finish with one row of step l+u using all of T and the consecutive addresses i+1 through i+u+1 instead. These rows replace the original. At u = 0 this returns the original row.
* In the already processed suffix add u to every entry strictly greater than i. `complete_at` holds for **any** such suffix. Therefore `schedule_eq` computes every chain in the original C. `finish_copy` also proves validity and stability.

### Checks against A9

| Theorem here | Read | Slots | First internal image |
| --- | --- | --- | --- |
| entry_case, W4 | [y,k) | x→y | k |
| root_case, W5 | [y,z) | x→z | k |
| node_case, W6 | [y,z) | x→j | k |
| cap_case, W7 | [z,i) | x→i, y→i+1 | i+2 |

`M_action` specializes the general rule using A9's entry actions and replay lemmas. These give the Book conclusions, so the copy is stable. The case M premises remain. `pair_case` separately uses A9's ordinary `pair_copy` and the new `finish_snoc` with T = [z]. This gives the frame and W7, including the extra row. These proofs do not invoke A9's M conclusions.

### What a k-name world needs

* **Clear** must check the entire external support against the ordered input vector and the fixed lower region. Between the head and b only the listed inputs can be used. Keep the matching target vector, with possible equality of its first entry and b. For completion, record the predecessor reads required by each suitable row, including those that leave the block.
* **Moves** needs simultaneous renaming on this support, strictly increasing where defined, with translation from b onwards. A literal copy can compress gaps. For transport of completions the weaker `Placement` suffices given valid placements and `Routes`. The latter checks the mapped internal path in the receiving history and permits any final predecessor below or equal to the mapped lower endpoint. `names_iff` is exact for this test. `map_put`, `map_sweep`, `transport` and `M_transport` prove the resulting identities for the local insertion, whole suffix, stable-prefix placements and actual M respectively. If a path changes, use the recipient's own `put`. A proof using only the translated old faces can then miss rows.
* **World.push** needs the ordered saved sources and destinations, the start and end of each certified read, and access to their realizing prefix. Under a change of context these data travel together. For unrestricted rows it also needs the path witnesses for reusing a completion, or a proof handling the new faces when the witnesses fail. Saving a target may require intervening dependencies as in W₆. The clean implementation iterates single pushes at certified starts. Its reindexings fix the base. The general copy rule allows even a base name to move, and the transport lemmas do not require fixed base names. A general persistent rank construction for changing paths is still conjectural.

## Two unbounded families and a rank theorem

`History.wide` accepts one terminal q of arbitrary width over a realized Six history W. It requires validity, head at least 3, defined copy, simple external calls in the read interval, and saved images for the interval's external nonbase entries. Here simple means low head or head equal to source. Internal calls can be moving. The proof uses `action` and the saved-source lemma `moving`. It proves rank of the input and computes the M image, which again realizes the same context and is Six. There is no Clean assumption on q. The copied rows in this theorem require no new insertion.

`Built` gives histories without any rank hypothesis in the constructors. Start with the base, save a simple line, carry forward a qualifying copy, or group an extension ending in a qualifying caller into a single saved block under the stated support and simplicity checks. The last rule uses rank from the finer construction and `reclaim` to retain the coarser context. `Built.rank`, `Built.terminal` and `Built.square` then apply. For example, `seven` and `four_moves` check histories outside the old Colored predicate. At W₁₆ the width-ten caller reads [10,14), sends 3,4,8,9 to 10,14,15,16 and appends the corresponding four pointers. Lean checks the exact raw M equality and certification of its output.

* **k used sources.** For k ≥ 2, `history k` has length 3k+1. Following the root at 3, position i has a limit pointer to max(3,i−k). The caller `fan k` has consecutive entries from 3 through k+3 followed by the consecutive entries from 2k+3 through 3k+3, with step k. The read [k+3,2k+3) has exactly the k pointers to 3+j for 0 ≤ j < k. The first source goes to k+3. Each subsequent source goes to 2k+2+j. All k targets are distinct. `many_moves` proves the rank, actual M case, output equation and Built certificate for that output.
* **n+3 inserted rows.** For n ≥ 0 let j = n+5. Take a root at 3 and limit pointers to the immediately previous address up to j. The caller [2,3,4,j,j+1,j+2]/3 copies only the root. The copied row [0,1,j,j+1,j+2]/2 has gap (1,j). Its internal list in ascending order is 2 through j−1. Thus `unbounded` computes an actual M step with net increase n+3, and `last_width` gives final width 2n+11 and step n+5. The old root's path had no internal names. This also explains why a condition on paths is needed when transporting a sweep. The rank theorem above does not cover this low-head example.

These are uniform Lean results in general position. They do not use the exploratory bound of 116 descendants and give no claim about the set of descendants of p_init.

## Single next step

I conjecture that Fresh can be handled by splitting the **last saved suffix** at d while retaining the whole intervening part as a stem. The first lemma to try is a strengthening of `action` for an interval constructed over a real prefix. In addition to the returned block, retain a factorization at the requested interior start, with the earlier sources used by the right part saved in the left part. Test this first when an external exit has just created the fresh demand. The evidence is the successful join at already certified starts and the explicit need for 5 in `unsaved`. Arbitrary interior factorization does not follow from the current definition of Moves by taking a prefix. One must also control reindexings that separate the right part from the intervening history. The binary descent above only compares worlds with the same number of saves, so adding more saves and invoking it directly would leave a gap.

## Verification

On `work/i1-recovery-20261212` I added 15 proof modules, [Audit12.lean](Audit12.lean) and this report. No edits to other lanes, commits or pushes. I compiled the final modules individually in dependency order with the available dependency artifacts. All 15 passed without warnings. All 109 source theorem names matched the `#print axioms` output. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. No placeholders, native decisions or exploratory proof files remain among the additions. The separate audit checks the two equivalences and the ranked family outside their proof namespaces. It checks all 511 module-owned declarations, including 393 theorem declarations. There were 23 private helpers. No Python search was used.

Reproduce from the repository root with dependencies built. These commands also recheck the computational examples.

```bash
cd lean
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
d=LogicUnity/Lanes/AstraA8
for m in WideCopy WideCompletion WideCases WideTransport WideBurst \
  HistoryWorld HistorySimple HistoryAction HistoryBudget HistoryDescent \
  HistoryClosure HistoryWide HistoryBuild HistoryExamples WideMany
do
  lean -j3 -o ".lake/build/lib/lean/$d/$m.olean" "$d/$m.lean" || exit 1
done
lean -j3 ../lanes/astra/I1-wide/Audit12.lean
```

## Lean statements

In dependency order, omitting proofs and local setup. The linked files give imports and open namespaces.

### [WideCopy.lean](../../../lean/LogicUnity/Lanes/AstraA8/WideCopy.lean)

`LogicUnity.Lanes.AstraA8.Wide`

```lean
variable {P Q C D : Pat} {r : R} {i j k n x y z : ℕ}

def arity (r : R) := r.1.length - (r.2+2)

def inputs (r : R) := r.1.take (arity r)

def targets (r : R) := (r.1.drop r.2).take (arity r)

def allowed (r : R) (x : ℕ) :=
  x≤cutHi r ∧ (x<r.1.headD 0 ∨ x∈inputs r ∨ cutLo r≤x)

def send (r : R) (x : ℕ) :=
  if x<r.1.headD 0 then x else if x<cutLo r then
    (targets r).getD ((inputs r).idxOf x) 0
  else fromEnd r.1 2 + x - cutLo r

theorem lengths (u : RowAt n r) :
    (inputs r).length=arity r ∧ (targets r).length=arity r ∧
    (arity r=r.2 ∨ arity r+1=r.2 ∨ arity r+2=r.2)

theorem named (u : RowAt n r) (h : j<arity r) :
    let a := r.1.getD j 0
    let b := r.1.getD (r.2+j) 0
    r.1.headD 0≤a ∧ a<cutLo r ∧ cutLo r≤b ∧ b<n ∧
      a∈inputs r ∧ send r a=b ∧ apEntry r.1 r.2 a=some b

theorem dispatch (u : RowAt n r) :
    apEntry r.1 r.2 x=some y ↔ allowed r x ∧ y=send r x

def image (P : Pat) (r : R) := P++(spanRows P r).map (mapRow (send r))

theorem copy_iff (v : Valid (P++[r])) (size : 2≤P.length) :
    copied (P++[r])=some Q ↔
    0<cutLo r ∧ Supports (allowed r) (spanRows P r) ∧ Q=image P r
```

### [WideCompletion.lean](../../../lean/LogicUnity/Lanes/AstraA8/WideCompletion.lean)

`LogicUnity.Lanes.AstraA8.Wide`

```lean
variable {P Q C D : Pat} {r : R} {i j k n x y z : ℕ}

def names (C : Pat) (r : R) := (inserted C (gapLo r) (gapHi r)).reverse

theorem names_sorted (v : Valid C) (b : gapHi r≤C.length) :
    (inserted C (gapLo r) (gapHi r)).insertionSort (·≤·)=names C r

theorem no_names (u : RowAt i r) : compBlock r i []=[r]

theorem faces (r : R) (i : ℕ) (T : Row) :
    let face := fun j d => (r.1.take r.2 ++ T.take j ++ (r.1.drop r.2).dropLast ++
      List.range' (i+1) d,r.2+j)
    compBlock r i T = (List.range T.length).map (fun k=>face (k+1) (k+1)) ++
      [face T.length (T.length+1)]

def put (r : R) (i : ℕ) (T : Row) (D : Pat) :=
  compBlock r i T ++ D.map (mapRow (sh (i+1) T.length))

theorem complete_at (v : Valid C) (idx : k<C.length) (s : suitable C[k].1=true) (D : Pat) :
    fullcomp (C.take (k+1)++D) (k+1) =
      C.take k ++ put C[k] (k+1) (names C C[k]) D

def expand (C : Pat) : ℕ → Pat → Pat
  | 0,D => D
  | k+1,D =>
    let r := C.getD k ([],0)
    expand C k (if suitable r.1 then put r (k+1) (names C r) D else r::D)

def finish (C : Pat) := expand C C.length []

theorem schedule_eq (v : Valid C) (h : k≤C.length) (D : Pat) :
    (schedule C k).foldl (fun X j=>fullcomp X (j+1)) (C.take k++D)=expand C k D

theorem finish_copy (v : Valid P) (e : copied P=some C) :
    M P=some (finish C) ∧ Valid (finish C) ∧ Stable (finish C)

theorem M_iff (v : Valid (P++[r])) (size : 2≤P.length) :
    M (P++[r])=some Q ↔ 0<cutLo r ∧ Supports (allowed r) (spanRows P r) ∧
      Q=finish (image P r)
```

### [WideCases.lean](../../../lean/LogicUnity/Lanes/AstraA8/WideCases.lean)

`LogicUnity.Lanes.AstraA8.Wide`

```lean
variable {P Q C D : Pat} {r : R} {i j k n x y z : ℕ}

theorem expand_stable (v : Valid C) (h : k≤C.length) (a : Stable (C.take k)) (D : Pat) :
    expand C k D=C.take k++D

theorem finish_stable (v : Valid C) (a : Stable C) : finish C=C

theorem finish_snoc (v : Valid (P++[r])) (p : Stable P) (s : suitable r.1=true) :
    finish (P++[r])=P++compBlock r (P.length+1) (names (P++[r]) r)

theorem M_action {S : ℕ→Prop} {f : ℕ→ℕ}
    (v : Valid (P++[r])) (h : 2≤P.length) (c : Raw.case (P++[r])=.M)
    (a : Action r S f) (lo : cutLo r=i) (hi : cutHi r=j)
    (book : Supports S (span P i j) → Book (P++(span P i j).map (mapRow f))) :
    let Q := P++(span P i j).map (mapRow f)
    M (P++[r])=some Q ∧ Book Q

theorem entry_case (p : Book P) (l : Live P (.link x y)) (e : P.length+1=k)
    (c : Raw.case (P++[w4 x y k])=.M) :
    let Q := P++(span P y k).map (mapRow (single x y y k))
    M (P++[w4 x y k])=some Q ∧ Book Q

theorem root_case (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=k)
    (c : Raw.case (P++[w5 x y z k])=.M) :
    let Q := P++(span P y z).map (mapRow (single x y z k))
    M (P++[w5 x y z k])=some Q ∧ Book Q

theorem node_case (p : Book P) (l : Live P (.level x y z)) (lt : z<j)
    (v : Live P (.aim j)) (e : P.length+1=k) (c : Raw.case (P++[w6 x y z j k])=.M) :
    let Q := P++(span P y z).map (mapRow (single x y j k))
    M (P++[w6 x y z j k])=some Q ∧ Book Q

theorem cap_case (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i)
    (c : Raw.case (frame P x y z i++[w7 x y z i])=.M) :
    let F := frame P x y z i
    let Q := F++(span F z i).map (mapRow (double x y z i))
    M (F++[w7 x y z i])=some Q ∧ Book Q

theorem pair_case (p : Book P) (l : Live P (.level x y z)) (e : P.length+1=i) :
    M (P++[w5 x y z i]++[w4 z i (i+1)])=some (frame P x y z i++[w7 x y z i])
```

### [WideTransport.lean](../../../lean/LogicUnity/Lanes/AstraA8/WideTransport.lean)

`LogicUnity.Lanes.AstraA8.Wide`

```lean
variable {P Q C D B U V : Pat} {r : R} {i j k n x y z l : ℕ} {T : Row} {f : ℕ→ℕ}

def Path (C : Pat) (l : ℕ) : ℕ → Row → Prop
  | x,[] => predecessor C x≤l
  | x,y::ys => predecessor C x=y ∧ l<y ∧ Path C l y ys

theorem path_iff (v : Valid C) (h : l<x) (b : x≤C.length) (a : x≤n) :
    Path C l x T ↔ ((chainXs C l n x).drop 1).dropLast=T

theorem names_iff (v : Valid C) (h : gapLo r<gapHi r) (b : gapHi r≤C.length) :
    names C r=T ↔ Path C (gapLo r) (gapHi r) T.reverse

structure Placement (i : ℕ) (f : ℕ→ℕ) : Prop where
  low : ∀ x, x< i → f x<f i
  add : ∀ d, f (i+d)=f i+d

theorem Placement.after (a : Placement i f) (h : i≤j) : Placement j f

theorem Placement.bump (a : Placement i f) (k x : ℕ) :
    f (sh (i+1) k x)=sh (f i+1) k (f x)

theorem map_faces (a : Placement i f) :
    (compBlock r i T).map (mapRow f)=compBlock (mapRow f r) (f i) (T.map f)

theorem map_put (a : Placement i f) :
    (put r i T D).map (mapRow f)=put (mapRow f r) (f i) (T.map f) (D.map (mapRow f))

def place (C : Pat) (i : ℕ) (r : R) (D : Pat) :=
  if suitable r.1 then put r i (names C r) D else r::D

def sweep (C : Pat) : ℕ → Pat → Pat → Pat
  | _,[],D => D
  | i,r::B,D => place C i r (sweep C (i+1) B D)

theorem expand_block (h : U++B<+:C) (D : Pat) :
    expand C (U++B).length D=expand C U.length (sweep C (U.length+1) B D)

theorem finish_block (v : Valid (U++B)) (a : Stable U) :
    finish (U++B)=U++sweep (U++B) (U.length+1) B []

def Routes (C Q : Pat) (f : ℕ→ℕ) (B : Pat) :=
  ∀ r∈B, suitable r.1=true →
    Path Q (gapLo (mapRow f r)) (gapHi (mapRow f r)) ((names C r).map f).reverse

theorem map_sweep (v : Valid Q) (b : B.map (mapRow f) ⊆ Q)
    (a : Placement i f) (m : Routes C Q f B) :
    (sweep C i B D).map (mapRow f)=sweep Q (f i) (B.map (mapRow f)) (D.map (mapRow f))

theorem transport (v : Valid (U++B)) (w : Valid (V++B.map (mapRow f)))
    (su : Stable U) (sv : Stable V) (a : Placement (U.length+1) f)
    (e : f (U.length+1)=V.length+1) (m : Routes (U++B) (V++B.map (mapRow f)) f B) :
    finish (V++B.map (mapRow f))=V++((finish (U++B)).drop U.length).map (mapRow f)

theorem send_start (u : RowAt n r) (d : ℕ) : send r (cutLo r+d)=n+d

theorem send_place (u : RowAt n r) : Placement (cutLo r) (send r)

theorem M_transport (v : Valid (P++[r])) (size : 2≤P.length) (pos : 0<cutLo r)
    (ok : Supports (allowed r) (spanRows P r)) (su : Stable U) (sp : Stable P)
    (e : U.length+1=cutLo r) (w : Valid (U++spanRows P r))
    (m : Routes (U++spanRows P r) (image P r) (send r) (spanRows P r)) :
    M (P++[r])=some (P++((finish (U++spanRows P r)).drop U.length).map (mapRow (send r)))
```

### [WideBurst.lean](../../../lean/LogicUnity/Lanes/AstraA8/WideBurst.lean)

`LogicUnity.Lanes.AstraA8.Wide`

```lean
variable {D : Pat} {n : ℕ}

def stair : ℕ → Pat
  | 0 => base++[nodeRow 0 3]
  | n+1 => stair n++[nodeRow (n+3) (n+4)]

theorem stair_length (n) : (stair n).length=n+3

theorem stair_prefix (n) : stair 0<+:stair n

theorem stair_ok (n) : Valid (stair n) ∧ Clean (stair n)

theorem stair_path (n) (D : Pat) :
    Path (stair n++D) 1 (n+3) (List.range' 2 (n+1)).reverse

def trigger (n : ℕ) := w6 2 3 4 (n+5) (n+6)

def fresh (n : ℕ) := w5 0 1 (n+5) (n+6)

def burst (n : ℕ) := stair (n+2)++[trigger n]

theorem burst_valid (n) : Valid (burst n)

theorem burst_copy (n) : copied (burst n)=some (stair (n+2)++[fresh n])

def output (n : ℕ) := stair (n+2)++compBlock (fresh n) (n+6) (List.range' 2 (n+3))

theorem unbounded (n) :
    Valid (burst n) ∧ Raw.case (burst n)=.M ∧ M (burst n)=some (output n) ∧
      (output n).length=(burst n).length+(n+3)

theorem last_width (n) :
    ∃ P r, output n=P++[r] ∧ r.1.length=2*n+11 ∧ r.2=n+5
```

### [HistoryWorld.lean](../../../lean/LogicUnity/Lanes/AstraA8/HistoryWorld.lean)

`LogicUnity.Lanes.AstraA8.Transform.History`

```lean
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

abbrev World := List ℕ → Pat → Prop

variable {w : World} {Γ Δ : List ℕ} {f g : ℕ→ℕ}

structure Move (i : ℕ) (f : ℕ→ℕ) : Prop where
  mono : StrictMono f
  fix : ∀ x, x≤2 → f x=x
  add : ∀ d, f (i+d)=f i+d

theorem Move.comp (a : Move i f) (b : Move (f i) g) : Move i (g ∘ f)

theorem Move.after (a : Move i f) (le : i≤j) : Move j f

theorem Move.shift (hi : 3≤ i) (d) : Move i (sh i d)

theorem Move.total (a : Move i f) (lo : 3≤j) (ij : i≤j) :
    Ren (j-1) (f j-1) (fun _=>True) f

def Tight (Γ : List ℕ) (i : ℕ) (D : Pat) :=
  OnRows (fun x=>x≤2 ∨ x∈Γ ∨ i≤x) D

def Clear (Γ : List ℕ) (i : ℕ) (D : Pat) :=
  ∀ t∈D, ∀ x∈t.1, x≤2 ∨ x∈Γ ∨ i≤x ∨ ((∀ k∈Γ,k<x) ∧ x≠src t)

theorem Clear.pre (u : Clear Γ i D) (m : B<+:D) : Clear Γ i B

theorem Clear.map (u : Clear Γ i D) (a : Move i f) :
    Clear (Γ.map f) (f i) (D.map (mapRow f))

def Moves (w : World) (Γ : List ℕ) (i : ℕ) (D : Pat) :=
  Clear Γ i D ∧ ∀ B, B<+:D → ∀ f, Move i f → ∀ K, K.length+1=f i → w (Γ.map f) K →
    Six (K++B.map (mapRow f)) → A (K++B.map (mapRow f))

def push (w : World) (i : ℕ) (Γ : List ℕ) (K : Pat) :=
  w Γ K ∧ 3≤ i ∧ i≤K.length ∧ w Γ (K.take (i-1)) ∧ Moves w Γ i (K.drop (i-1))

def stage : ℕ → World
  | 0 => fun _ K=>2≤K.length ∧ A K
  | n+1 => fun Γ K=>push (stage n) (Γ.headD 0) Γ.tail K

def Real (Γ : List ℕ) := stage Γ.length Γ

abbrev Block := Moves Real

abbrev Stem (Γ : List ℕ) (i : ℕ) := Block (i::Γ)

abbrev Layer (Γ : List ℕ) (i j : ℕ) := Stem (i::Γ) j

theorem pushed : Real (i::Γ) K ↔ push Real i Γ K

theorem Moves.get (y : Moves w Γ i D) (h : K.length+1=i) (u : w Γ K) (s : Six (K++D)) :
    A (K++D)

theorem Moves.pre (y : Moves w Γ i D) (m : B<+:D) : Moves w Γ i B

theorem Moves.map (y : Moves w Γ i D) (a : Move i f) :
    Moves w (Γ.map f) (f i) (D.map (mapRow f))

theorem Real.base (u : Real Γ K) : 2≤K.length ∧ A K

def Persistent (n : ℕ) :=
  ∀ (Γ : List ℕ), Γ.length=n → ∀ K E, Real Γ K → Block Γ (K.length+1) E →
    Six (K++E) → Real Γ (K++E)

theorem Block.join (per : Persistent Γ.length) (y : Block Γ i D) (nz : 0<D.length)
    (z : Stem Γ i j S) (eq : i+D.length=j) : Block Γ i (D++S)

theorem persistent (n) : Persistent n

theorem Real.extend (u : Real Γ K) (y : Block Γ (K.length+1) D) (s : Six (K++D)) :
    Real Γ (K++D)

theorem Layer.child (x : Layer Γ a b i D) (nz : 0<D.length)
    (y : Block (i::b::a::Γ) j S) (eq : i+D.length=j) :
    Layer Γ a b i (D++S)

theorem Real.tail (u : Real (i::Γ) K) : Real Γ K

theorem Real.cons (u : Real Γ K) (lo : 2≤K.length) (y : Block Γ (K.length+1) D)
    (nz : 0<D.length) (s : Six (K++D)) : Real ((K.length+1)::Γ) (K++D)
```

### [HistorySimple.lean](../../../lean/LogicUnity/Lanes/AstraA8/HistorySimple.lean)

`LogicUnity.Lanes.AstraA8.Transform.History`

```lean
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

variable {Γ : List ℕ}

theorem Real.split (u : Real Γ K) (m : p∈Γ) :
    ∃ Δ, Real Δ K ∧ 3≤p ∧ p≤K.length ∧ (∀ x∈Δ,x<p) ∧ Block Δ p (K.drop (p-1))

theorem Real.slide (u : Real Γ K) (low : 3≤p) (old : ∀ x∈Γ,x<p)
    (b : Block Γ p D) (len : K.length+1=p+d) (s : Six (placed K p d D)) :
    Real Γ (placed K p d D)

theorem Real.many (u : Real Γ (H++D)) (low : 3≤H.length+1)
    (old : ∀ x∈Γ,x<H.length+1) (b : Block Γ (H.length+1) D)
    (pos : 1≤n) (s : Six (Blocks H D n)) : Real Γ (Blocks H D n)

theorem Real.duplicate (u : Real Γ W) (m : H.length+1∈Γ) (s : Six W) (w : W=H++D) :
    Ranked (W++D.map (mapRow (sh (H.length+1) D.length)))

theorem moving (u : Real Γ W) (m : src q∈Γ) (f : Failure W q) :
    3≤hd q ∧ hd q<src q ∧ ¬Affine (W++[q])
```

### [HistoryAction.lean](../../../lean/LogicUnity/Lanes/AstraA8/HistoryAction.lean)

`LogicUnity.Lanes.AstraA8.Transform.History`

```lean
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

variable {Γ : List ℕ} {f g : ℕ→ℕ} {L : ℕ→Prop} {m : ℕ}

theorem Move.ren (a : Move (n+1) g) (e : m+1=g (n+1))
    (b : Ren i n L f) : Ren i m L (g ∘ f)

def Offered (Γ : List ℕ) (i : ℕ) (L : ℕ→Prop) (f : ℕ→ℕ) :=
  ∀ x, L x → x≤ i → f x≤2 ∨ f x∈Γ

def Admitted (Γ : List ℕ) (i : ℕ) (L : ℕ→Prop) (f : ℕ→ℕ) :=
  ∀ x, L x → x≤ i → f x≤2 ∨ f x∈Γ ∨ (∀ k∈Γ,k<f x)

def Exits (E : ℕ→ℕ→Stamp→Prop) (Γ : List ℕ) (j i : ℕ) (L : ℕ→Prop) (f : ℕ→ℕ) :=
  ∀ g, Move (j+1) g → ∀ W r, Real (Γ.map g) W → Failure W r →
    src r≤g (j+1)-1 →
    (∀ y∈r.1, y<g (j+1) → ∃ x, L x ∧ x≤ i ∧ g (f x)=y) →
    (∃ p b σ, E p b σ ∧ src r=g (f p) ∧ hd r=g (f b) ∧ r.1.length=σ.1) → False

theorem old_names (a : Ren i n L f) (s : OnRows L D) :
    ∀ r∈D.map (mapRow f), ∀ y∈r.1, y≤n → ∃ x, L x ∧ x≤ i ∧ f x=y

theorem action {E : ℕ→ℕ→Stamp→Prop} (F : Ren H.length n L f) (bh : base<+:H)
    (v : Valid (H++D)) (c : Clean (H++D)) (a : A (H++D))
    (s : Mark H.length L E D) (off : Admitted Γ H.length L f)
    (safe : ∀ p b σ, E p b σ → L p → p≤H.length → f p≤2 ∨ f p∈Γ)
    (stop : Exits E Γ n H.length L f) : Block Γ (n+1) (D.map (mapRow f))
```

### [HistoryBudget.lean](../../../lean/LogicUnity/Lanes/AstraA8/HistoryBudget.lean)

`LogicUnity.Lanes.AstraA8.Transform.History`

```lean
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

variable {x : ℕ} {Γ : List ℕ} {g : ℕ→ℕ}

def weight : List ℕ → R → ℕ
  | [],_ => 0
  | x::xs,r => (if x∈r.1 then 2^xs.length else 0)+weight xs r

theorem weight_lt (Γ : List ℕ) (r : R) : weight Γ r<2^Γ.length

theorem Real.bound (u : Real Γ W) (m : x∈Γ) : 3≤x ∧ x≤W.length

theorem Real.exposed (u : Real Γ W) (m : p∈Γ) (b : k∈Γ) (lt : k<p)
    (mt : t∈W.drop (p-1)) (mx : x∈t.1) (lo : x<k) : x≤2 ∨ x∈Γ

theorem Real.decrease (u : Real Γ W) (m : hd q∈Γ) (mem : hd q∈q.1)
    (lower : ∀ x∈Γ, g x∈r.1 → hd q≤x → hd q<x ∧ x∈q.1) :
    weight (Γ.map g) r<weight Γ q

def Saved (Γ : List ℕ) (q : R) :=
  ∀ x∈q.1, 3≤x → x≤src q → x∈Γ

def Missing (Γ : List ℕ) (W : Pat) (q : R) :=
  ∃ t∈spanRows W q, src t<cutLo q ∧ cutLo q<act q (src t) ∧ act q (src t)∉Γ

def available (W : Pat) (q : R) (x : ℕ) :=
  Dom q x ∧ (x≤2 ∨ (∃ t∈spanRows W q, x∈t.1) ∨ cutLo q≤x)

def Horizon (Γ : List ℕ) (q : R) :=
  ∀ y∈q.1, 3≤y → y∉Γ → ∀ x∈Γ,x<y

theorem offer (u : Real Γ W) (m : cutLo q∈Γ) (row : RowAt n q)
    (h : 3≤hd q) (b : hd q∈Γ) (lt : hd q<cutLo q) (z : Horizon Γ q) :
    Admitted Γ (W.take (cutLo q-1)).length (available W q) (act q)
```

### [HistoryDescent.lean](../../../lean/LogicUnity/Lanes/AstraA8/HistoryDescent.lean)

`LogicUnity.Lanes.AstraA8.Transform.History`

```lean
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

variable {Γ : List ℕ}

def Obstruction (Γ : List ℕ) (W : Pat) (q : R) :=
  Real Γ W ∧ Saved Γ q ∧ Failure W q

theorem Obstruction.moving (o : Obstruction Γ W q) :
    3≤hd q ∧ hd q<src q ∧ ¬Affine (W++[q])

theorem Obstruction.descend (o : Obstruction Γ W q) (z : Horizon Γ q) (no : ¬Missing Γ W q) :
    ∃ Δ Z r, Obstruction Δ Z r ∧ Horizon Δ r ∧ weight Δ r<weight Γ q

theorem Obstruction.escape (o : Obstruction Γ W q) (hz : Horizon Γ q) :
    ∃ Δ Z r, Obstruction Δ Z r ∧ Horizon Δ r ∧ Missing Δ Z r

theorem Obstruction.wide (o : Obstruction Γ W q) (m : Missing Γ W q) :
    q.1.length=6 ∧ Raw.case (W++[q])=.M
```

### [HistoryClosure.lean](../../../lean/LogicUnity/Lanes/AstraA8/HistoryClosure.lean)

`LogicUnity.Lanes.AstraA8.Transform.History`

```lean
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

variable {Γ : List ℕ}

def Fresh :=
  ∀ (Γ : List ℕ) W q, Real Γ W → Saved Γ q → Horizon Γ q →
    Six (W++[q]) → 3≤hd q → q.1.length=6 → Raw.case (W++[q])=.M →
    (∃ t∈spanRows W q, src t<cutLo q ∧ cutLo q<act q (src t) ∧
      ∀ y∈Γ, y<act q (src t)) → Ranked (W++[q])

theorem obstruction_free (a : Fresh) (o : Obstruction Γ W q) (hz : Horizon Γ q) : False

def dense (n : ℕ) := ((List.range (n+1)).filter (fun x=>decide (3≤x))).reverse

theorem dense_mem {x : ℕ} : x∈dense n ↔ 3≤x ∧ x≤n

theorem dense_succ (l : 2≤n) : dense (n+1)=(n+1)::dense n

theorem singleton (a : Fresh) :
    Block (dense n) (n+1) [q]

theorem dense_real (a : Fresh) (s : Six P) : Real (dense P.length) P

theorem fresh_iff : LateClosure Six ↔ Fresh

theorem tests_iff : Squares ∧ TwoDonors ↔ Fresh
```

### [HistoryWide.lean](../../../lean/LogicUnity/Lanes/AstraA8/HistoryWide.lean)

`LogicUnity.Lanes.AstraA8.Transform.History`

```lean
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

variable {Γ : List ℕ} {f : ℕ→ℕ} {L : ℕ→Prop}

def Simple (n : ℕ) (D : Pat) :=
  ∀ t∈D, src t≤n → hd t<3 ∨ hd t=src t

theorem simple_action (F : Ren H.length n L f) (bh : base<+:H)
    (v : Valid (H++D)) (c : Clean (H++D)) (a : A (H++D))
    (s : OnRows L D) (off : Offered Γ H.length L f) (z : Simple H.length D) :
    Block Γ (n+1) (D.map (mapRow f))

theorem wide (u : Real Γ W) (s : Six W) (v : Valid (W++[q]))
    (h : 3≤hd q) (fit : Fits q (spanRows W q))
    (z : Simple (cutLo q-1) (spanRows W q))
    (targets : ∀ t∈spanRows W q, ∀ x∈t.1, 3≤x → x<cutLo q → act q x∈Γ) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    Ranked (W++[q]) ∧ M (W++[q])=some Y ∧ Six Y ∧ Real Γ Y
```

### [HistoryBuild.lean](../../../lean/LogicUnity/Lanes/AstraA8/HistoryBuild.lean)

`LogicUnity.Lanes.AstraA8.Transform.History`

```lean
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

variable {Γ Δ : List ℕ}

theorem simple_row (easy : hd q<3 ∨ hd q=src q) (cl : Clear Γ i [q]) (l : 3≤ i) :
    Block Γ i [q]

theorem reclaim (u : Real Γ H) (s : Six (H++D)) (r : Ranked (H++D))
    (z : Simple H.length D) (cl : Tight Γ (H.length+1) D) (nz : 0<D.length) :
    Real ((H.length+1)::Γ) (H++D)

def Ready (Γ : List ℕ) (W : Pat) (q : R) :=
  Valid (W++[q]) ∧ 3≤hd q ∧ Fits q (spanRows W q) ∧ Simple (cutLo q-1) (spanRows W q) ∧
    ∀ t∈spanRows W q, ∀ x∈t.1, 3≤x → x<cutLo q → act q x∈Γ

inductive Built : List ℕ → Pat → Prop
  | start : Built [] base
  | line {Γ : List ℕ} {W : Pat} {q : R} : Built Γ W → Six (W++[q]) → Clear Γ (W.length+1) [q] →
      (hd q<3 ∨ hd q=src q) → Built ((W.length+1)::Γ) (W++[q])
  | copy {Γ : List ℕ} {W : Pat} {q : R} : Built Γ W → Ready Γ W q →
      Built Γ (W++(spanRows W q).map (mapRow (act q)))
  | packet {Γ Δ : List ℕ} {H D : Pat} {q : R} : Built Γ H → Built Δ (H++D) → Ready Δ (H++D) q →
      Six (H++(D++[q])) → Simple H.length (D++[q]) → Tight Γ (H.length+1) (D++[q]) →
      Built ((H.length+1)::Γ) (H++(D++[q]))

theorem Built.real (b : Built Γ W) : Real Γ W ∧ Six W

theorem Built.rank (b : Built Γ W) : Ranked W

theorem Built.terminal (b : Built Γ W) (a : Ready Γ W q) : Ranked (W++[q])

theorem Built.square (b : Built Γ (H++D)) (m : H.length+1∈Γ) :
    Ranked (H++D++D.map (mapRow (sh (H.length+1) D.length)))
```

### [HistoryExamples.lean](../../../lean/LogicUnity/Lanes/AstraA8/HistoryExamples.lean)

`LogicUnity.Lanes.AstraA8.Transform.History`

```lean
def H₃ := base++[nodeRow 0 3]

def piece := [nodeRow 3 4,nodeRow 4 5,nodeRow 5 6]

def W₆ := H₃++piece

def call : R := ([3,4,5,6,7,8],3)

def X₇ := H₃++(piece++[call])

theorem three : Built [3] H₃

theorem six : Built [6,5,4,3] W₆

theorem ready : Ready [6,5,4,3] W₆ call

theorem seven : Built [4,3] X₇ ∧ ¬Colored X₇

theorem unsaved :
    Real [4,3] W₆ ∧ Saved [4,3] call ∧ Horizon [4,3] call ∧ Missing [4,3] W₆ call ∧
    Raw.case (W₆++[call])=.M ∧ ¬Real [6,4,3] W₆ ∧ Real [6,5,4,3] W₆ ∧ Ranked (W₆++[call])

def W₁₆ := X₇++[nodeRow 0 8,nodeRow 0 9,nodeRow 3 10,nodeRow 4 11,nodeRow 8 12,
  nodeRow 9 13,nodeRow 0 14,nodeRow 0 15,nodeRow 0 16]

def names₁₆ := [16,15,14,13,12,11,10,9,8,4,3]

def ten : R := ([3,4,8,9,10,14,15,16,17,18],4)

theorem sixteen : Built names₁₆ W₁₆

theorem four_moves :
    ¬Colored W₁₆ ∧ Raw.case (W₁₆++[ten])=.M ∧ Ranked (W₁₆++[ten]) ∧
    M (W₁₆++[ten])=some (W₁₆++[nodeRow 10 17,nodeRow 14 18,nodeRow 15 19,nodeRow 16 20]) ∧
    Built names₁₆ (W₁₆++[nodeRow 10 17,nodeRow 14 18,nodeRow 15 19,nodeRow 16 20])
```

### [WideMany.lean](../../../lean/LogicUnity/Lanes/AstraA8/WideMany.lean)

`LogicUnity.Lanes.AstraA8.Wide`

```lean
variable {P : Pat} {r : R} {i j k n : ℕ}

def spread (k : ℕ) : ℕ → Pat
  | 0 => H₃
  | n+1 => spread k n++[nodeRow (max 3 (n+4-k)) (n+4)]

def history (k : ℕ) := spread k (3*k-2)

def fan (k : ℕ) : R := (List.range' 3 (k+1)++List.range' (2*k+3) (k+1),k)

theorem spread_len (k n) : (spread k n).length=n+3

theorem spread_built (h : 2≤k) (n) : Built (dense (n+3)) (spread k n)

theorem spread_get (h : 4≤ i) (b : i≤n+3) :
    (spread k n).getD (i-1) ([],0)=nodeRow (max 3 (i-k)) i

theorem fan_len (k) : (fan k).1.length=2*k+2

theorem fan_first (a : j≤k) : (fan k).1.getD j 0=3+j

theorem fan_last (a : j≤k) : (fan k).1.getD (k+1+j) 0=2*k+3+j

theorem fan_cuts (k) : cutLo (fan k)=k+3 ∧ cutHi (fan k)=2*k+3 ∧ hd (fan k)=3

theorem fan_valid (h : 2≤k) : Valid (history k++[fan k])

theorem fan_span (h : 2≤k) :
    r∈spanRows (history k) (fan k) ↔ ∃ j<k,r=nodeRow (3+j) (k+3+j)

theorem fan_action (h : 2≤k) (m : j<k) :
    apEntry (fan k).1 (fan k).2 (3+j)=some (if j=0 then k+3 else 2*k+2+j)

theorem fan_ready (h : 2≤k) :
    Ready (dense (3*k-2+3)) (history k) (fan k)

theorem many_moves (h : 2≤k) :
    let P := history k
    let q := fan k
    let Y := P++(spanRows P q).map (mapRow (act q))
    Ranked (P++[q]) ∧ Raw.case (P++[q])=.M ∧ M (P++[q])=some Y ∧
    Built (dense (3*k-2+3)) Y ∧ q.1.length=2*k+2 ∧
      ∀ j<k, ∃ t∈spanRows P q, src t=3+j ∧ act q (src t)=(if j=0 then k+3 else 2*k+2+j)
```
