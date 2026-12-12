# I1-wide | Moving sources in completion-free patterns

**Result.** Lean checks a conditional attaching lemma for arbitrary partial increasing renamings, an exact reduction of the clean problem, and a decidable sufficient condition for rank at arbitrary width. For a jumping limit in either six-entry shape, a further obstruction must occur through an old gap row. It also checks examples where one or both moved sources pass the lower cut. General clean I-1 remains open. I found no infinite path.

All seven Lean files are in [AstraA8](../../../lean/LogicUnity/Lanes/AstraA8/). Start with [Frontier.lean](../../../lean/LogicUnity/Lanes/AstraA8/Frontier.lean) for the reduction and [Color.lean](../../../lean/LogicUnity/Lanes/AstraA8/Color.lean) for the new ranked class.

## What the attaching lemma buys

Take a valid tape whose rows after the base are roots, limit nodes, or nonsuitable rows with head at least 3. This is `Clean` together with `Valid`. It includes three-entry rows and every even width with either allowed step. The heads condition applies to transient rows. The fixed base makes the root chain 2,1, so no insertion occurs. A successful transient copy fixes 0,1,2 and preserves the three alternatives. A limit only shifts above the base. The checks are `clean_stable`, `clean_copied`, `m_run`, `clean_blocks`, and `clean_step`.

The actual copy interval is half-open. For (a,b,c,d,n,n+1)/2, a goes to c and b goes to d, the first row **after** the copied interval. For (a,c,d,e,n,n+1)/3, a goes to e>d. In general, the cut index is length−l−2 ≤ l by StepAllowed. A moved destination has index at least l. It is at least c and strictly below the terminal address, and can be well beyond d.

Write the source of a transient for its lower cut and the source of a limit for its pointer. Roots use the harmless dummy source 2. Let H·V and K be ranked, with K at least as long as H. Map the supported context names in V strictly increasingly into K, fixing the base. Translate all internal addresses by the difference in lengths. The contexts need not be related by prefix. Assume the output is valid, clean, and in a family D closed under calls and prefixes containing the base. Define a bad pair (p,b) to mean that some valid clean one-row extension in D, of source p and head b, is unranked over a ranked prefix.

**Only the images of external (source, head) pairs occurring together in V need to be excluded from the bad pairs.** Under that hypothesis `attach` ranks K·f(V). This is an accessibility argument on H·V. It applies to raw patterns directly.

* The support restriction suffices for reflection of membership and equality of idxOf in the terminal row. An internal successful M lifts back to a successful M and the children commute exactly. The proof uses `Ren.entry` and `Ren.mirror`. Internal E commutes for every index by `Ren.blocks` and `Ren.lay`.
* An internal copy can never create a new pair of external source and head. Every moved image is internal by the cut-index inequality. If the new source is external, it stayed fixed, and its head stayed fixed too. This is the point of `act_band`, `external`, and `Mark.move`. Following all mentions instead would overestimate which exits can fire.
* The whole initial parameter list through the source is fixed by internal steps if the source stays external. Record it with length and step as `stamp`. This keeps a pair distinct from a wider row with the same head and lower cut.
* A strict prefix is available in the accessibility induction by the existing complete-prefix theorem. Thus a failing exit would be a bad extension of a ranked prefix.

## The remaining obstruction

Minimize a bad pair first by source and then by head, assigning cost 0 when head equals source. This exception handles a three-entry transient which has no earlier parameter to move. A limit uses repeated attachment over the shorter context before its source. For an M with source c, attach just its interval [c,d) to the prefix ending at n−1. Every external exit below c contradicts minimality. At c, a transported head strictly below the new source must be below the old head, and equality of head and source costs zero. The same-source case therefore also contradicts minimality.

This leaves the exact condition `LateClosure D`. A counterexample forces a failing M over a ranked prefix with a copied row t such that

1. src(t) < c < act(src(t)), and
2. (act(src(t)), act(head(t))) is itself bad in D, with the additional constraints below.

Here act is the copy renaming of the terminal. The stronger theorem `attach_exact` keeps the two failures linked by `Follow`. Write Z for the ranked prefix under the failing M, H for its part below c and V for [c,d). There is a **literal raw path** (possibly empty) from H·V to H·B·u. Here u has the same stamp, head and source as t, and the names in B·u are supported by act. H·B·u is ranked. But Z·act(B) is ranked and Z·act(B)·act(u) is unranked. Thus the next obstruction extends the **entire original prefix Z**, including the intervening gap. On the target side the proof reaches this extension from the M child by calls and prefix passages. The equivalence is `clean_iff_lateClosure`. Taking D to be all tapes gives `all_clean_iff`. For an individual failure, `failure_below` keeps both witnesses below the initial tape using prefixes and calls. Dropping to a prefix is allowed separately in that result. Its reachability claim does not presume that an unranked tape can actually call down to every prefix.

### A further restriction for moved limits

Suppose the witness t is a limit, with p = act(src(t)) > c. Its failing copy repeats the suffix Z[p,n)·act(B). The strengthened limit lemma `limit_local` requires closure only at pairs from this suffix. The proof of `gap_return` gives a disjunction.

* Some old row u in Z[p,n) has c ≤ src(u) < p and its pair (src(u),head(u)) is bad in D.
* Some supported parameter x below c has c < act(x) < p.

Indeed a failing return from act(B) below p is either at or below c, contradicting minimality by the same descent lemma, or strictly intermediate. A source internal before transport would have gone to at least n. For both six-entry shapes there is only one possible image above c for a parameter below c. Thus the **old gap is mandatory** in this limit case (`only_two`, `only_three`, `old_gap`). Here p=d for /2 and p=e for /3. It is the pair of u that must admit some bad extension. The original prefix through u is ranked.

## An unconditional class and active jumps

Give each name a Boolean color. Every source must be true. In each high-headed row, a parameter before c and its destination must agree in color. Only a move to c can be true. The base and roots just require their dummy sources. These are finite constraints. `paint_forced` proves that whenever a coloring exists, one can use exactly the sources and the parameters mapping to the cut as the true names. Lean can decide `Colored P` directly.

The color of a fresh address is the color of the original address. Every call and prefix preserves colorability. In this family a source cannot move past c, so the obstruction is impossible. This proves `colored_ranked`. The all-true coloring works for every A-R732 pattern. The new class also permits nested wide copies. In the checked example `nested`, an outer /2 copies an inner /2, sending (3,4,5,6) to (5,8,9,10). The inactive argument 4 moves to 8. The terminal limit above this example can repeat the wide rows.

For a **final** transient, the condition that active moves land at c can be dropped entirely if the copy respects the prefix colors. The new child inherits a coloring, giving `top_ranked`. In particular any copyable high-headed transient over a pair-word prefix qualifies by taking all colors true. The following controls are checked in [Controls.lean](../../../lean/LogicUnity/Lanes/AstraA8/Controls.lean).

| Control | Literal effect |
| --- | --- |
| pair_jump_ranked | (3,4,5,6,7,8)/2 sends a pair (3,4) to (5,6). |
| limit_jump_ranked | (3,5,6,7,8,9)/3 sends a limit source 3 to 7. |
| both_jump_ranked | (3,4,5,6,7,8,9,10)/4 sends a pair (3,4) to (7,8), both above c=5. The next pair call produces a limit of source 8. |
| repeated_jump_ranked | A limit at 3 above pairJump repeats the whole uncolorable block. |

`closed_attach` has no bad-pair hypothesis when all nonbase sources are internal. External names may still occur as arguments. Consequences include arbitrary sums of clean ranked blocks over the base (`base_concat`), a limit at 3 over any ranked clean prefix (`limit_three`), and copying an interval whose nonbase sources are all internal (`internal_copy`). These allow unbounded combinations of blocks containing genuine jumps.

## Failed approaches and a deletion counterexample

The literal pair coordinates rise in pairJump and bothJump. Even counting the external names in the reattached tail need not decrease. The single pair before and after the copy uses two external names. Also, ordering by the raw head alone at a tied source misses the head-equals-source case.

`deletion_obstruction` refutes the proposed nonempty-path simulation. Start with the base, roots at 3,4,5, then (3,5,6,7)/1. Append (4,6,7,8)/1 and (3,5,8,9)/1. No later row mentions 7. Removing row 7 and renumbering gives a final (3,5,7,8)/1. The thin call copies rows 5,6 and reaches length 8. The thick terminal is blocked by 4 in row 7. Row 7 is then blocked by 5 in row 6. Every strict thick descendant has length at most 7. No row-deletion projection can recover the thin child from any of them. The proof checks the entire finite transition table and uses transitive-closure induction. Both patterns are ranked by A-R732. Accessibility preservation under deletion remains open in general.

## Conjecture and next step

I still expect the clean class to be ranked. The evidence is the exact preservation of external source and head through every internal step, plus the ability to repeat arbitrary ranked clean blocks containing active jumps. Neither gives a descent for interacting active jumps.

**Next step.** Prove the analogue of the gap argument for the /2 jump from a copied pair (a,b) to (c,d). The new failure in `Follow` keeps Z. Successful copying by the new pair forces Z[d,n) to omit every name strictly between c and d. Any return through its copy is below c or at d with smaller cost than (d,c). The lower return contradicts minimality. The remaining problem is to retain this clearance through the same-source descent at d, where another wide terminal could otherwise jump again. This use of clearance is a proposal, not a checked theorem.

## Reproduction

From the repository root run

```sh
python3 -B lanes/astra/I1-wide/check.py
cd lean
lake build LogicUnity.Lanes.AstraA8.Controls
```

The Python model agreed with blp.py on 30,000 seeded calls (8,820 limits, 8,164 M, 6,864 deletion, 6,152 successor). Every tested M equaled Copied. This is bounded evidence. It uses explicit word letters and tests running indices 0,1,2 for limits. The Lean argument handles all indices. The targeted build imports all seven files and succeeded. All printed results use only propext, Classical.choice, Quot.sound or a subset. No sorry or native_decide occurs in the lane files. The build replays some existing linter warnings in dependencies.

## Exact Lean statements

The excerpts below are copied from the checked sources, with proofs omitted. Names are in LogicUnity.Lanes.AstraA8, with the subnamespaces Deletion and Controls for witnesses. R abbreviates Row × ℕ and A abbreviates Acc (StepR rawStep). The source files give the auxiliary arithmetic, list and transport lemmas.

### Attach.lean

```lean
abbrev R := Row × ℕ

abbrev A := Acc (StepR rawStep)

def hd (r : R) := r.1.headD 0

def src (r : R) := if hd r < 3 then fromEnd r.1 3 else cutLo r

def Nice (r : R) : Prop :=
  (∃ i j, r=([0,1,2,i,j],2)) ∨ (∃ p i j, 3≤p ∧ r=([0,1,2,p,i,j],3)) ∨
  (3≤hd r ∧ suitable r.1=false)

def Clean (P : Pat) : Prop := ∀ r∈P, 3≤fromEnd r.1 2 → Nice r

theorem clean_stable {P : Pat} (v : Valid P) (c : Clean P) : Stable P

def OnRows (S : ℕ→Prop) (V : Pat) := ∀ r∈V, ∀ x∈r.1, S x

structure Ren (n m : ℕ) (S : ℕ→Prop) (f : ℕ→ℕ) : Prop where
  baseLen : 2≤n
  le : n≤m
  small : ∀ x, x≤2 → S x
  fix : ∀ x, x≤2 → f x=x
  high : ∀ x, n<x → S x
  shift : ∀ x, n<x → f x=x+(m-n)
  lt : ∀ {x y}, S x → S y → x<y → f x<f y

def act (t : R) (x : ℕ) :=
  if x<cutLo t then (apEntry t.1 t.2 x).getD 0 else x+(fromEnd t.1 2-cutLo t)

def Dom (t : R) (x : ℕ) := x<cutLo t → ∃ y, apEntry t.1 t.2 x=some y

def Fits (t : R) (B : Pat) := ∀ r∈B, ∀ x∈r.1, ∃ y, apEntry t.1 t.2 x=some y

theorem m_run {Z : Pat} (v : Valid (Z++[r])) (c : Clean Z) (a : 3≤hd r)
    (b : Fits r (spanRows Z r)) :
    M (Z++[r])=some (Z++(spanRows Z r).map (mapRow (act r)))

abbrev Stamp := ℕ × ℕ × Row

def stamp (r : R) : Stamp := (r.1.length,r.2,r.1.filter (fun x=>decide (x≤src r)))

def Mark (n : ℕ) (S : ℕ→Prop) (E : ℕ→ℕ→Stamp→Prop) (V : Pat) :=
  OnRows S V ∧ ∀ t∈V, src t≤n → E (src t) (hd t) (stamp t)

structure Closed (D : Pat→Prop) : Prop where
  pre : ∀ {P Q}, D Q → P<+:Q → base<+:P → D P
  step : ∀ {P Q}, D P → StepR rawStep Q P → D Q

def Bad (D : Pat→Prop) (p b : ℕ) :=
  ∃ Z t, Valid Z ∧ Valid (Z++[t]) ∧ Clean (Z++[t]) ∧ D (Z++[t]) ∧
    A Z ∧ ¬ A (Z++[t]) ∧ src t=p ∧ hd t=b

inductive Below (P : Pat) : Pat→Prop
  | self : Below P P
  | pre {Y Z} : Below P Y → Z<+:Y → base<+:Z → Below P Z
  | step {Y Z} : Below P Y → StepR rawStep Z Y → Below P Z

def Follow (D : Pat→Prop) (H K V : Pat) (S : ℕ→Prop) (f : ℕ→ℕ) (p b : ℕ) (sig : Stamp) :=
  ∃ B t, src t=p ∧ hd t=b ∧ stamp t=sig ∧
    OnRows S (B++[t]) ∧ RawLiteralReach.Reaches (H++V) (H++B++[t]) ∧
    Valid (H++B++[t]) ∧ Clean (H++B++[t]) ∧ A (H++B++[t]) ∧
    let W := K++B.map (mapRow f)
    let q := mapRow f t
    src q=f p ∧ hd q=f b ∧ Valid W ∧ Valid (W++[q]) ∧ Clean (W++[q]) ∧ D (W++[q]) ∧
      Below (K++V.map (mapRow f)) (W++[q]) ∧ A W ∧ ¬ A (W++[q])

theorem attach_exact {D : Pat→Prop} (cl : Closed D) (F : Ren H.length K.length S f)
    (bh : base<+:H) (bk : base<+:K) (ak : A K)
    (exits : ∀ p b sig, E p b sig → ¬ Follow D H K V S f p b sig)
    (vx : Valid (H++V)) (cx : Clean (H++V)) (ax : A (H++V)) (u : Mark H.length S E V)
    (vy : Valid (K++V.map (mapRow f))) (cy : Clean (K++V.map (mapRow f)))
    (dy : D (K++V.map (mapRow f))) : A (K++V.map (mapRow f))

theorem attach {D : Pat→Prop} {E : ℕ→ℕ→Prop} (cl : Closed D) (F : Ren H.length K.length S f)
    (bh : base<+:H) (bk : base<+:K) (ak : A K)
    (exits : ∀ p b, E p b → ¬ Bad D (f p) (f b))
    (vx : Valid (H++V)) (cx : Clean (H++V)) (ax : A (H++V))
    (u : Mark H.length S (fun p b _=>E p b) V)
    (vy : Valid (K++V.map (mapRow f))) (cy : Clean (K++V.map (mapRow f)))
    (dy : D (K++V.map (mapRow f))) : A (K++V.map (mapRow f))
```

### Frontier.lean

```lean
theorem limit_local (cl : Closed D) {p i j : ℕ} (pa : 3≤p)
    (v : Valid (Z++[([0,1,2,p,i,j],3)])) (vz : Valid Z) (c : Clean Z)
    (d : D (Z++[([0,1,2,p,i,j],3)])) (a : A Z)
    (early : ∀ t∈Z.drop (p-1),src t<p→¬Bad D (src t) (hd t)) : A (Z++[([0,1,2,p,i,j],3)])

theorem m_acc (cl : Closed D) (v : Valid (Z++[r])) (vz : Valid Z) (c : Clean Z)
    (d : D (Z++[r])) (a : A Z) (h : 3≤hd r) (fit : Fits r (spanRows Z r))
    (safe : ∀ t∈spanRows Z r, src t<cutLo r →
      ¬Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r) (src t) (hd t) (stamp t)) : A (Z++[r])

def cost (p b : ℕ) := if b=p then 0 else b

def Return (D : Pat→Prop) (Z : Pat) (r : R) (p : ℕ) :=
  (∃ u∈Z.drop (p-1), cutLo r≤src u ∧ src u<p ∧ Bad D (src u) (hd u)) ∨
  (∃ x, Dom r x ∧ x<cutLo r ∧ cutLo r<act r x ∧ act r x<p)

theorem gap_return (cl : Closed D) (v : Valid (Z++[r])) (h : 3≤hd r)
    (early : ∀ q,q<cutLo r→∀ b,¬ Bad D q b)
    (small : ∀ b,cost (cutLo r) b<cost (cutLo r) (hd r)→¬ Bad D (cutLo r) b)
    {t : R} (l : src t<cutLo r)
    (jump : cutLo r<act r (src t)) (zero : hd t=0)
    (follow : Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r)
      (src t) (hd t) (stamp t)) : Return D Z r (act r (src t))

def Jump (D : Pat→Prop) (Z : Pat) (r : R) :=
  ∃ t∈spanRows Z r, src t<cutLo r ∧ cutLo r<act r (src t) ∧
      Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r) (src t) (hd t) (stamp t) ∧
      (hd t=0 → Return D Z r (act r (src t)))

def LateClosure (D : Pat→Prop) :=
  ∀ Z r, Valid Z → Valid (Z++[r]) → Clean (Z++[r]) → D (Z++[r]) →
    3≤hd r → Raw.case (Z++[r])=.M → Jump D Z r → Ranked Z → Ranked (Z++[r])

theorem clean_iff_lateClosure (cl : Closed D) :
    (∀ P, Valid P → Clean P → D P → Ranked P) ↔ LateClosure D

theorem all_clean_iff :
    (∀ P, Valid P → Clean P → Ranked P) ↔ LateClosure (fun _=>True)
```

### Gap.lean

```lean
def OnlyLate (r : R) (p : ℕ) :=
  ∀ x, Dom r x → x<cutLo r → cutLo r<act r x → act r x=p

theorem only_two (ab : a<b) (bc : b<c) (cd : c<d) (dn : d<n) :
    OnlyLate ([a,b,c,d,n,n+1],2) d

theorem only_three (ac : a<c) (cd : c<d) (de : d<e) (en : e<n) :
    OnlyLate ([a,c,d,e,n,n+1],3) e

theorem old_gap {p : ℕ} (one : OnlyLate r p) (back : Return D Z r p) :
    ∃ u∈Z.drop (p-1), cutLo r≤src u ∧ src u<p ∧ Bad D (src u) (hd u)
```

### Color.lean

```lean
abbrev Color := ℕ→Bool

def dest (r : R) (x : ℕ) := r.1.getD (r.1.idxOf x+r.2) 0

def Ink (C : Color) (r : R) :=
  C (src r)=true ∧ (3≤hd r → ∀ x∈r.1, x<cutLo r →
    C (dest r x)=C x ∧ (C x=true → dest r x=cutLo r))

def Paint (C : Color) (P : Pat) := ∀ t∈P, Ink C t

def Colored (P : Pat) := Valid P ∧ Clean P ∧ ∃ C, Paint C P

theorem colored_closed : Closed Colored

theorem colored_ranked (u : Colored P) : Ranked P

theorem top_ranked (v : Valid (Z++[r])) (vz : Valid Z) (c : Clean Z)
    (p : Paint C Z) (h : 3≤hd r) (fit : Fits r (spanRows Z r))
    (same : ∀ x, Dom r x → x<cutLo r → C (act r x)=C x) : Ranked (Z++[r])

def forced (P : Pat) (x : ℕ) : Bool :=
  decide (∃ r∈P, src r=x ∨
    (3≤hd r ∧ x∈r.1 ∧ x<cutLo r ∧ dest r x=cutLo r))

theorem paint_forced (p : Paint C P) : Paint (forced P) P
```

### Blocks.lean

```lean
theorem closed_attach {S : ℕ→Prop} {f : ℕ→ℕ} (F : Ren H.length K.length S f)
    (bh : base<+:H) (bk : base<+:K) (ak : Ranked K)
    (vx : Valid (H++V)) (cx : Clean (H++V)) (ax : Ranked (H++V)) (s : OnRows S V)
    (inside : ∀ t∈V, src t≤H.length → src t≤2)
    (vy : Valid (K++V.map (mapRow f))) (cy : Clean (K++V.map (mapRow f))) :
    Ranked (K++V.map (mapRow f))

theorem base_concat (vk : Valid K) (ck : Clean K) (ak : Ranked K)
    (v : Valid (base++V)) (c : Clean (base++V)) (a : Ranked (base++V)) :
    Valid (K++V.map (mapRow (sh 3 (K.length-2)))) ∧
    Clean (K++V.map (mapRow (sh 3 (K.length-2)))) ∧
    Ranked (K++V.map (mapRow (sh 3 (K.length-2))))

theorem limit_three {i j : ℕ} (v : Valid (Z++[([0,1,2,3,i,j],3)]))
    (vz : Valid Z) (c : Clean Z) (a : Ranked Z) : Ranked (Z++[([0,1,2,3,i,j],3)])

theorem internal_copy (v : Valid (Z++[r])) (vz : Valid Z) (c : Clean Z) (a : Ranked Z)
    (h : 3≤hd r) (fit : Fits r (spanRows Z r))
    (inside : ∀ t∈spanRows Z r, src t<cutLo r → src t≤2) : Ranked (Z++[r])

theorem clean_step {P Q : Pat} (v : Valid P) (c : Clean P) (go : StepR rawStep Q P) :
    Clean Q

theorem failure_below {P : Pat} (v : Valid P) (c : Clean P) (fail : ¬ Ranked P) :
    ∃ Z r, Below P (Z++[r]) ∧ Valid (Z++[r]) ∧ Clean (Z++[r]) ∧ 3≤hd r ∧
      Raw.case (Z++[r])=.M ∧ Ranked Z ∧ ¬Ranked (Z++[r]) ∧ Jump (Below P) Z r
```

### Deletion.lean

```lean
def prefixRows := encode [.root,.root,.root,.pair 3 5]

def thick := encode [.root,.root,.root,.pair 3 5,.pair 4 6,.pair 3 5]

def thin := encode [.root,.root,.root,.pair 3 5,.pair 3 5]

def child := encode [.root,.root,.root,.pair 3 5,.root,.pair 5 7]

theorem deletion_obstruction :
    Valid thick ∧ Valid thin ∧ Ranked thick ∧ Ranked thin ∧
    thick=prefixRows++[([4,6,7,8],1),([3,5,8,9],1)] ∧
    7∉([3,5,8,9] : Row) ∧ thin=prefixRows++[([3,5,7,8],1)] ∧
    rawStep thin 0=some child ∧
    ∀ Q, TransGen (StepR rawStep) Q thick → Q.length<child.length
```

### Controls.lean

```lean
def pairPrefix : Pat := base++[nodeRow 0 3,nodeRow 0 4,([3,4,5,6],1),nodeRow 0 6]

def pairJump : Pat := pairPrefix++[([3,4,5,6,7,8],2)]

theorem pair_jump_ranked : Ranked pairJump

theorem repeated_jump_ranked : Ranked (pairJump++[nodeRow 3 8])

def limitPrefix : Pat := base++[nodeRow 0 3,nodeRow 0 4,nodeRow 3 5,nodeRow 0 6,nodeRow 0 7]

def limitJump : Pat := limitPrefix++[([3,5,6,7,8,9],3)]

theorem limit_jump_ranked : Ranked limitJump

def nestedPrefix : Pat := base++[nodeRow 0 3,nodeRow 0 4,nodeRow 0 5,nodeRow 0 6,
  ([3,4,5,6,7,8],2),nodeRow 0 8]

def nested : Pat := nestedPrefix++[([3,4,5,8,9,10],2)]

theorem nested_ranked : Ranked (nested++[nodeRow 5 10])

def bothPrefix : Pat := pairPrefix++[nodeRow 0 7,nodeRow 7 8]

def bothJump : Pat := bothPrefix++[([3,4,5,6,7,8,9,10],4)]

theorem both_jump_ranked : Ranked bothJump
```
