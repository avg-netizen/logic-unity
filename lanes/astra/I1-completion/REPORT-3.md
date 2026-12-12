# I1-completion, third run

**Rank existence for p_BO, F and k = 2 remains open.** I proved an
exact reduction for k = 2, including arbitrarily many changes of
the active prefix after the first limit. The remaining statement is
`Frames.FourTest`. The two smallest positive choices at its boundary
already leave the class handled by the induction. This is a uniform
obstruction to reusing that induction, with a Lean proof.

## The remaining statement

Use one-based addresses. Suppress the owner and successor. Write L(p)
for (0,1,2,p)/3 and B(d,a) for (0,1,2,3,d,a)/4. For every history V
generated below with active parameters d,a, empty word and **two**
copies, prove rank existence for V followed by

| Address | Row |
| --- | --- |
| a | L(d) |
| a+1 | B(d,a) |
| a+2 | L(a) |
| a+3 | L(a+2) |

This is the entire remaining hypothesis. No rank for V is assumed.
The generator is the inductive relation `Down` in
[Iterate](../../../lean/LogicUnity/Lanes/AstraA7/Iterate.lean).
`Seen` takes its reflexive transitive closure from one fixed state.
It has no raw reachability, validity or rank oracle in its definition.
In [Boundary](../../../lean/LogicUnity/Lanes/AstraA7/Boundary.lean) I prove

```lean
def FourTest : Prop := ∀ V d a, Seen ⟨V,d,a,[],1⟩ → Ranked (endFour V d a)

theorem four_iff : Ranked (Stages.startTape 2) ↔ FourTest
```

By `Floor.bo_necessary 2 le_rfl` this suffices for p_BO, hence also F
by `Floor.floor_bo`. I do not know a converse from p_BO to k = 2.
The claim is only about existence of literal raw ranks.

## The continuation test and the three operators

A test D gives an admissible environment i and a continuation D.input i.
The operator T can read the environment, including the continuation,
old prefix and chosen indices. Its candidate is

```lean
def Red {ι : Type} (D : Tests ι) (T : ι → Pat) :=
  ∀ i, D.useAt i → Ranked (D.input i) → Ranked (T i)
```

Thus a rank is demanded uniformly over the ranked inputs in the test.
All the following closure rules are equivalences. They allow expansion
or contraction of a call **at the terminal position**. Substitution below
an arbitrary unprocessed suffix is not justified by these rules.

* `red_packet` attaches the ordinary images B by
  `Packets.attach (Packets.plan Z t) Z.length B`. The plan is read anew
  in Z. For an old suitable gap whose high end moves, `Band.copy_schedule`
  computes the entire new insertion list in Z. The other lists are empty.
  `Packets.M_attach` proves the rendering, including address shifts.
* `red_pair` starts with the translated five (u,v,b) at c followed by
  pair (b,c). It retains the five and appends the two faces of (u,v,c)
  with insertion [b], by `Stages.reattach`. This applies to (5,7,8) at 9
  followed by (8,9), and also to the example (7,8,9) at 12 from run 2.
* `red_face` handles a singleton inert image, independently of the
  surrounding packet's size. At `Return.single_even 0` the source is
  row 8 alone and the image is B(9,10). The rest of its old packet is
  unavailable to that read.

`red_path` and `red_limit` lift deterministic M segments and the family of
**all** positive E choices. `Frames.trace` proves closure from the given
start to limit2, then to those children, with the first positive child
identified explicitly. That child ends in two copies of (5,7,8,9)/3
over the five at 9. Its relative word is root, ptr 3, ptr 3.
Forward closure at just one positive index has no converse here.
`red_frames` proves the general rule for a family of frame transformations
over any tests D. Replace each test by all terminal frame histories
reachable from its output state, keeping the same ranked input. Passing
all these new tests is equivalent to passing the original ones.

## Where clean attachment applies

The first proof, `Resumption.fold` in Shadow, supplies an intermediate test.
Pad the base with six roots. Start above them with root 9, pointer to 9,
pointer to 10. Until the terminal is a root, use only literal pointer
expansions. Interpret 0,1,2 as 5,7,8 and leave all higher names fixed,
putting this word above rows 1–8 of limit2. Its terminal reads row 7
alone, producing a literal L(8) for a root or L(p) for a pointer.
The initial pointer to 10 therefore gives limit2. For p above 8 the
interpretation commutes with E. Induct on accessibility of this clean
continuation. At the first terminal root remove it and call what remains
W. To open at 8 one needs dyadic copies of B(5,7) and interpreted W.

The **input** to this remaining test consists of exactly as many copies
of root 8 and W over the base and five roots. `clean_tower` ranks them
uniformly. It uses `clean_iter` and `AstraA8.closed_attach`, which applies
`AstraA8.attach` and hence `attach_exact` with only base exits. The
shift fixes 0,1,2. W's pointer sources are at least 9. In particular
the clean rank premise of `Red trials attach8` is discharged for every
test. `k2_iff` proves its exactness. The frame proof below continues
through this change of interpretation.

**Failed hypotheses on the actual tape.** In `attach` the arguments
`cx : Clean (H++V)` and `cy : Clean (K++V.map (mapRow f))` concern the
entire input tapes. In the first k = 2 pair copy V itself contains a
head-2 pair. Redirecting 2 to 3 also violates `Ren.fix`. Its ordinary
image of the root is (0,1,3)/2, neither a root nor a nice high row.
At the next completion the pair (3,5) can fix the base, but the old
odd seven is not Nice. For (8,9) the high head is fine and the
translated five itself violates Nice because it is suitable. The
ordinary image has gap (7,9), predecessor(9)=8 and insertion [8].
So the clean proof's equality `m_run` with the ordinary mapped block
would even have the wrong length. These failures precede the question
of closing external exits. A dry call alone also does not imply Clean.
`Five.scheduled`, the other lane's corollary of `Band.copy_schedule`,
handles dry copies over the actual nonclean histories in the frame proof.

## Iterated accessibility over frames

A state (U,a,b,w,k) has U of length b−1, 3<a<b, then L(a) at b, then
k+1 consecutive cells. A cell at c begins with B(a,b). Each letter of
the same relative pointer word w contributes one row. Root contributes
(a,b,c)/2 and pointer p contributes (a,b,c,c+p−2)/3. The first
letter has relative address 3. Thus a pointer names the address of a
letter in its own cell. Initially U is the first six rows of limit2,
a=5, b=7, w is root, ptr 3, ptr 4 and k=0. This tape makes one M to
limit2 and so is rank equivalent to the original start.

The following rules generate every history required by the test.

1. If w ends in a letter l and k>0, take the last cell start c. Set
   y=c for a root and y=c+p−2 for ptr p. Let n be the terminal address.
   Retain the whole tape except its terminal as U', switch to a'=y,
   b'=n, keep w and decrease k by one. This is one actual M. It copies
   [b,c), sending a to y and b to n. That interval is L(a) followed by
   exactly k complete cells. Every suitable upper gap end in it is
   at least b. There is no insertion. This proves `jump` also when
   the target lies strictly past c.
2. With k=0 and w nonempty the same copy gives just L(y). For a
   root, E at m+1 repeats the cell without the root 2^(m+1) times,
   keeping U,a,b. For a pointer p, delete the pointer and repeat
   the suffix from relative p that many times, shifting its internal
   pointers and leaving the number of cells at one. These are `land`,
   `pop` and `point`. The word action in the first case is a root pop
   even though the resulting number of cells is unbounded.
3. With w empty, B(a,b) reads row 2, giving the pair (a,b). This
   copies from b with a redirected to b. If k>0 let n be the old
   terminal address. Retain everything below n, switch to a'=b,
   b'=n and decrease k by one. With k=0 the two moves instead
   produce U, L(a), L(b). This is `close` and `finish`.

The first induction is on `Acc RawPairWords.StepR w`. At each such
continuation a second induction allows all remaining copies over
**arbitrary changed histories**. It gives `Acc Down` by `accessible`.
This proves accessibility of the transformations up to their exits.
`forward` and `backward` reflect actual rank through the rules. The
combination gives `residual`, then `four_iff`. For the latter, the last
step into empty w and k=0 must be the empty-word rule with k=1.
A root always creates at least two copies and a legal pointer expansion
keeps at least one letter. This forces the four rows displayed above.

## Why the argument stops there

Let C(d,a) = L(d), B(d,a), L(a) starting at a. From V, C(d,a), L(a+2)
the two choices E(1), E(1) give exactly

    V, C(d,a), L(a)
    V, C(d,a), C(d,a+3)

by `return_copy`. The second E goes below the active cell and revives a
previous limit together with a face. In the last triple the pointer
targets a+3, **below** the face at a+4. In a pending frame limit after
a bare face it would target at least that face. A nonempty word would
have a five or six immediately before the limit. An unexpanded frame
does not end in a limit, and the old two-limit boundary cannot have
a face in the penultimate slot. `outside` proves all three exclusions
for arbitrary V,d,a. This refutes immediate closure of those shapes,
without ruling out a longer simulation or a richer candidate.

**Next step.** Give a saved frame an argument consisting of a ranked
word of L and B rows which may point to its leading L. B contracts to
a pair when exposed, so ordinary pair words are a candidate control
until an external source returns into the saved history. The new rule
must admit two successive copies of C sharing d. I conjecture that
such a return can be closed by induction on accessibility of the
saved frame transformations with this extra argument. The existing
induction does not prove that conjecture.

## Bounded tests and verification

Run from the repository root with assertions enabled.

```sh
python3 -B lanes/astra/I1-completion/check3.py
```

The program compares the generator to literal blp.py calls. It checks
the initial packet insertions, singleton face and E(1), then the 64
binary choices of the first six positive indices (1 or 2) and 64 seeded
samples (742) of 22 choices from 1,2,3, continuing at 1. With a size cap
of 550, 100 schedules reached the test and 28 hit the cap. There were
83 distinct boundaries. The program verified the four-row ending and
both E(1) return equations on each one. All transitions agreed, including 972
jumps ending in roots and 494 ending in pointers. The all-ones example
has d=24, a=25 and ends at address 28. From each distinct boundary the
program tried four index schedules for 40 raw calls with a size cap
of 1000. Of 332 probes, 331 reached the depth cap and one the size cap.
No M in these post-boundary probes inserted a name. No probe settled
a boundary. These are bounded consistency tests, with no inference of
rank or universal absence of completion beyond the proved rules.

```sh
cd lean
lake build LogicUnity.Lanes.AstraA7.Closure
```

The target built successfully, including all eight new modules.
All 54 public theorem checks use only standard axioms. 45 use
propext, Classical.choice and Quot.sound, three use propext alone,
three use propext and Quot.sound, and three use none. No sorry or
native_decide occurs in these files. The import of FiveFrontier brings
in the other lane's transitive short-word imports. No proof here uses
the duplicate short-word ranking theorem.

## Exact Lean statements

Public headers below omit proof terms. The first two files use
`LogicUnity.Lanes.AstraA7.Resumption`, the others its subnamespace
`Frames`. Links include the definitions and private helpers.

### [Candidate.lean](../../../lean/LogicUnity/Lanes/AstraA7/Candidate.lean)

```lean
theorem red_move (h : ∀ i, D.useAt i → case (T i)=.M ∧ M (T i)=some (U i)) :
    Red D T ↔ Red D U

theorem red_packet {Z B : ι → Pat} {t : ι → R}
    (h : ∀ i, D.useAt i → Valid (Z i++[t i]) ∧ Stable (Z i) ∧
      case (Z i++[t i])=.M ∧ copied (Z i++[t i])=some (Z i++B i)) :
    Red D (fun i=>Z i++[t i]) ↔ Red D (fun i=>packet (Z i) (t i) (B i))

theorem red_face {Z : ι → Pat} {t w : ι → R}
    (h : ∀ i, D.useAt i → Valid (Z i++[t i]) ∧ Stable (Z i) ∧
      case (Z i++[t i])=.M ∧ copied (Z i++[t i])=some (Z i++[w i]) ∧
      suitable (w i).1=false) :
    Red D (fun i=>Z i++[t i]) ↔ Red D (fun i=>Z i++[w i])

theorem red_pair {H : ι → Pat} {u v b c : ι → ℕ}
    (h : ∀ i, D.useAt i →
      let P := H i++Stages.packet (u i) (v i) [] (b i) (c i)++Stages.pairs (b i) (c i) (c i+1) 1;
      (H i).length+1=c i ∧ u i<b i ∧ v i<b i ∧ b i<c i ∧ 3≤c i ∧ Valid P ∧ Stable P) :
    Red D (fun i=>H i++Stages.packet (u i) (v i) [] (b i) (c i)++
      Stages.pairs (b i) (c i) (c i+1) 1) ↔
    Red D (fun i=>H i++Stages.packet (u i) (v i) [] (b i) (c i)++
      Stages.packet (u i) (v i) [b i] (c i) (c i+1))

theorem red_limit {B : ι × ℕ → Pat}
    (h : ∀ i, D.useAt i → case (T i)=.limit ∧ ∀ m, E (T i) (m+1)=some (B (i,m))) :
    Red D T ↔ Red (branches D) B

theorem clean_iter {H W : Pat} (v : Valid (H++W)) (c : Clean (H++W))
    (a : Ranked (H++W)) (b : base<+:H)
    (localSrc : ∀ t∈W, src t≤H.length → src t≤2) (k : ℕ) :
    Ranked (H++copies (H.length+1) W k)
```

### [Shadow.lean](../../../lean/LogicUnity/Lanes/AstraA7/Shadow.lean)

```lean
theorem clean_seed : Valid (clean seed) ∧ Clean (clean seed) ∧ Ranked (clean seed)

theorem scan {W : Pat} {p i : ℕ} (v : Valid (clean (W++[pt p i]))) (h : 9≤p) (m : ℕ) :
    rawStep (clean (W++[pt p i])) m=some (clean (openAt W p m))

theorem actual {W : Pat} {p i : ℕ} (v : Valid (real W++[pt p i])) (h : 9≤p) (m : ℕ) :
    rawStep (real W++[pt p i]) m=some (real (openAt W p m))

theorem read_rt {W : Pat} {i : ℕ} (v : Valid (real (W++[rt i])))
    (s : Stable (real (W++[rt i]))) (hi : 9≤ i) :
    case (real (W++[rt i]))=.M ∧ M (real (W++[rt i]))=some (real W++[pt 8 i])

theorem read_pt {W : Pat} {p i : ℕ} (v : Valid (real (W++[pt p i])))
    (s : Stable (real (W++[pt p i]))) (hi : 9≤ i) (hp : 9≤p) :
    case (real (W++[pt p i]))=.M ∧ M (real (W++[pt p i]))=some (real W++[pt p i])

theorem Run.good {W : Pat} (r : Run W) : Good W

theorem release {W : Pat} {i : ℕ} (v : Valid (real W++[pt 8 i])) (m : ℕ) :
    rawStep (real W++[pt 8 i]) m=some (tower W (2^(m+1)))

theorem clean_tower {W : Pat} (e : Exit W) (k : ℕ) :
    Ranked (J++copies 8 (rt 8 :: W) k)

theorem internal {W : Pat} {p i : ℕ} (r : Run (W++[pt p i])) :
    Ranked (real (W++[pt p i])) ↔ ∀ m, Ranked (real (openAt W p m))

theorem external {W : Pat} {i : ℕ} (r : Run (W++[rt i])) :
    Ranked (real (W++[rt i])) ↔ ∀ m, Ranked (attach8 (W,m))

theorem fold : Red live real ↔ Red trials attach8

theorem realize : Ranked (real seed) ↔ Red live real

theorem seed_limit :
    case (real seed)=.M ∧ M (real seed)=some Floor.limit2 ∧
    E Floor.limit2 1=some (real (openAt [rt 9,pt 9 10] 10 0))

theorem k2_iff : Ranked (Stages.startTape 2) ↔ Red trials attach8

theorem bo (h : Red trials attach8) : Ranked AstraA.Named.bo
```

### [Frames.lean](../../../lean/LogicUnity/Lanes/AstraA7/Frames.lean)

```lean
@[simp] theorem rlen (a b c i : ℕ) (w : Word) : (rows a b c i w).length=w.length

@[simp] theorem blen (a b : ℕ) (w : Word) (k : ℕ) :
    (batch a b w k).length=(w.length+1)*k

theorem append (a b c i : ℕ) (v w : Word) :
    rows a b c i (v++w)=rows a b c i v++rows a b c (i+v.length) w

theorem batch_copies (ha : 3<a) (lt : a<b) (w : Word) (k : ℕ) :
    copies (b+1) (cell a b (b+1) w) k=batch a b w k

theorem image (ha : 3<a) (lt : a<b) (n y : ℕ) (w : Word) (k : ℕ) :
    (pt a b :: batch a b w k).map (mapRow (action a b n y))=
      pt y n :: batch y n w k

theorem jump (h : Ready U a b (w++[l]) (k+1)) :
    let P := run U a b (w++[l]) (k+1)
    let V := nextU U a b w l k
    let x := nextA b w l k
    let y := nextB b w l k
    case P=.M ∧ M P=some (run V x y (w++[l]) k) ∧ Ready V x y (w++[l]) k

theorem land (h : Ready U a b (w++[l]) 0) :
    let P := run U a b (w++[l]) 0
    let Z := run U a b w 0
    case P=.M ∧ M P=some (Z++[pt (name (b+1) l) (Z.length+1)])
```

### [OpenFrame.lean](../../../lean/LogicUnity/Lanes/AstraA7/OpenFrame.lean)

```lean
theorem Plain.left {v : Word} (h : Plain (w++v)) : Plain w

theorem Plain.right {v : Word} (h : Plain (w++v)) : Plain v

theorem Plain.good (h : Plain w) : RawPairWords.Good w

theorem Plain.rep (h : Plain w) (p k : ℕ) : Plain (blocks p w k)

theorem Plain.turn (h : Plain w) (p m : ℕ) : Plain (Frames.turn w p m)

theorem count_eq (m : ℕ) : count m+1=2^(m+1)

theorem tip_basic (h : Ready U a b (w++[l]) 0) :
    Valid (tip U a b w l) ∧ Stable (tip U a b w l) ∧ case (tip U a b w l)=.limit

theorem pop (h : Ready U a b (w++[.root]) 0) (m : ℕ) :
    rawStep (tip U a b w .root) m=some (run U a b w (count m)) ∧
    Ready U a b w (count m)

theorem point (h : Ready U a b (w++[.ptr p]) 0) (ph : 3≤p) (m : ℕ) :
    rawStep (tip U a b w (.ptr p)) m=some (run U a b (turn w p m) 0) ∧
    Ready U a b (turn w p m) 0
```

### [FrameEnd.lean](../../../lean/LogicUnity/Lanes/AstraA7/FrameEnd.lean)

```lean
theorem close (h : Ready U a b [] k) :
    let Z := past U a b k
    let n := endAt b k
    let Y := Z++[pt b n]++batch b n [] k
    moves 2 (run U a b [] k)=some Y ∧ Valid Y ∧ Stable Y
```

### [Iterate.lean](../../../lean/LogicUnity/Lanes/AstraA7/Iterate.lean)

```lean
theorem accessible (g : Acc RawPairWords.StepR w) : Acc Down ⟨U,a,b,w,k⟩

theorem FitsState.step (h : FitsState x) (d : Down y x) : FitsState y

theorem finish (h : Ready U a b [] 0) :
    Ranked (run U a b [] 0) ↔ Ranked (boundary U a b)

theorem forward (h : FitsState x) (d : Down y x) (r : Ranked (tape x)) : Ranked (tape y)

theorem backward (h : FitsState x)
    (stop : x.w=[] → x.k=0 → Ranked (boundary x.U x.a x.b))
    (ih : ∀ y,Down y x → Ranked (tape y)) : Ranked (tape x)

theorem initial : FitsState start ∧ tape start=real seed

theorem Seen.ready (e : Seen x) : FitsState x

theorem residual : Ranked (Stages.startTape 2) ↔ Stop

theorem stop_bo (s : Stop) : Ranked AstraA.Named.bo
```

### [Boundary.lean](../../../lean/LogicUnity/Lanes/AstraA7/Boundary.lean)

```lean
theorem last_step (e : Seen ⟨U,a,b,[],0⟩) :
    ∃ V d, Seen ⟨V,d,a,[],1⟩ ∧ U=V++[pt d a,face d a (a+1)] ∧ b=a+2

theorem four_iff : Ranked (Stages.startTape 2) ↔ FourTest

theorem return_copy (h : Seen ⟨U,d,a,[],1⟩) :
    let P := endFour U d a
    let Q := U++triple d a++[pt a (a+3)]
    let Y := U++triple d a++triple d (a+3)
    rawStep P 0=some Q ∧ rawStep Q 0=some Y
```

### [Closure.lean](../../../lean/LogicUnity/Lanes/AstraA7/Closure.lean)

```lean
theorem red_frames (fit : ∀ i, D.useAt i → FitsState (T i)) :
    Red D (fun i=>tape (T i)) ↔
    Red (ends D T) (fun x=>boundary x.2.U x.2.a x.2.b)

theorem red_path {P Q : ι → Pat} {n : ℕ}
    (path : ∀ i, D.useAt i → moves n (P i)=some (Q i)) : Red D P ↔ Red D Q

theorem trace (D : Tests ι) :
    (Red D (fun _=>Stages.startTape 2) ↔ Red D (fun _=>Floor.limit2)) ∧
    (Red D (fun _=>Floor.limit2) ↔ Red (branches D) (fun x=>opened x.2)) ∧
    (Red D (fun _=>Floor.limit2) → Red D (fun _=>opened 0)) ∧
    (Red D (fun _=>opened 0) ↔
      Red (ends D (fun _=>⟨start.U,5,7,turn [.root,.ptr 3] 4 0,0⟩))
        (fun x=>boundary x.2.U x.2.a x.2.b))

theorem outside (U : Pat) (d a : ℕ) :
    let Y := U++triple d a++triple d (a+3)
    (∀ x, FitsState x → Y≠tape x) ∧
    (∀ V b c w l, Y≠tip V b c w l) ∧
    (∀ V b c, Y≠boundary V b c)
```
