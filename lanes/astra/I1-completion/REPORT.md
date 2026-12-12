# I1-completion · moving a base name

**Rank extension checked in Lean.** Take any valid history of four-entry
rows over the base, with no restriction on heads. Append a root at y and
the pair (2,y,y+1,y+2)/1. This pattern has a rank. Its first M inserts
a limit and a seven-entry row. The second M copies all of rows 2 through
y−1, moving 0 and 1. The family includes arbitrarily long histories and
needs no rank assumption. See `root_pair_ranked`.

**General I-1 and p_BO remain open.** Two other results apply beyond
this family. The exact completion schedule for a copy needs only the
old prefix. The exact test for transport of each chain only looks at
the links that are used, and an explicit failure of transport occurs
even between complete inputs.

## Ranked class and proof

In [Moving.lean](../../../lean/LogicUnity/Lanes/AstraA7/Moving.lean),
namespace `LogicUnity.Lanes.AstraA7`, `Admitted` allows either of the
following prefixes H.

* Any valid pattern of triples and four-entry rows, all of step 1.
  This is `Thin`. Base names may be used freely.
* The base followed by a list X of four-entry rows (`Four X`), then the
  root and pair above. `owner y X` includes that root, `start y` is the
  pair. For example X can be empty.

After H one may append any A-R732 word of roots, pointers and pairs,
with its explicit pointer and pair names confined to addresses above
H (`Local c`, c = length H + 1). The entire pattern must be valid. This
includes all A-R732 patterns by choosing H = base (`admits_pair_words`).
The four-row example base, root 3, pair (2,3,4,5)/1 lies outside A-R732
because the pair head is 2.

**Two uses of the A-R732 word theorem.** For `thin_ranked`, encode name
x by x+3 and put a dummy root at slot 3 for name zero. The base rows are
active letters at 4 and 5. A triple acts as a pointer at index zero,
precisely one extra copy. A four-entry row acts as a pair. Successful
copies match word calls. On deletion we only need every index-zero word
call to retain the strict prefix. The induction hypothesis handles all
prefixes of the accessible word, also covering a triple of source zero.

For `tail_ranked`, use a word padded with dummy roots in the slots of H
above the base. Until the tail is empty every raw call is exactly matched
on this word. The old prefix may be any ranked complete H. Stability
prevents M from editing it.

**Why two M calls suffice.** For y ≥ 4, AstraA2.PairMoves.first and
.second give the literal calls. The first completes the copied root
using [2]. The second appends the translate by y of row 2 and X after
the new limit. Thus the entire tail over base ++ X is a local word.
It begins with root, ptr y, pair (y,y+1), and all the translated pairs
have both names ≥ y. For y = 3 both calls reduce directly. The source
is itself stable. The same method fails if X contains roots. Translated
roots are five-entry transients. Replacing them immediately by pointers
loses how a later call copies them before they become terminal. Qi's
p_BO also has a six-entry step-2 row at address 4.

### Exact statements in Moving

```lean
theorem stable_rows {H : Pat} (v : Valid H) (s : Stable H) (i : ℕ) (w : Word) :
    Stable (H ++ rows i w)

theorem tail_ranked {H : Pat} {c : ℕ} {w : Word} (v : Valid H) (s : Stable H)
    (r : Ranked H) (h : H.length+1=c) (g : Good w) (hw : Local c w)
    (vw : Valid (H++rows c w)) : Ranked (H++rows c w)

theorem four_suitable {X : Pat} (f : Four X) : RootSuitable X

theorem four_stable {X : Pat} (f : Four X) : Stable (base++X)

theorem moving_valid {X : Pat} {y : ℕ} (v : Valid (base++X))
    (h : (base++X).length+1=y) : Valid (owner y X ++ [start y])

theorem moving_four {X : Pat} {y : ℕ} (v : Valid (base++X)) (f : Four X)
    (r : Ranked (base++X)) (h : (base++X).length+1=y) :
    Ranked (owner y X ++ [start y])

theorem thin_ranked {P : Pat} (v : Valid P) (t : Thin P) : Ranked P

theorem four_ranked {X : Pat} (v : Valid (base++X)) (f : Four X) : Ranked (base++X)

theorem root_pair_ranked {X : Pat} {y : ℕ} (v : Valid (base++X)) (f : Four X)
    (h : (base++X).length+1=y) : Ranked (owner y X ++ [start y])

theorem root_pair_stable {X : Pat} {y : ℕ} (f : Four X) :
    Stable (owner y X ++ [start y])

theorem thin_stable {P : Pat} (t : Thin P) : Stable P

theorem admitted_ranked {P : Pat} (v : Valid P) (ok : Admitted P) : Ranked P

theorem admits_pair_words {w : Word} (ok : Allowed w) : Admitted (encode w)
```

## Completion and mirroring

In [Band.lean](../../../lean/LogicUnity/Lanes/AstraA7/Band.lean),
namespace `LogicUnity.Lanes.AstraA7.Band`, R = Row × ℕ.
`moved t x` means head(t) ≤ x < cutLo(t).

* `copy_schedule` works for every terminal width and step, requiring
  only the prefix Z to be complete. In the copied interval the
  predecessor edge itself is transported by ap, so an already
  complete gap with upper endpoint there stays complete. Below the
  terminal head the two endpoints stay fixed. In the moved band the
  upper endpoint lands strictly below the new block, so the entire
  chain reads Z. These are the insertion lists on the ordinary copy,
  before the descending sweep. The sweep processes later rows first
  and these operations do not change earlier chains.
* `two_schedule` specializes to a successful pair with head 2. The
  first row in the suffix can have no reference strictly between 2
  and a, hence predecessor(a) ≤ 2. The only possible affected gap is
  (1,2), and the insertion is [2] exactly when predecessor(a) = 2.
  The theorem counts work per row. Many rows can trigger together.
* `mirror_iff` concerns the ordered list before sorting.
  `nextIn P l x` is some (predecessor P x) if that value exceeds l,
  and none otherwise. Transport is equivalent to matching this
  answer along the observed path, including the final stop. The
  actual names reached below the threshold need not agree.
  No global monotonicity is required for the list test. To mirror
  the sorted faces one still needs order on the inserted names, and
  to mirror full calls one must also match the copy and its case.

**Failure of a simpler test.** The source in `attachment_obstruction`
is the base followed by root 3, ptr 3, then

```
(0,1,5,6)/1  (2,4,6,7)/1  (0,1,5,7,8)/2  (5,6,8,9)/1
```

Attach that four-row tail after a new root 5 using att 4 5 1. The
terminal cut lies in the tail on both sides. Both inputs are valid
and stable, and ordinary copies have lengths 9 and 10. The affected
copied gaps are (1,6) and (1,7). Original insertions are [4,3,2],
transport would give [5,3,2], and actual new insertions are [5,2].
Row 5 in the new context skips 3. Both M outputs have length 12,
so even the added slot is lost. This witness uses broader literal
syntax than the initial node/pair alphabet.

### Exact statements in Band

```lean
theorem copy_schedule {Z Q : Pat} {t : R} (v : Valid (Z++[t])) (st : Stable Z)
    (run : copied (Z++[t])=some Q) :
    ∃ B : Pat, Q=Z++B ∧ B.length=cutHi t-cutLo t ∧
      ∀ k (hk : k<B.length),
        let r := Z.getD (cutLo t-1+k) ([],0)
        let w := B[k]
        remap t r=some w ∧ (suitable r.1=true →
          inserted Q (gapLo w) (gapHi w) =
            if moved t (gapHi r) then inserted Z (gapLo w) (gapHi w) else [])

theorem two_schedule {Z Q : Pat} {a n : ℕ} (hn : Z.length+1=n) (a3 : 3≤a) (an : a<n)
    (v : Valid (Z++[([2,a,n,n+1],1)])) (st : Stable Z)
    (run : copied (Z++[([2,a,n,n+1],1)])=some Q) :
    ∃ B : Pat, Q=Z++B ∧ B.length=n-a ∧
      ∀ k (hk : k<B.length),
        let r := Z.getD (a-1+k) ([],0)
        let w := B[k]
        suitable r.1=true →
          inserted Q (gapLo w) (gapHi w) =
            if gapHi r=2 ∧ predecessor Z a=2 then [2] else []

theorem mirror_iff {P Q : Pat} (v : Valid P) (u : Valid Q) (f : ℕ→ℕ)
    {l h : ℕ} (lh : l<h) (hp : h≤P.length) (up : f l<f h) (hq : f h≤Q.length) :
    (inserted P l h).map f=inserted Q (f l) (f h) ↔
      ∀ x∈h::inserted P l h, (nextIn P l x).map f=nextIn Q (f l) (f x)

theorem attachment_obstruction :
    Valid src ∧ Valid dst ∧ Stable src ∧ Stable dst ∧
    case src=.M ∧ case dst=.M ∧
    (copied src).map List.length=some 9 ∧ (copied dst).map List.length=some 10 ∧
    (M src).map List.length=some 12 ∧ (M dst).map List.length=some 12
```

## Unbounded widths from a single root and (2,3) pairs

Candidate general formula with a direct induction below. This part
is a paper argument and a bounded computation, without a Lean proof.

Start with the base, a root at 3, then k ≥ 1 successive (2,3,i,i+1)/1
rows. Put a[-2]=1, a[-1]=2, a[j]=3+jk for j≥0. Write only the explicit
names, suppressing the owner i and i+1, and use half-open intervals.
After j M calls (0 ≤ j ≤ k), set c=a[j], b=a[j−1], A=[a[0],…,a[j−1]].
The suffix starting at c is

* for 0 ≤ m < j in order, (0,1,2) ++ A.take m ++ [b] ++ [c,c+m), step m+3
* (0,1,2) ++ A ++ [c,c+j), step j+2
* k−j letters (b,c), step 1.

At j=0 this is the input. If j<k the last pair copies the preceding
k rows of that suffix. Every reference lies at or below b or at or
above c. The new start is c+k. The j even rows translate as displayed
with b replaced by c. The odd row used to have gap (a[j−2],b).
Its image has gap (a[j−2],c). The first row at c has predecessor b
(including j=0), and the one at b has predecessor a[j−2]. Thus the
whole insertion list is [b]. The two faces are exactly the even
row with m=j and the new odd row of the next display. The remaining
pairs become (c,c+k), shifted one more slot by that insertion. Old
suitable rows stay complete. This gives the next stage.

The terminal after k calls has width 2k+5 and step k+2. This would
exclude every bounded-width alphabet even with heads ≥2 and only one
root. The mechanism is repeated singleton insertion at the same row
lineage, unlike A-R707's many simultaneous insertions.

## Executable model and checks

[packets.py](packets.py) accepts complete valid input. A word letter is
a step and a tuple of explicit names. The owner and successor are
implicit. There are three possible width differences (width minus
twice the step equals 0, 1 or 2), with variable length name lists.
This covers all complete valid inputs, without claiming a minimal
grammar of reachable words. Each M first checks clearance. It then
emits the final faces from left to right, using only the old prefix
for chains. The address table maps each copied owner to the first
face, so later pointers need no subsequent edits. The program calls
`blp.py` for input fixtures and the comparison oracle, never in its
step function.

Run from the repository root with assertions enabled.

```sh
python3 -B lanes/astra/I1-completion/packets.py
```

Seed 732, 10,000 node/pair starts and 10,000 general complete starts,
up to five calls each with a length cutoff, plus the controls. All
94,835 calls agreed with blp.py, with 33,494 M, 31,940 deletion,
9,071 limit, 17,531 successor and 2,799 zero cases. The p_BO run at
index zero for 100 calls ended at length 314, peak width 7. The
two-root example EX_COPY_2[0] reached width 27 within 26 calls.
The formula above matched every stage for k = 1 through 32, reaching
width 69. All computations are bounded evidence.

## Verification

Both modules built successfully, also checked by direct Lean invocation.
No sorry or native_decide. Every public theorem above has a
`#print axioms` check. Only propext, Classical.choice and Quot.sound
appear. The two helpers four_suitable and four_stable use only propext.
admits_pair_words uses propext and Quot.sound.

```sh
cd lean
lake build LogicUnity.Lanes.AstraA7.Moving
lake build LogicUnity.Lanes.AstraA7.Band
```

## Next step

I conjecture the single-root repeated-pair family is ranked for all k.
Its first k steps have the rigid form above and always terminate that
phase. This gives no descent yet for the next wide call. The most
promising next step is to prove an attaching lemma for the displayed
sequence of even faces and its final odd face as one unit, allowing
a changed chain length at attachment. Use copy_schedule to determine
the new list from the prefix, then track references to the first
face separately from references to interior faces. The witness shows
why carrying only the old length and an increasing map cannot suffice.
