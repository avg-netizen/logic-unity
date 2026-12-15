# I1 gain 2: the relative reader (placement (iv)) fails atom domination at the second read (draft)

2026-12-15 · Claude subagent (Lean), lane "relative reader → (AD) → SupLawful → gain 2 ≤ W blockRoot".
Continues A-R1041 (`drafts/I1-GAIN2-TOWER-draft.md` §4, placement (iv)), A-R1028
(`drafts/I1-GAIN2-BODY-draft.md`) and Astra's PN transport (`notes/I1-GAIN2-PN-TRANSPORT.md`).
New files only:

| File | Lines | Content |
|---|---:|---|
| `lean/LogicUnity/CrossRepo/Gain2RelativeReader.lean` | 449 | deferral `readAll` by recursion on the frame stack; atoms `RA θ` at `X_2`; relative reader `relθ`; ordinal iteration `itO`; count calculus `CountsBy`/`IterBy` with exact iteration laws at levels 0, 1, 2 |
| `lean/LogicUnity/CrossRepo/Gain2RelativeCounter.lean` | 290 | `mark0_AD_fails` (+ `_rel`, `_abs`), `reqLeaf0_AD_fails_rel`, `mark0_single_read_exact` |
| `lean/LogicUnity/CrossRepo/Gain2RelativeBridge.lean` | 41 | the tower data used here are A-R1041's (`Gain2TowerBlind`), proved equal |

No `sorry`, no `native_decide`. The reported theorems of the first two files use only `propext`,
`Classical.choice` and `Quot.sound` (`#print axioms` in `Gain2RelativeCounter`).

Verification note. Under the lane's `ulimit -v 8000000`, `lake build` aborts with
`failed to create thread` in Lake's own process, and so does any `lake env lean` run of a
module that imports `Gain2TowerBlind` (its `DeepRequests` closure) and also prints axioms. So:

* `Gain2RelativeReader` imports only `Gain2PNUniform` and carries verbatim copies of
  `Gain2TowerBlind.{T, B, Z, Sc, μ, dg, DAt}`;
* `Gain2RelativeBridge` (imports both) proves the copies equal to the originals
  (`T_eq … DAt_eq`, `readAll_dg`);
* all three files were checked with `lake env lean --threads=1` under the limit; the
  reader's `.olean` was written with `-o`. The bridge has no `#print axioms`, because printing
  axioms in that module triggers the thread failure. Its proofs are `rfl`, `funext` and
  induction.

A `lake build` of the three modules without the address-space limit has not been run.

Grades: PROVED = kernel-checked here. CONJECTURE = argument on paper.

## 0. Outcome against the halting condition

**Stop at the failing law, with a concrete counterexample. No upper bound below ω₁ is proved.**

* The relative reader of A-R1041 §4(iv) is built (PROVED definitions, §1). Its atoms are
  fixed functionals, so A-R1028's limit laws apply to it unchanged.
* (AD) fails for it at the first frame list that reads an outer frame twice
  (PROVED, `mark0_AD_fails_rel`, §3). The failing inequality is exactly the hypothesis of
  A-R1028's `mark0_le`, at base `X_2` with frames 0 and 1:

  `Num L1 2 (P 1) (P 0) ≤ A₁ 1 (P 0)`.

  Here `L1 = node (req 0 nil nil) nil`, i.e. `ω^(a₀) + 1`. The witness is:
  * forest argument `dbl` (`v ↦ v ⊕ v`);
  * point `z` = the numeral family of `L1` itself (the smallest consistent frame-1 point);
  * the canonical `X_1` successor and zero.
* The failure is not specific to the relative count. Every frame-1 atom that iterates its
  argument `θ(w, y)` times fails, as long as `θ(z, 0) < ω^(ω^t₁)`. Here `t₁ ≥ 2` is the
  frame-0 point reached inside the material. Both the relative and the absolute reader
  have `θ(z, 0) = ω²`.
* For the one-read list `j = req 0 nil nil` the relative reader is exact (PROVED,
  `mark0_single_read_exact`): material and atom have equal counts at every bottom. So the
  failure begins exactly at the second read.
* SupLawful assembly, the real-grammar translation and `W blockRoot` were not attempted;
  they depend on (AD).

## 1. The relative reader (PROVED definitions)

**Deferral by recursion on the frame stack.**

`readAll k j n h : Fn X_(k+1+j) n` is the object whose value is `h y`, where `y` is the
`X_k` bottom reached when the object is fully evaluated down the tower. It is defined by
recursion on the pair `(j, n)`:

* `n+1`: pass the argument through;
* `j = 0, n = 0`: `dg`, one base down (`readAll_zero`; `readAll_dg` identifies it with
  A-R1041's `dg`);
* `j+1, n = 0`: push the read through one more base.

**Atoms at `X_2`** (`RA θ`):

* Frame 0, deferred: `A0 e G = readAll 1 0 (e+1) (y ↦ G^(ω^(μ₁ y)))`. This is A-R1041's
  `DAt` read from one base up.
* Frame 1: `A1 θ e G = dg e (w ↦ readAll 1 0 (e+1) (y ↦ G^(θ w y)))`. It reads the `X_2`
  bottom `w` (the frame-1 point) and the actual `X_1` bottom `y`.
* The relative reader is `relθ w y = ω^(μ₁(w 0 S y) − μ₁ y)`. This is A-R1041's formula
  `μ 1 (z 0 (Sc 1) y) − μ 1 y`, used as the frame value. `absθ` is the variant without
  the subtraction.

Both `A0` and `A1 θ` are fixed functionals of the base and the level, as A-R1041 §4(iv)
required.

* A-R1028's `Ch_lim_le` / `Num_lim_le` take an arbitrary `Atoms X`, so they apply verbatim
  to `RA θ` at `X_2`.
* `Gain2BodyForest.lim_le` takes a type-indexed `AtomFam`, which cannot dispatch on the
  tower level. A level-indexed copy of `sem` would be needed; its proof would be the same
  by-definition proof. Not built, since (AD) fails first.

The general atom family for frame `c` at `X_d` nests `readAll` reads of the bottoms at
levels `c+1, c, …, 1`. It is not written out, because the counterexample already lives at
`d = 2`, and any extension restricts to `RA` there.

## 2. The count calculus (PROVED)

* `itO c α t`: transfinite iteration of an ordinal function (suprema at limits).
  * Exact laws for `Good c` (monotone, inflationary):
    * `itO_add`: `c^(a+b) = c^(b) ∘ c^(a)`;
    * `itO_mul`: `(c^(a))^(b) = c^(a·b)`;
    * monotonicity in count and in argument;
    * `itO_iSup_cof`: cofinal families of counts have the limit count as supremum;
    * `itO_lt_count`: strict growth in the count for strictly inflationary `c`.
* `CountsBy v c`: `v ∈ X_2`, evaluated against the canonical successor, moves every `X_1`
  bottom of count `t` to count `c t`.
* `IterBy g a`: the endomap `g` of `X_2` turns counts `c` into `c^(a)`.
  * `iterBy_dbl`: `IterBy dbl 2`.
  * Level 0 (`iterBy_itT`): `IterBy g a → IterBy (g^γ) (a^γ)`.
  * Level 1 (`iterBy_P0_itT`): `IterBy g a → IterBy ((P 0)^β g) (a^(ω^β))`.
  * Level 2 (`iterBy_P1_itT`): `IterBy g a → IterBy ((P 1)^β (P 0) g) (a^(ω^(ω^β)))`.

  All three are exact equalities, for `a ≥ 2`. They are the type-raising laws of A-R1028's
  Church reading (`(P d)^β` is ω-exponentiation one level down), read off at `X_2` as
  counts.

## 3. The counterexample (PROVED, `Gain2RelativeCounter`)

Configuration:

* frame 0: any unit at the root;
* frame 1: a unit with list `L1 = node j nil`, `j = req 0 nil nil`, inside frame 0's forest
  exponent;
* the move: `mark0` inside frame 1's forest.

Ingredients:

* `z = zf L1 ∈ X_2`: the numeral family of `L1` over `X_1`, with frame 0 read by `DAt`.
  `counts_z1`: `CountsBy z (t ↦ t + ω^t + 1)`.
* Atom side, `A1 θ 1 (P 0) dbl z`. It reads `θ` once, at the start (`A1_1_eval`), so by
  level 1 its count at `0` is `c1^(2^(ω^θ))(0)`. For the relative reader,
  `θ = ω^(rel z 0) = ω²` (`relθ_z`).
* Material side, `Num L1 2 (P 1) (P 0) = P 1 F'` with `F' = A0 2 (P 1) (P 0)`
  (definitional). Lower bound, through two countable suprema:
  `material ≥ F' dbl (F' dbl z)` at `0`.
  * The inner copy `V = F' dbl z` has `CountsBy V cV`, with
    `cV t = c1^(2^(ω^(ω^(ω^t))))(t)` (level 2; `counts_V`).
  * The outer copy reads frame 0 at the bottom `V` reached, `t₁ = cV 0`, instead of `0`.
  * So `material ≥ c1^(2^(ω^(ω^(ω^t₁))))(0)` (`material_ge`).
* `θ < ω^(ω^t₁)` makes the atom's count strictly smaller (`mark0_AD_fails`), so the
  `Le` at `X_2` is false.

`reqLeaf0_AD_fails_rel` is the same failure at level 0 (`Ch L1 0 dbl ≤ A₁ 0 dbl`). This is
the `e = 0` instance of `reqLeaf_le`'s hypothesis; that instance does not occur at depth 2
in real terms, but `mark0`'s does.

**Mechanism.**

* The material's second frame-0 read sits inside an iteration of the forest argument.
* `dbl` evaluates its second copy at the bottom raised by the first, so that read sees
  count `t₁`.
* The atom of frame 1 reads its frame once, at the start of its own application. No
  bottom-reading count can anticipate the raised bottoms, because the raise is
  produced by the argument `G`, and the atom iterates `G` uniformly.

The relative reader fixed A-R1041's frame-blindness (outer bottoms are now read), but not
this **argument-blindness**.

## 4. One read is exact (PROVED, `mark0_single_read_exact`)

For the list `j`, with forest argument `dbl` and point `zf j`, at **every** `X_1` bottom `y`:

* material count = atom count = `cj^(2^(ω^(ω^(ω^s))))(s)`, where `s = μ₁ y` and
  `cj t = t + ω^t`;
* the reason: `rel (zf j) y = ω^s` (`rel_zj`).

This generalizes A-R1041's `relative_count` / `counts_vs_ev` from the counting level to the
actual `mark0` comparison at level 2. On A-R1036's configuration the relative reader is
right; the next list up breaks it.

## 5. What the failure says about the route (CONJECTURE, paper)

1. **Scope of the theorem.** What is refuted is (AD) in A-R1028's form: pointwise `Le`,
   universally over the forest argument and the point. The specific forest `dbl` is not
   shown to be the denotation of a forest of the grammar.
   * `dbl` is hereditarily monotone, and inflationary on hereditary inflationary arguments.
     `z` is a Church numeral with monotone diagonal atoms. So Astra's hereditary `LeH` form
     should fail too; this is not checked in Lean.
   * The grammar's own empty forest `forestNil = N ⊕ ω^N` raises bottoms in the same way:
     it evaluates its second part at the bottom raised by `N`. The actual `mark0` move in
     `unit L1 (mark nil nil)` should therefore raise the tower value. That needs
     level-1 evaluations of `z` and is not computed.
2. **No fixed bottom-reader repairs it.** Replace `dbl` by a faster bottom-raising
   argument and the gap reopens for any fixed `θ`: the material's read count grows with
   the argument, while the atom's count does not. An atom that dominates must depend on
   `G` non-uniformly, i.e. iterate `G` *in the pattern of the frame's own numeral family*.
   That is exactly the transport `τ` of A-R1028 §4.3, now forced: polymorphic numerals
   (System F-style), whose universe grows with unit nesting.
3. **Where this leaves the tower route.** Placements (i)–(iv) of A-R1041's table are now
   all ruled out as stated:

   | Placement | What fails |
   |---|---|
   | (i) | `markLeaf` |
   | (ii) | `unit0` |
   | (iii) | super-consistency |
   | (iv) | (AD) at the second read (this note) |

   What survives is the type-polymorphic transport, or a collapse with Buchholz-style
   `C(α)` bookkeeping (A-R1041 §4 remark).

## 6. Not done

* `SupLawful` on the model, the translation to `DeepRequests.Term` on `Step0`-descendants
  of `blockRoot` (`om`/`kf`, `req` in forests and bodies, lift invariance), and any bound
  `W blockRoot`. All of these presuppose (AD).
* Whether a unit with list `node (req 0 …) nil` inside an outer frame's forest exponent
  occurs among the `Step0`-descendants of `blockRoot`. Not checked.
* Position unchanged:
  * lower side `Wd < gain 2` (A-R1029);
  * upper side only `gain 2 < ω₁` (A-R1041).
