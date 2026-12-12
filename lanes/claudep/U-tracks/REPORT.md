# U-tracks report (2026-12-12)

## Item

**LU-C-L6** (*Characters*, C-R09; Track C). It was marked "PROVED (by hand) … Not yet in
Lean". It is now kernel-checked, in a form stronger than the entry on both halves.

This is a bookkeeping closure, not progress on real dimension four. It was chosen because
it was the one open flag in the `LU-C-`/`LU-B-` entries that was certainly closable in one
session; see "Not chosen" below.

## Lean statements

File: `lean/LogicUnity/Lanes/FableC1/Characters.lean`, namespace
`LogicUnity.Lanes.FableC1`. All are for `I : MatrixInterp d` in any dimension `d`, with
`hT : I.IsUpperTriangular`, `hw : I.WeaklyOrients`, and a state `i : Fin (d + 1)`.

```lean
theorem character_of_pos (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (i : Fin (d + 1))
    (hf : 0 < I.mat .f i i) (ht : 0 < I.mat .t i i) (h1 : 0 < I.mat .d1 i i) :
    I.mat .f i i = I.mat .t i i ∧ I.mat .d0 i i = I.mat .d1 i i ∧
      I.mat .d2 i i = I.mat .d1 i i

theorem character_L6 (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (i : Fin (d + 1))
    (hpos : ∀ σ : Sym, σ ≠ .lmark → σ ≠ .rmark → 0 < I.mat σ i i) :
    ∃ β δ : ℝ, 0 < β ∧ 0 < δ ∧ I.mat .f i i = β ∧ I.mat .t i i = β ∧
      I.mat .d0 i i = δ ∧ I.mat .d1 i i = δ ∧ I.mat .d2 i i = δ

theorem marker_diag_ineqs (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (i : Fin (d + 1)) :
    I.mat .rmark i i ≤ I.mat .f i i * I.mat .rmark i i ∧
    I.mat .d2 i i * I.mat .rmark i i ≤ I.mat .t i i * I.mat .rmark i i ∧
    I.mat .lmark i i * I.mat .t i i ≤ I.mat .lmark i i * I.mat .d0 i i ∧
    I.mat .lmark i i * (I.mat .f i i * I.mat .f i i) ≤ I.mat .lmark i i * I.mat .d1 i i ∧
    I.mat .lmark i i * (I.mat .f i i * I.mat .t i i) ≤ I.mat .lmark i i * I.mat .d2 i i

theorem diag_one_of_markers_pos (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (i : Fin (d + 1))
    (hl : 0 < I.mat .lmark i i) (hr : 0 < I.mat .rmark i i) :
    I.mat .f i i = 1 ∧ I.mat .t i i = 1 ∧ I.mat .d0 i i = 1 ∧ I.mat .d1 i i = 1 ∧
      I.mat .d2 i i = 1

theorem character_L6_markers (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (i : Fin (d + 1))
    (hl : 0 < I.mat .lmark i i) (hr : 0 < I.mat .rmark i i) (β δ : ℝ)
    (hβ : I.mat .f i i = β) (hδ : I.mat .d1 i i = δ) : β = 1 ∧ δ = 1
```

Where this goes beyond the entry:

- Digit part: three positivity hypotheses (`f`, `t`, `1`) suffice; the entry assumed all
  five. Positivity of `0_i` and `2_i` follows.
- Marker part: **no positivity of the digit entries is assumed.** If `◁_i > 0` and
  `▷_i > 0` then all five digit diagonal entries at `i` are exactly 1. The entry had this
  only for states already known to carry a character.

Supporting lemmas in the same file: `character_core`, `markers_core` (pure real
arithmetic), `diag_mul3_of_triangular` (diagonal of a three-letter product).

Reused: `OpusC.digit_diag_eqs`, `OpusC.diag_rule`, `TrackC.diag_mul_of_triangular`.

## Build and axioms

```
cd projects/logic-unity/lean && lake build LogicUnity.Lanes.FableC1.Characters
```

Result: `Build completed successfully (2978 jobs)`; the new module built in 2.2 s, the
rest replayed. No `sorry`, no `native_decide`. `#print axioms` for all five theorems
above: `[propext, Classical.choice, Quot.sound]`.

Two deprecation warnings (`push_neg` → `push Not`), lines 57 and 78. Harmless; left as is.

## Text for `CONJECTURES.md` (parent to apply)

In the **LU-C-L6** entry, replace the final sentence "Not yet in Lean." with:

> Status 2026-12-12: KERNEL-CHECKED (Lean 4, standard axioms), `Lanes.FableC1`
> (`lean/LogicUnity/Lanes/FableC1/Characters.lean`). `character_L6`,
> `character_L6_markers`: the entry as stated. Sharper: `character_of_pos` needs only
> f_i, t_i, 1_i > 0; `diag_one_of_markers_pos`: if ◁_i > 0 and ▷_i > 0 then
> f_i = t_i = 0_i = 1_i = 2_i = 1, with no positivity assumed on the digits.
> `marker_diag_ineqs`: the five marker rules on the diagonal.

and change the header from "PROVED (by hand)" to "PROVED and KERNEL-CHECKED".

In **LU-C-K5**, the last sentence "LU-C-L5 in general and LU-C-L6 are not formalized."
becomes "LU-C-L5 in general is not formalized (LU-C-L6: see its entry)."

## Not chosen, and why (reading only, not Lean-checked)

- Real dimension four (singleton profiles NPNN/NNPN/NPPN, QPN and NPQ t-zero gaps): the
  programme tail lists these as the open gaps after two days of lane work. Not a
  single-session item.
- LU-C-C4, C4a, C4b, C5′ (row0-tt2, row0-l0): open conjectures with falsifiers, but the
  Opus lanes already ran exact examples and local search in dimensions 2 and 3. A
  counterexample needs a search I could not judge closable.
- LU-C-L5 in general, LU-C-L4, LU-C-T4, LU-C-T5: hand-proved, not formalized. L5 is the
  cheapest of these but needs a weighted-walk injection that Mathlib does not supply.
- LU-C-C1, C2, C3, Q1 and Track B (LU-B-C1, Q1, Q2): not closable by one theorem or one
  counterexample.

## What failed

Nothing in the Lean work. One compound shell command (`awk` + `ls`) was refused by the
allow-list; I used Grep/Glob instead.

## Files written

- `lean/LogicUnity/Lanes/FableC1/Characters.lean` (new)
- `lanes/claudep/U-tracks/REPORT.md` (this file)

No existing file edited, nothing deleted, nothing committed.

## Single next step

Formalize **LU-C-L5 in general**: for a natural `(d+1)×(d+1)` matrix `A` with
`A 0 0 ≥ 1` and last row `e_d`, `A^(n+c) ≥ A^n` entrywise for `n ≥ d − 1`,
`c = lcm(1..d−1)`. It is the last hand-only lemma under Theorem N (LU-C-T7), and the
proof is a weight-nondecreasing injection on walks: insert `c` loops at the first visit
to state 0, or at the absorbing last state, or repeat the first closed cycle `c/ℓ` times
when the walk stays in the `d − 1` middle states.
