# I1 — a computable notation for the ordinals below L(1) (draft)

Component 6 (comparison and notations), Candidate A context. Date 2026-12-14.
Grades: PROVED = kernel-checked in Lean (standard axioms only: `propext`,
`Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`); EXECUTED = `#eval`
output; CONJECTURE = not checked.

## Summary

Transfinite-arity Veblen codes (Schütte's Klammersymbole, positions and coefficients
themselves codes) give a computable notation whose normal forms are order-isomorphic to
`longMinimum 1` = L(1), with an executable comparison and validity test proved correct
against `Ordinal` values. The bound is identified with the repository's depth hierarchy:
the least epsilon number fixed by every `D δ (ω^·)`, δ below it
(`TransfiniteContexts.longMinimum_one_depths`). The notation extends the finitary one of
A-R998/A-R1010 by a value- and order-preserving translation.

Not done: a proof that `less` is linear *by syntax alone* (the RCA₀-style form of
`FiniteArityVeblenOrder`); target 2, the extension of the DeepItems comparison `InF5`
beyond S.

## Files (all new; `lake build` passes for each)

| File | Content |
|---|---|
| `lean/LogicUnity/CrossRepo/TransfiniteVeblenCodeSem.lean` | semantics `Sec`, `Diag`, `V`; normality, range law, absorption, comparison at a first difference |
| `lean/LogicUnity/CrossRepo/TransfiniteVeblenCode.lean` | `Code`, `eval`, `Good`, executable `less`, `valid`, `cmp`; correctness |
| `lean/LogicUnity/CrossRepo/TransfiniteVeblenCodeSurj.lean` | normal-form theorem, the bound `LV`, completeness, order isomorphism |
| `lean/LogicUnity/CrossRepo/TransfiniteVeblenCodeFinite.lean` | finitary sections are the transfinite ones; translation `ofFin`; depth-ω check |
| `lean/LogicUnity/CrossRepo/TransfiniteVeblenCodeBridge.lean` | `LV = longMinimum 1` through `DepthHierarchy.D` |
| `lean/LogicUnity/CrossRepo/TransfiniteVeblenCodeExample.lean` | example codes, `#eval`s, `eval svo = SVO` |

## 1. Semantics (PROVED, `TransfiniteVeblenCodeSem`)

For a normal `f` with `0 < f 0`:

* `Sec p f 0 = f`; for `a > 0`, `Sec p f a` enumerates the common fixed points of
  `Sec p f b` and of `Diag q (Sec p f b)` for `b < a`, `q < p`, where
  `Diag q g z = Sec q g z 0`. Defined by well-founded recursion on `(p, a)`.
* A Klammersymbol is a list of entries `(position, coefficient)`, positions strictly
  decreasing (`Dec`). `V f ((p,a) :: K) = V (Sec p f a) K`, `V f [] = f`.
* Position 0 is Mathlib's `veblenWith` (`sec_zero_eq`), so `V (ω^·) [(p,a)] x` is
  Schütte's `φ(a@(1+p), x@0)`; the offset is invisible at limit positions and at L(1).

Laws: `diag_normal`, `sec_normal`, `mem_range_sec` (range of `Sec p f a` =
`∀ b < a, FixAll p (Sec p f b)`), `absorb` (a common fixed point `z` of `g` and its
diagonals below `π` is fixed by `V g K` whenever positions of `K` are below `π` and
coefficients below `z`; positions need no bound by `z`), `lt_head_lt` / `lt_head_gt`
(comparison when the first difference is at one position, with the exact equality test
`E`), `V_zero_head` (a zero coefficient is invisible, which reduces a first difference
at two different positions to one position).

## 2. The notation (PROVED / EXECUTED, `TransfiniteVeblenCode`)

`Code ::= zero | node e n r (= ω^e·n + r) | atom K x (= V (ω^·) K x)`, `K` a list of
pairs of codes. `Good`: Cantor normal form for nodes; for atoms, `K ≠ []`, coefficients
`≠ zero`, positions strictly decreasing by value, every coefficient and the argument
below the value. `less` strips the common prefix of the two Klammersymbole (`cpl`) and
applies the first-difference rules; `valid` checks `Good` using `less` (positions by
adjacent comparisons, `decb`).

* `less_spec`: on normal forms, `less a b = true ↔ eval a < eval b`. PROVED.
* `eq_spec`: normal forms are unique. PROVED.
* `valid_iff : valid t = true ↔ t.Good`; `cmp_spec`. PROVED.
* `less` is a strict linear order on normal forms (`less_irrefl'`, `less_trans'`,
  `less_trichotomy'`, through values). PROVED.
* Examples: ε₀, Γ₀ = `φ(1@1)`, SVO = `φ(1@ω)` (`eval_svo`, PROVED), `φ(1@ε₀)`,
  `φ(1@φ(1@ε₀))` are valid and ordered as expected; `φ(1@0)(Γ₀)` is rejected. EXECUTED.

## 3. Completeness and the bound (PROVED, `TransfiniteVeblenCodeSurj`, `…Bridge`)

* `exists_nf`: a value `α` of `f` that is not a common fixed point of `f` and of all
  `Diag q f`, `q < π`, is `V f K x` with positions below `π`, coefficients in `(0, α)`,
  `x < α`. (Least failing position, then least failing coefficient; recursion on `π`.)
* `LV` := least positive ordinal fixed by every `Diag q (ω^·)`, `q < LV` (exists by an
  ω-closure, `exists_closed`). `eval_lt_LV`, `surj`, `orderIso`.
* Bridge to the depth hierarchy:
  - `D_le_sec`: `D δ f x ≤ Sec (δ+1) f 1 x` for every calibrated `f` (induction on δ;
    the successor bounds the iterates `Lv (D δ) f j ≤ Sec (δ+1) f j`).
  - `D_fix_closed`: a fixed point of `D δ f` is fixed by `f` and every `Diag q f`,
    `q < δ` (successor step: `Sec δ f b ≤ Lv (D δ) f (ω·b)` pointwise, and common fixed
    points of the iterates below `ω·(b+1)` are closed for the sections up to `b`).
  - `LV_eq_longMinimum_one : LV = longMinimum 1`.
* Consequences: `eval_lt_L1`, `surj_below_L1`, `range_iff_L1`, and `orderIsoL1`: `eval`
  is an order isomorphism from the normal forms, ordered by the executable `less`, onto
  the ordinals below L(1).

Reading: with the standard identification, L(1) is the large Veblen ordinal; the repo
still does not claim the name, but `LV` is literally the large Veblen ordinal's standard
definition (least α with α = φ(1@α)), now proved equal to `longMinimum 1`.

## 4. Extension of the finitary notation (PROVED, `TransfiniteVeblenCodeFinite`)

* `fin_sec_eq`: `FiniteArityVeblen.Sec m f a = Sec m f a` (finite positions).
* `fin_V_eq`: finitary `V f [a_k,…,a_1] x` = transfinite `V f [(k-1,a_k),…,(0,a_1)] x`.
* `ofFin`: computable translation of `FiniteArityVeblenCode.Code`, dropping zero
  coordinates; `ofFin_spec` (normal forms and values preserved), `ofFin_less`
  (`less (ofFin a) (ofFin b) = FiniteArityVeblenCode.less a b` on normal forms).
* `diag_zero_eq_D_zero`: `Diag 0 = D 0`; `D_omega_eq_sec_omega`:
  `D ω (scale 0) 0 = Sec ω (ω^·) 1 0` (= SVO).

## 5. Open, in order

1. **Syntactic linearity.** `less` linear on `valid` codes by induction on size alone (no
   `eval`), as `FiniteArityVeblenOrder` does for the finitary codes. Expected shape: the
   uniform "first difference" characterization of the atom clause (here already cleaner
   than the finitary one: no padding, positions explicit). Not started.
2. **Target 2.** `InF5` (`DeepTermCompare5`) computes values with the finitary codes
   (`cv := FiniteArityVeblenCode.eval`). The next step is to re-target its normal-form
   function to `TransfiniteVeblenCode.Code` through `ofFin` (values agree by `ofFin_spec`)
   and then add copy heads with nodes under them, `om`, and the tapes of n pairs,
   whose values (A-R983, DeepPairs, DeepCalibration) climb to L(1). The value side now has
   a notation to land in; the term side (moves, limits, `cmp_rank`) was not attempted.
3. The well-foundedness transfer of A-R1001/A-R1015 style (call trees ⟹ WO of the
   notation) can now be stated up to L(1); not attempted.
