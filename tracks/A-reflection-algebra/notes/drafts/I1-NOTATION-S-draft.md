# I-1 component 6: the finitary Veblen notation is exactly S, linearly ordered by syntax; sup InF2 = sup InF3 = Γ₀

2026-12-14 · Claude subagent, component 6 lane (comparison and notations), on top of
A-R998 (`FiniteArityVeblenCode`) and A-R1001 (`DeepTermCompare3*`). Candidate A only.
Closes the three targets of Gemini's memo
`_Inbox/gemini/logic-unity/processed/2026-12-14-i1-a-r998-inf2-supremum-and-svo-surjectivity.md`
and A-R1001's open item 7.
Grades: PROVED (kernel-checked here), EXECUTED (a check that was run), CONJECTURE.

## Files

All four files are new. No existing file was edited; none is in `Imports.lean`. Base: `f679f11`.

| File | Lines | Content |
|---|---|---|
| `lean/LogicUnity/CrossRepo/FiniteArityVeblenSurj.lean` | 280 | normal-form theorem for `V f l x`; surjectivity of `Code` onto S; order isomorphism |
| `lean/LogicUnity/CrossRepo/FiniteArityVeblenOrder.lean` | 1063 | `less` is a strict linear order on `valid` codes, proved without ordinals |
| `lean/LogicUnity/CrossRepo/DeepTermCompare2Sup.lean` | 226 | sup of `InF2` = Γ₀ |
| `lean/LogicUnity/CrossRepo/DeepTermCompare3Sup.lean` | 176 | every `InF3` value < Γ₀; sup of `InF3` = Γ₀ |

**Check.** `lake build` of the four modules completes (3,393 jobs). `lake env lean` on each
file gives no error and no warning. No `sorry`, `admit` or `native_decide`. Every
`#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`.

## 0. Summary

| # | Statement | Grade |
|---|---|---|
| 1 | `exists_nf`: for normal `f` with `0 < f 0`, every `α ∈ range f` that is not a fixed point of the `k`-coordinate diagonal is `V f l x` with `l.length = k` and every coordinate and `x` below `α` | PROVED |
| 2 | `surj`: every ordinal below `smallVeblenOrdinal` is `eval c` for a `Good` code `c`. Hence `range_iff` (values of normal forms = `Iio S`), `existsUnique`, and `orderIso : {c // c.Good} ≃ Iio S` with `less` ↔ `<` | PROVED |
| 3 | `less_irrefl` (all codes), `less_asymm`, `less_trichotomy`, `less_trans` (valid codes), packaged as `less_linear` and an `IsStrictTotalOrder` instance. Induction on `sizeOf`; no `eval`, no ordinal | PROVED |
| 4 | The dependency closure of `less_linear` (3,759 constants) contains no `Ordinal.*`, `Cardinal.*` or `FiniteArityVeblenCode.eval` constant. Control: the closure of `less_spec` does | EXECUTED (meta-program, scratch file; not kept) |
| 5 | `InF2_lt_gamma0`, `cofinal`, `sup_eq_gamma0`: every `InF2` value is below Γ₀, the explicit items `tt n` are cofinal, `⨆ InF2 = Γ₀` | PROVED |
| 6 | `InF3_lt_gamma0`, `sup3_eq_gamma0`: the upper half A-R1001 left open; with `pend_sup`, `⨆ InF3 = Γ₀` | PROVED |
| 7 | The order proof of item 3 formalizes in RCA₀ | CONJECTURE (paper reading in §2; not formalized) |

## 1. Surjectivity onto S (`FiniteArityVeblenSurj`)

**General law (`exists_nf`).** Induction on `k`, for all normal bases at once. For `k = 0`, `α = f x`
and `x < α` because `α` is not a fixed point of `f`. For `k + 1`, let `P b` be "`α` is a fixed
point of the `k`-coordinate diagonal of `Sec k f b`". By `mem_range_finiteVeblen_leading` (and
Mathlib's `mem_range_veblenWith` at `k = 0`) we have `range_sec_iff`: for `a ≠ 0`,
`α ∈ range (Sec k f a) ↔ ∀ b < a, P b`. Take `a = sInf {b | ¬ P b}`. The set is nonempty because
`α ∈ range (Sec k f (α+1))` would give `α + 1 ≤ α`. Then `α ∈ range (Sec k f a)`. Also `a < α`:
`a ≤ Sec k f a 0 ≤ α`, and `a = α` would make `α` a fixed point of the `(k+1)`-diagonal.
Moreover `¬ P a`, so recursion at `k` over the base `Sec k f a` gives the remaining coordinates.

This is the maximal-coordinate argument of Gemini's memo, with "least `a` where the
fixed-point condition fails" in place of "supremum attained": continuity is not needed,
because the range characterization is already an intersection over all `b < a`.

**Codes (`surj`).** Transfinite induction on `α < S`. A non-ε-number is a Cantor node, as in
`surj_L2`. Now let `α` be an ε-number with `α < svoStep d`. Then `α` is not a fixed point of the
`(d+1)`-diagonal of `ω^·` (`not_fixedAt_of_lt_svoStep`): otherwise `α ∈ range (Sec d F 1)` by
`fixedAt_of_lt`, so `svoStep d = Sec d F 1 0 ≤ α`. `exists_nf` gives coordinates. Some
coordinate is nonzero (else `ω^x = α = ω^α` with `x < α`). Strip the leading zeros (`V_pad`) and
code the coordinates and the argument, all below `α`, by induction.

## 2. The syntactic linear order (`FiniteArityVeblenOrder`)

The order lemmas take the Boolean `valid` (not the semantic `Good`) as hypothesis. The only
inputs are the defining equations of `less`, `valid`, `firstDiff`, `cut` and `efun`.

**Uniform clause (`char`).** Pad both coordinate lists with leading zeros to a common length `N`
(`pad`). Let `k` be the first index where they differ (`FD`, unique, `exists_fd`). On valid
atoms `A = atom M y`, `B = atom L x`:
* if `less (P k) (Q k)`: `A < B` iff every padded left coordinate after `k`, and `y`, is `< B`;
* otherwise: `A < B` iff `A < d` or `A = d` for some padded right coordinate `d` after `k`, or
  for `d = x`.

The three length cases of `less` (shorter / same length / longer) all fall under this shape.
The exact test `efun` drops out (`r3_reduce`): if `A` equals a component of `B`, then
`less A B` already holds by `valid B`. Zeros from padding are harmless on both sides.

**Asymmetry and trichotomy (`at_main`).** A joint induction on `sizeOf a + sizeOf b`. In the
atom case, orient by the first difference (`atom_core`). For trichotomy, if the left rule fails,
some left component `c` has `¬ c < B`; then by induction `c = B` or `B < c`, and either gives
`B < A` by the right rule. Node cases use the Cantor clauses, plus the exclusion
`¬(atom e ∧ n = 1 ∧ r = 0)` in `valid`.

**Transitivity (`trans_main`).** Induction on `sizeOf a + sizeOf b + sizeOf c`. Seven of the
eight atom/node shapes reduce to one induction call on components. For three atoms
(`tr_atoms`) there are six cases: equal lists on the left or on the right (`tr_eqAB`, `tr_eqBC`),
and the four orientations of the two first differences `i`, `j` (`tr_3a`–`tr_3d`). In each
case the first difference `k` of `A`, `C` is located relative to `i`, `j`. Then every needed
component inequality is one induction call on a triple with a strictly smaller sum. The
key size fact: when `A < B ≤ c` with `c` a component of `C`, the call is `(A, B, c)`, never
`(b, B, C)` with `b` a component of `B`, which could be larger than `A`.

**RCA₀ reading (item 7, CONJECTURE).** The statements are Π⁰₁ in the codes. The induction is on
`S` for a formula that quantifies only over codes of size `< S`, so it is bounded. Every step
unfolds the computable `less`/`valid` once. That is the shape RCA₀ (even IΔ₀ + exp) can carry
out. It has not been checked against a formal RCA₀ derivation. Lean's `Classical.choice`
enters only through tactics (`by_contra`, `Nat.find`) on decidable propositions.

Well-foundedness of `less` is **not** addressed syntactically. It remains the strength-bearing
statement (A-R992, A-R1001).

## 3. Suprema of the deep-term fragments

**`InF2` (`DeepTermCompare2Sup`).** Upper half: structural induction carrying "value < Γ₀"
for every term, and "operator parameters < Γ₀" for forests (`FOp.Below`). A unit value is
`stepAt o c x = φ_o(ι_o(x) [+ ω^c])` with `o ∈ {1, 2, ω^v}`. Here `ι_o(x) ≤ x + 1` (`iota_le`,
from `iotaAt_spec`), and Γ₀ is closed under `+`, `ω^·` and binary `φ` (`TrackA.MarkerBound`).
Lower half: `tt 0 = node nil nil`, `tt (n+1) = unit nil (mark nil (node nil (tt n)))`. Then
`val (tt (n+1)) = φ(ω^(ω^(val (tt n))), 0)` (`val_tt_succ`, via `least_pow` and `least_form`),
so `(φ(·,0))^[n] 0 ≤ val (tt n)` and `lt_gamma_zero` gives cofinality.

**`InF3` (`DeepTermCompare3Sup`).** The same induction on the operators `Q`, `T`, `P`
(level, threshold, index all < Γ₀; `cmax`, `natC`, `pred1` preserve this). With `pend_sup`,
`⨆ InF3 = Γ₀`. This moves item 7 of `I1-DEEP-TERM-COMPARE-3-draft.md` from CONJECTURE to PROVED.

## 4. What this changes, and what is next

* Component 6: the notation of A-R998 is now a full notation system for S: onto, unique
  normal forms, decidable validity, and a comparison that is linear by syntax. In particular,
  "`less` is a linear order" no longer depends on ordinal semantics.
* The deep-term fragments without copy heads stop at Γ₀ exactly (both `InF2` and `InF3`). Reaching S
  needs copy heads `B d`, d ≥ 2 (`I1-DEEP-TERM-COMPARE-3-draft.md` §5). That is the Rₙ /
  copy-head direction, not taken here.
* Possible follow-ups: an executable `#eval` cross-check of `less` against `cmp` on
  random valid codes is redundant now. A syntactic proof that `valid` is closed under
  `plus`/`phiAt` would let the deep-term normal forms be checked without `eval` as well.
