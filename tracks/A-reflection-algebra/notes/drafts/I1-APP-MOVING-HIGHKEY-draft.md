# The HighKey half from Laver-table combinatorics (draft)

2026-12-15 · Claude subagent (HighKey lane). Continues A-R1067/A-R1070.
Lean: `lean/LogicUnity/CrossRepo/AppMovingHighKey.lean` (built, 3,682 jobs; no `sorry`,
no `native_decide`; axioms propext / Classical.choice / Quot.sound).

**Outcome: halted at an exact blocking lemma.** The antitone law is neither proved nor
refuted. It is now exactly one closed Π⁰₁ statement about the finite Laver tables,
`UChainPeriods`. HighKey well-foundedness implies it, and so does ValBlock. Separately, the
antitone law does not give `BandWF 0` from the transport laws used so far.

## PROVED (Lean)

1. **Square law.** `antitone_iff_sqLaw`: `∀ s k y, e_(s+k) y ≤ e_s y` holds iff
   `SqLaw t_s` holds for every transition word, where `SqLaw a := ∀ y, act(a·a) y ≤ act a y`.
   Two cases are automatic: on the image of `a` the two sides are equal (`sq_on_image`), and
   below `crit(a·a)` the law holds (`sq_below`). The content is in the non-image points.
2. **Square law ⟺ periods** (canonical algebra, any `H`). For terms `a`, `b`,
   `action_le_iff_periods` says: `(∀ y, act b y ≤ act a y)` iff `π_n(a) ≤ π_n(b)` at every
   level `n`. Here `π_n` is the literal `FirstHit` period in `A_n`. The key step is
   `le_action_iff`: `n ≤ act a y` iff `π_n(a) ∣ 2^y`.
3. **`antitone_iff_uChain`.** The antitone law holds iff `UChainPeriods`:
   `∀ s n, π_n(u_(s+2)) ≤ π_n(u_(s+3))`, where `u_(s+3) = u_(s+2)·u_(s+2)` (`uL`). This
   statement contains no totality hypothesis.
   At the generator, `sqLaw_generator_iff` gives `SqLaw j` iff `GenPeriods`, i.e.
   `π_n(1) ≤ π_n(2)`.
4. **HighKey ⇒ bands ⇒ antitone.** `bandWF_of_highKey`: send a band-`b` point `(s,x)` to its
   dyadic copy `(s, railCap(b+1) s, 2^x)`. This copy is a HighKey on rail `b+1`, and DLim maps
   into NumLess (`topIter_eq_iterate`, `step_iterate_succ`). From this follow
   `antitone_of_highKey`, `uChain_of_highKey` and **`uChain_of_valBlock`**. So
   `UChainPeriods` is a necessary condition for the whole A-R1070 route.
5. **The transport laws do not give band 0** (`transport_laws_insufficient`). Take
   `dbl s x = x` for `x < 2^(s+2)` and `2x` otherwise. It is strictly monotone, fixes
   everything below the pivot, satisfies the κ-shift with `κ_m = 2^m`, intertwines
   (`e_(s+k+1)∘e_s = e_s∘e_(s+k)`) and is antitone. Yet `(s, 2^(s+2)+1)` descends forever
   inside band 0: the bottom gap recurs at every stage.
   Scope: `dbl` is a transport system, not an `EmbeddingAlgebra`; the naive extension
   `M_c` fails left distributivity. So the step antitone ⇒ BandWF needs something beyond the
   identities in `AppMovingCapWF`: a chart, or iterability-type information.

## EXECUTED (Python, scratch; finite with a target and a size limit)

- **General square law:** `π_n(a⋆a) ≥ π_n(a)` holds for every `a ∈ A_n`, `n ≤ 11`. In
  particular `UChainPeriods` and `GenPeriods` hold for `n ≤ 11`.
- **No weaker variants hold.** `π(a⋆b) ≥ π(a)` fails in general, as do its versions for
  `b ≤ a`, `b ≥ a`, `π(b) ≥ π(a)`, and for `a+1` against `a`.
- **Periods of `u_2, u_3`** for `n = 1..11`: `u_2` has 2,4,4,4,8,16,16,…; `u_3` has
  2,4,8,16,16,…. So `e_0(2)=4=κ_3`, `e_0(3)=5=κ_3+1` (no bottom gap at stage 0, band 0), and
  `e_1 ≤ e_0` wherever it is computable.
- **Limit:** `u_4` is the top element of every computable table (κ₄ is astronomical). So
  every instance `s ≥ 2` is out of reach, and no finite computation can decide either claim.

## Hand argument (not Lean): the square law under I3

Let `j : V_λ → V_λ` and `α < λ`, and let `ξ` be least with `α < j(ξ)`. Then
`σ := sup j"ξ ≤ α`. Elementarity gives `j(σ) = sup j(j)"j(ξ)`, and `α < j(ξ)`, so
`j(j)(α) < j(σ) ≤ j(α)` when `α ∉ ran j`. On `ran j` the two sides are equal.

So under I3 the square law holds for every `a ∈ A_j`, and `UChainPeriods` and `GenPeriods`
are true in every `A_n`. The argument needs ordinals strictly between consecutive critical
points; I found no finite analogue.

Recollection, not checked (no network): `π_n(2) ≥ π_n(1)` is one of the Laver-table
statements whose only known proof uses I3 (Dehornoy, *Braids and Self-Distributivity*,
ch. XIII). If so, the general square law is at least as hard. Whether the `u`-chain instance
`UChainPeriods` is easier is open.

## Partial structure (hand)

The left translation `x ↦ a⋆x` is an LD isomorphism `A_t ≅ R_a`, where `2^t = π_n(a)`, and
`c = a⋆a` acts on `R_a` as `ā = a mod 2^t` acts on `A_t`. It follows that
`π_n(a⋆z) ≥ π_t(z)` for every `z`, equivalently
`ℓ^a∘ℓ^(a⋆z) = ℓ^z∘ℓ^a` on `ℓ = log π`. For `z = a` this only gives the image identity
again. A minimal counterexample to the square law has `ℓ^c(n) = t−1`, `ℓ^a(n) = t`, with
`t−1 ∉ ran(act a)`. That is consistent with every identity used here.

## Blocking lemma

`UChainPeriods` (equivalently: the antitone law). It is necessary for HighKey, for ValBlock
and for Dot's root accessibility. Even with it, band 0 needs a non-transport input.

On HighKey ⇒ full block (the LowKey lane's question): no route found. The obstruction above
already sits inside HighKey (band 0 of the dyadic copies).
