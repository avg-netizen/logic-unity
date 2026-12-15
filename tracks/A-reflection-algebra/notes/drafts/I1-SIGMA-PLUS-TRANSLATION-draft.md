# I-1 (Candidate A): translations are never suitable maps in D⁺; spacing is strict

2026-12-14 · Claude subagent (Lean) · draft, not filed. Continues A-R1014.

**Status.** Target 1 (the translation map τ) is **decided negatively for every
candidate**, not only the natural family. Target 2 (ExtSucc at u = a) is **not
reached**; the blocking lemmas are stated in §4.

Lean: `lean/LogicUnity/CrossRepo/SigmaPlusTranslation.lean` (456 lines, 20
theorems). It builds with `lake build LogicUnity.CrossRepo.SigmaPlusTranslation`
(3,618 jobs). Every reported theorem prints only `propext`, `Classical.choice`
and `Quot.sound`. There is no `sorry` and no `native_decide`.

Notation: an *overlap* is a high Σ₁⁺ map f : view(e) → view(c) of D⁺ that
fixes [0,a), with f(a) = e and f(e) = c. Every suitable fact
[a,a₁,e,e₁,c]/2 has one (`suitable_overlap`).

## 1. Results (PROVED, Lean)

* `stepOne_spacing`: a step-one fact [x₀,x₁,x₂]/1 has x₁ + (x₁ − x₀) ≤ x₂.
  This is the step-one form of `suitable_spacing`, via `shift_le`.
* `straddle_of_overlap`: for every p < a, an overlap gives y, v, w with
  p < y < a < v < w < e and Fact [y,v,w]/1. This is a step-one row that
  straddles the head.
* `overlap_strict_spacing`, `suitable_strict_spacing`: inside any (p, a)
  there is y with e + (e − y) < c.
* `overlap_spacing_lt`, `suitable_spacing_lt`: **e + (e − a) < c**. The
  spacing law of A-R1012 is therefore strict.
* `suitable_spacing_omega`: e + (ω^(ω+1) + (e − a)) < c. It combines the
  above with `suitable_head_ge_omega_pow` and `le_sub_of_dvd` (if b is
  additively principal and b ∣ a, then b ≤ a − y for every y < a). This is
  strictly stronger than spacing whenever e − a < ω^(ω+2).
* `translation_not_posMap`: let a < e and let c be any cap. Then no high Σ₁⁺
  map f : view(e) → view(c) fixes [0,a) and has f(a+ξ) = e+ξ for every
  a+ξ ≤ e.
* `not_suitable_translation_cap`: ¬ Fact [a,a₁,e,e₁, e+(e−a)]/2, for all
  a, a₁, e, e₁.
* `not_suitable_multiples`: ¬ Fact [a,a₁,a+a,e₁,a+a+a]/2. This covers the
  natural family a = ω^(ω+1)·k, e = 2a, c = 3a.
* `le_shift_of_cont`: suppose a Σ₁⁺ map is continuous at every
  non-successor point of (b,t]. Then f(b+ξ) ≤ f(b) + ξ on [b,t].
* `overlap_discontinuous`, `suitable_discontinuous`: every overlap map,
  hence the map of every suitable fact, is **discontinuous at some
  non-successor x with a < x < e**. That is, there is z < f(x) with
  f(y) ≤ z for all y < x.

## 2. The obstruction, clause by clause

Suppose τ (identity on [0,a), a+ξ ↦ e+ξ) were a high Σ₁⁺ map. Clip it at e.
This gives an overlap with cap d = e + (e − a). The following steps then
lead to a contradiction.

1. The cap row [a,e,d]/1 is a fact, because the overlap clips to a low map
   (`first_stepOne_of_overlap`). It is visible in the high view at d.
2. **Back clause, four times** (`extension_of_overlap`, with
   F = {q,a,e,d} ∪ K). Pulling back [a,e,d]/1 and its consequences gives
   y₁ < y₂ < y₃ < y₄ < a with [y₂,a,e]/1 and [y₁,y₃,y₄]/1.
3. The low map of [y₂,a,e]/1 fixes [0,y₂) and sends y₂ ↦ a. It carries
   [y₁,y₃,y₄]/1 to a row [y₁,v,w]/1 with y₁ < a < v < w < e.
4. **Forward clause of τ on that row** demands
   [y₁, e+(v−a), e+(w−a)]/1. Step-one spacing then requires
   e+(w−a) ≥ e+(v−a) + ((e−y₁)+(v−a)) > e + (e−a). But w < e forces
   e+(w−a) < e+(e−a). This is the clause τ violates.

Nothing here uses the shape of τ above a beyond f(a+ξ) = e+ξ at v, w and e.
The general theorem therefore uses only f(e) = c and monotonicity. It is a
law about all suitable facts, and τ is the case of equality that it
excludes.

**Consequence for A-R1014's remark.** Continuous limit answers would force
τ, and τ is impossible. So **every total legal graph through g₀ jumps at some
limit strictly inside (a,e)**. In the game form, the challenger defeats the
"answer every limit with the supremum" strategy for every candidate
(a,a₁,e,e₁,c). Existence, if it holds, needs discontinuous limit answers
below e.

## 3. What this does and does not settle

* It refutes the one-explicit-map route to existence, for all candidates.
* It does **not** refute existence. Candidates with
  c > e + ω^(ω+1) + (e − a) are untouched.
* It gives a new necessary invariant beyond A-R1012's list: strict and
  ω^(ω+1)-shifted spacing. Unlike the earlier invariants, it uses a
  forward-pushed step-one row, not only pullbacks of finite configurations.

## 4. Target 2: ExtSucc at u = a (not reached; CONJECTURE: undecided)

Question: if g₀ is legal and a₁ > a+1, is g₀ ∪ {(a+1, e+1)} legal? The
results of §1 do not bear on it. They constrain limit answers and the cap,
not the forced successor answer. Legality of the extension splits into two
sub-lemmas, and neither is available.

* **Back (successor-normal pullbacks).** For every finite F ∋ e, e+1, some
  back witness of g₀ must have h(e+1) = h(e)+1. Gap points of F that occur
  as x, x+1 must be sent to consecutive points as well. A pulled-back
  [y',w,a,a+1]/2 forces w = y'+1 by `map_succ`. g₀'s back clause gives h
  with h(e+1) = some w > a only.
* **Forward through a+1.** Every source row on [0,a] ∪ {a+1, a₁, e} that
  contains a+1 must map to a fact with e+1. g₀'s forward clause does not
  see rows through a+1. Example: a row [y, a+1, …] with y < a, whose map
  sends y ↦ a+1.

A proof would follow from the general lemma "every legal graph has
successor-normal back witnesses, and forward rows through u+1 reduce to rows
through u". A refutation needs explicit D⁺ structure near a (for example a
wave at e with no wave at a, while g₀ stays legal). Neither is in reach
without computing D⁺ at heads ≥ ω^(ω+1). No bounded computation with a
halting condition was identified, so none was run.
