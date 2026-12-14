# I-1 (Candidate A): the Σ₁⁺ reflection diagram D⁺ and its suitable overlap

2026-12-14 · Claude subagent (Lean and paper) · draft, not filed

**Status.** Step 1 is PROVED in Lean: D⁺ is an `ImageSys` with no seed.
The target, a suitable five-entry step-two fact in D⁺, is **not decided**.
What is PROVED (Lean) is an obstruction below a stated bound: the head of
any suitable fact is a nonzero multiple of ω^(ω+1). Gemini's three
specific first-wave claims are refuted, two of them in Lean. Standard
axioms throughout, with no `sorry` and no `native_decide`.

Lean: `lean/LogicUnity/CrossRepo/SigmaPlusDiagram.lean`, `…Interp.lean`,
`…Laws.lean`, `…Overlap.lean`, `…Nest.lean` (1,967 lines). All build with
`lake build` (3,616 jobs) and every main theorem prints only `propext`,
`Classical.choice` and `Quot.sound`.

## 1. Definition

A **Σ₁⁺ map** `PosMap R₀ R₁` is a strictly increasing `fn` with two
properties. It carries rows forward. And for every finite set F of target
points there is `h` that is order-preserving on F, sends each range
point in F to its preimage, and pulls every row inside F back to a row.
For shaped data (strictly increasing rows of bounded step, as in every
view here) this is exactly the reflection of positive existential
formulas with source parameters. The pins become equality atoms with
parameters, and a positive quantifier-free matrix is a disjunction of
conjunctions of order, equality and row atoms.

D⁺ uses the same two-phase recursion on the top as
`ReflectionDiagramRecursion`. Step one uses low views. Higher steps use
high views, and the high view shows the step-one facts at its own cap.
The elementary embedding is replaced by a pinned `PosMap`
(`fact_iff_candidate`).

## 2. Step 1: D⁺ is an ImageSys (PROVED, Lean)

* `system : Sys Ω`. Reflection comes from `PosMap.back` (`back_ambient`).
  The pointer comes from forward transport of the step-one row visible at
  the high cap.
* `clip`: a high map restricted to `[0,t]` for any source point `t`, in
  either view. This needs no relativization of formulas, only a finite
  pullback with the cap `f t` added to the test.
* `singleton : SingleInterp system` and `imageSystem : ImageSys Ω`, ported
  from the full-diagram proof.

So Gemini's claim that the certificate calculus needs only Σ₁⁺ is
confirmed in this form. The overlap-to-forest route also carries over (§5).

## 3. Laws of D⁺ (PROVED, Lean, `…Laws.lean`)

* `map_zero` and `map_succ`: every Σ₁⁺ map of ordinal views fixes 0 and
  satisfies f(u+1) = f(u)+1.
* `fact_head_dvd`: the head of every fact is a nonzero multiple of ω.
  `fact_top_ge`: every fact's top is at least ω+2.
* `wave_omega`: `[ω, ω+1, ω+2]/1` is a fact.
* `not_fact_omega_two`: `[ω, ω+1, ω+2]/2` is **not** a fact. The high view
  at ω+2 shows the wave at its cap, and the pin ω+2 ↦ ω would need a
  step-one fact ending at ω. **This refutes** the memo's "wave 1 includes
  both [ω,ω+1,ω+2]/1 and /2"
  (`2026-12-14-i1-sigma-stratification-of-imagesys.md` §2).
* `preemption` (D⁺ form of Gemini's terminal-wave preemption, here
  proved): the head a of a nonterminal fact of step ≥ 2 is the top of
  facts [y, z, a]/2 whose heads y are cofinal below a.
* `dvd_mul_omega_of_cofinal`: if b > 0 and multiples of b are cofinal
  below a, then a is a multiple of b·ω.

## 4. The target: an obstruction below ω^(ω+1) (PROVED, Lean)

Take a suitable fact S = `[a, a₁, e, e₁, c]/2` with witness f: it fixes
everything below a, and sends a ↦ e, a₁ ↦ e₁ and e ↦ c.

1. `suitable_cofinal`: clipping f at a₁ gives `T = [a,a₁,e,e₁]/2`.
   Pulling T back along f gives facts `[y, z, a, a₁]/2` ("members")
   with y cofinal below a.
2. `Nest k t`: t = (p,p₁,q,q₁) is a four-entry step-two fact, and for
   k > 0 it contains a `Nest (k−1)` strictly inside (p, q). A nest is a
   finite positive configuration (`Nest.witness`), so Σ₁⁺ maps transport
   it (`Nest.pull`).
3. `Nest.head_dvd`: the head of a `Nest k` is a multiple of ω^(k+2). The
   head's own map fixes everything below p and sends p ↦ q, so the inner
   nest is pulled back cofinally below p. Then apply §3.
4. `suitable_nests`: nests of every depth lie cofinally below a. A nest
   headed by a member is pushed strictly below a by pulling it back over
   the overlap itself (e ↦ a, so a₁ goes below a).
5. `suitable_member_dvd`: a member y heads nests of every depth (step 4,
   applied above y), so ω^k divides y for all k, hence ω^ω divides y
   (`opow_omega_dvd`).
6. `suitable_head_ge_omega_pow`: a is a limit of members, so **ω^ω·ω =
   ω^(ω+1) divides a, and ω^(ω+1) ≤ a**.

On the way: every nonterminal four-entry head is a multiple of ω²
(`nonterminal_head_dvd`), and the first bound ω⁴ ≤ a
(`suitable_head_ge`) is subsumed.

This **refutes** the memo's conjectured threshold ω^ω and its proposed
first overlap (ω^ω, ω^ω·2, ω^ω·3): the head must be a multiple of
ω^(ω+1).

**Why the method stops here.** Every pullback moves a *finite*
configuration. A point pulled below a member inherits one finite nest
depth, never all of them, so this argument cannot place a below
ω^(ω+1)·2 or show that members are limits of multiples of ω^ω.

## 5. Step 3: what one suitable fact gives (PROVED, Lean, `…Overlap.lean`)

* `first_stepOne_of_overlap`: `[a, e, c]/1`, by clipping at the cap into
  the low view.
* `extension_of_overlap`, `stepOne_clique_of_overlap`: an infinite
  step-one clique below a.
* `all_clean_forests_of_suitable`: one suitable fact of any width
  certifies `pat F` for **every forest F** (Clean certificates in D⁺).
  This goes beyond the two-leaf tree.
* `suitable_five_core`: `[a, a+1, e, e+1, c]/2`.

Patterns beyond Clean forests would need certificates in which the
image axiom is actually used. The axiom holds in D⁺ (§2), but no
certificate is built here.

## 6. Paper only (hand arguments, not in Lean)

* **First waves.** Below ω², D⁺ consists exactly of the waves
  [ω·n, ω·n+1, ω·n+2]/1, n ≥ 1. Any other candidate either has a source
  that misses a wave the target shows, or has a head ω·n whose own wave
  cannot be pulled back above ω·(n−1)+3. Also [ω², ω²+1, ω²+2]/1 is a
  fact, and **[ω², x, ω²+3]/2 is a fact** for x = ω²+1 and ω²+2: the
  target shows only waves, which are pulled back cofinally below ω².
* Hence the memo's `[ω², ω²+1, ω²·2]/2` (§3 point 2) is **not** a fact.
  The target ω²·2 shows the step-two row [ω², ω²+1, ω²+3]/2, and no
  step-two row has its top below ω².
* **Monotone positive theory.** For x < y the view V_x is a substructure
  of V_y, so the parameter-free positive theory of V_x grows with x. It
  is a set of sentences from a countable language, so it is eventually
  constant. Order-definable derivative predicates, which drive the
  full-FO obstructions (θ = ω^(ω+ω), G35/G38), are not positive. The
  x ↦ x+τ hull trick also does not apply. So the full-FO obstruction
  route does not transfer. That is a reason the question is open, not
  evidence that an overlap exists.

## 7. Open

* Existence of a suitable fact in D⁺ (CONJECTURE: undecided either way
  here). A construction would need either a condensation theorem for D⁺
  or an explicit self-similar segment with a map that moves the whole
  interval [a, e] into [e, c]. Neither is attempted.
* A sharper lower bound needs an invariant beyond finite-depth nests.
