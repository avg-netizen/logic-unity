# A-R988, target 3 (draft) — does a ranked clean pattern have a certificate?

2026-12-14 · lane on the converse · Lean: `lean/LogicUnity/CrossRepo/ReflectionConverse.lean`
(361 lines, checked with `lake env lean`, no `sorry`, no `native_decide`, axioms at most
propext, Classical.choice, Quot.sound).

**Outcome.** None of (a), (b) in full, (c) in full. What there is: the converse has no
content without the well-order (PROVED); two natural constructions are refuted already at
rank ω² (PROVED); and the reason is a forced fact *below the root*, which tells what a
construction from ranks must do. A-R988 §6 has an error, corrected here (PROVED).

## 1. Paper: what the construction has to do

The brief's idea: points from ranks of related patterns, Act = lists arising this way. Two
things fix the shape of any such construction.

* `reflect` quantifies over **every** finite F below the top, not over the F that calls use.
  So the system must preserve every active list inside F, including lists that come from
  other patterns. A "local" system (only the facts of P at θ) fails in general: the copy
  sends P's facts to the facts of `M P` at the reflected points, so the system must contain
  the certificates of all descendants, coherently in one order.
* Systems are not closed under union (A-R988 §6), and there is no largest system. A greedy
  system defined by recursion on the top point (a list is active iff it reflects the active
  lists with smaller tops) is a system, but it does not contain every system: a larger Act
  means more lists to preserve. So "certificate in some system" is not reduced to
  "certificate in one canonical system". (Paper argument; not in Lean.)

**A forced fact below the root (the main observation).** Take two consecutive children i,
i+1 of the same parent p. Their triples are `[θp, θi, θ(i+1)]` and `[θp, θ(i+1), θ(i+2)]`.
Reflect the second one with F = {θp, θi, θ(i+1)}: h(θ(i+1)) = θp, and the first triple goes
to `[hθp, hθi, θp]`. So **θp is the top of a fact whose points lie below θp**. Iterating with
different F, θp is the top of such facts for first points cofinal below θp.

So a construction cannot give the base names points shared by all patterns and take the facts
from those certificates: every fact would then lie at or above θ3, and the root of a tree
with two leaves (rank ω²) needs a fact below θ3. Points "read off prefix ranks" are of this
kind (the base prefix is common to all patterns). Any working construction has to place
copies of configurations below the point of each parent, that is, points must depend on the
future of the pattern (its descendants), not only on its prefixes. This is the shape of
Carlson's ≤₁: the first point of a fact is a limit of first points of the facts it reflects.

## 2. Lean results

All in namespace `LogicUnity.CrossRepo.ReflectionCertificates.Converse`, for the `Sys`/`Cert`
of `ReflectionCertificatesClean.lean`.

| Statement | Status | Axioms |
| --- | --- | --- |
| `denseSys Ω`: on a dense linear order without end points, the strictly increasing lists (any step) are a system | PROVED | — |
| `dense_cert : Valid P → Cert (denseSys ℚ) P (fun n => (n : ℚ))` | PROVED | propext, choice, Quot.sound |
| `fact_head_room`: first point `a = xs[0]` of a fact, `xs[l] = b`, `a < b < top`, y below all of xs ⟹ ∃ z, y < z < a | PROVED | propext, Quot.sound |
| `twoLeaf_valid`, `twoLeaf_clean`, `twoLeaf_rank : HasRankRaw twoLeaf (ω ^ 2)` (via `raw_theorem_O`), `twoLeaf_ranked` | PROVED | propext, choice, Quot.sound |
| `twoLeaf_forced`: any `Cert S twoLeaf θ`, any S over any linear order ⟹ ∃ u < w < θ 3 with `S.Act [u, w, θ 3] 1` | PROVED | propext, Quot.sound |
| `twoLeaf_no_floor`: no certificate in a system whose facts all have points ≥ θ 3 | PROVED | propext, Quot.sound |
| `twoLeaf_no_translation`: no certificate of `twoLeaf` in any system over the ordinals whose step-1 triples are of the form `[ω^α, ω^α+ω^γ, ω^α+ω^γ·2]` | PROVED | propext, choice, Quot.sound |

`twoLeaf = base ++ [(0,1,2,3,4)/2, (0,1,2,3,4,5)/3, (0,1,2,3,5,6)/3]` = `pat` of a root with
two leaf children (checked by `decide`).

Readings:

* `dense_cert`: reflection is satisfiable for every valid pattern once the order is dense
  (with `extend_strictMonoOn`, a finite strictly monotone map extends to any finite set). So
  `clean_ranked_of_cert` draws all its force from `WellFoundedLT`, and the converse is a
  question about order types: the rank has to go into the well-order. With `rank_lt_top`
  (ReflectionRankBound, main thread), θ(top) > rank in any ordinal certificate.
* `fact_head_room`: over a well-order the first point of a fact is a limit.
* **Correction to A-R988 §6.** The translation system there is a system (the hand
  derivation looks right to me for one triple per first point and inner triples with
  smaller γ; not checked in Lean), but its claim "certifies trees of depth one (the k-th
  child at x+ω^(γ_k))" is false for two or more children. The third point of child k is the
  point of name i+1, which is the second point of child k+1, so `x+ω^(γ_k)·2 = x+ω^(γ_(k+1))`
  would be needed; and independently `twoLeaf_forced` needs a triple with top `ω^α`, which
  is additively principal and never `ω^α'+ω^γ'·2` (`omega_opow_ne_trans_top`). It certifies
  a root with one leaf child.

## 3. What blocks the rest

* (a)/(b) need an actual system for rank ω², not yet built. Hand attempts on ordinals below
  ω³ (paper only, not EXECUTED) fail at one point each time: an inner fact whose first point
  lies in the moved interval [x₀, x_l) is sent into the gap just below x₀, which must then
  contain limits above any finite set, so x₀ must be a limit of limits, and so on up the
  nesting. Getting this right for all F is the content of Carlson's patterns of resemblance
  (Theorem D, A-R03); for forests the expected route is still target 1, now with the
  constraint of §1 (facts ending at each parent point, cofinally).
* (c) in full (a ranked clean pattern with no certificate in any system) looks unlikely to
  be provable: if A-R651's I3 argument is right, finite configurations of I3 embeddings give
  certificates for all valid patterns, so a ZFC refutation would refute I3 (CONJECTURE; A-R651
  is unaudited).
* Proposed next step (CONJECTURE, untested): certificates for forests with Ω = ordinals,
  first points `θp` taken as limits of the tops of the forced facts, by recursion on the
  forest from the leaves, i.e. a transcription of Carlson's ≤₁ below ε₀ in which a
  fact `[θp, θi, θ(i+1)]` is read as "θp ≤₁-reflects the interval [θp, θ(i+1)) with θi sent
  to θp". `twoLeaf` is the first test.
