# E closure through least realizations: the route is the split of A-R1540; under (a), hypothesis (b) is needed only at limits of points that reach them

22 December 2026 01:48 CST · Fable 5.2 lane `e-least-copies` · [Lean] where marked, [hand] elsewhere · Components 3, 6, 9 · CLOSURE on E · module `lean/LogicUnity/CrossRepo/RoadELeast.lean` · **No decision on S = C. (a) is neither proved nor refuted.**

Notation of [E-RESIDUAL.md](../../claude-2026-12-22/E-RESIDUAL.md): S = `(iterCore hreg 1).1`, C = `coreLimit hreg`. (a) = every realizable demand has a pointwise-least realization; (b) = every point below S is a coordinate of one.

## 1. Audit: what the repository already has

The route "least realizations ⇒ closure" is not new. It was the first route tried on E (17–19 December, A-R1520 to A-R1619) and it stopped at two open statements. It is not dead; it was left for the gap geometry.

- **(a) ∧ (b) ⇒ S is a core point is already [Lean]:** `JointPinsCoreLocation.core_of_pl` (A-R1520), with exactly the argument of E-RESIDUAL (diagram of F plus the witnesses, least realization). The diagram of a finite set is a finite demand there (`Finset.univ.filter` over all `RowReq (k+1)`: rows of every width up to the number of points, and a row on k+1 points has width at most k).
- **(a) was already removed from the second half** (A-R1540, `JointPinsStageOne`): with S_min the bound of the tops of coordinatewise-minimal realizations, S ≤ S_min ≤ C, `S = C ↔ S = S_min ∧ S_min = C` (`stageOne_eq_coreLimit_iff_split`), `PinnedDown S_min → S_min = C` (`core_of_pinnedDown`), and (a) is used only for S = S_min (`stageOne_eq_coordMinBound_of_plAll`). `PinnedBelow p` (p is the least value of a coordinate of a demand) replaces "coordinate of a pointwise-least realization".
- **(a) for all realizable demands: neither proved nor refuted anywhere.** Proved for classes only: width-zero demands (`JointPinsCoreHardWalls.widthZero_pointwiseLeast`, by closure under pointwise minimum, A-R1534), the class `BlockSerial` (A-R1543), the shift demand and the ε₀ pin demands (A-R1606). `exists_incomparable_coordMinimal_of_stageOne_lt_coordMinBound` (A-R1584): if S < S_min, some demand has two incomparable minimal realizations. The counterexample of A-R1806 ("no pointwise-least chart") lives in the dyadic chart calculus, not in E; the note says so.
- **(b):** points below ε₀ are coordinates of pointwise-least realizations (`exists_pointwiseLeast_coord_of_lt_eps0`, A-R1584); ε₀, ε₀·q, ε₀·ω, ε₀·ω+1, ε₀·ω+2 (`eps0PinDemand_pointwiseLeast`, `shiftDemand_pointwiseLeast`, A-R1606); every point below (ε₀·ω+3)·ω is pinned with a witness below (`LowerCut ((ε₀·ω+3)·ω)`, A-R1606). Nothing above. The least unpinned point, if any, is a limit (`JointPinsGlobalNoMove.exists_least_unpinned_of_coordMinBound_lt_coreLimit`).
- **Where the route stopped.** A-R1604 reduced the closure to (P) every point below S is pinned and (L) fixed prefixes of rows can be lowered; both are proved through (ε₀·ω+3)·ω (`lowerCut_eps0_mul_omega_add_three_mul_omega`, A-R1606) and nowhere above. A-R1613 [hand]: the response axioms alone allow gaps (two positive structures with one extra relation), so a proof must use structure specific to E at unpinned points. After that the work moved to thresholds and the gap geometry (A-R1616, A-R1619, A-R1674, A-R2375).
- `JointPinsCoreHardWalls` has its own copies of `PosDemand`, `Realizes`, `PointwiseLeast` (it does not import `JointPinsCoreLocation`); its theorems are about those copies.

## 2. What is proved here [Lean]

`PosMap G h`: h is strictly increasing on the finite set G and sends rows on G to rows. `Pin p`: some finite V ∋ p has no positive map lowering p; `pin_iff_pinnedBelow : Pin p ↔ PinnedBelow p`.

**(i) Of (a), the closure uses only copies below the identity, and those are necessary.** `Low s`: every finite G has a positive map h with h p ≤ p and h p < s on G.
- `low_of_core : Core s → Low s`; `core_of_low : (∀ p < s, Pin p) → Low s → Core s`; `core_iff_low`.
- `stageOne_eq_coreLimit_iff_low : (∀ p < S, Pin p) → (S = C ↔ Low S)`; `low_of_stageOne_eq_coreLimit : S = C → Low S` with no hypothesis.
- `low_stageOne_of_plAll : PLAll → Low S`, and `stageOne_eq_coreLimit_of_least : (a) → (b) → S = C` (the statement of E-RESIDUAL, one line from the above).

So given pinning, (a) enters only through `Low S`, and `Low S` is equivalent to the closure. This is A-R1540's S = S_min in other words; the proof here is direct (no S_min, no merge of demands). Consequence for the route: **given (b), proving (a) is at least as hard as the closure, and a failure of full (a) with `Low S` intact would not touch the closure.**

**(ii) Under (a), hypothesis (b) can fail first only at a limit of points that reach it.** `Meet`: below every positive map g of a finite set there is a positive map m with m ≤ g and m ≤ identity (`meet_of_plAll : PLAll → Meet`). `SelfReach q`: q is not least and {r < q : Reach r q} is cofinal in q.
- `pin_of_not_selfReach`: assume `Meet`, every p < q pinned, q not a core point, and some a < q with no r in (a, q) reaching q. Then q is pinned.
  Proof: let c be the least point above q not reached by q and F a test below c without response. Take G = F ∪ {q, a} ∪ pins of F ∩ q and of a. If some positive map lowered q, `Meet` gives m ≤ identity with m q < q; m fixes F ∩ q and a. Not all of F goes below q (that would be a response), so some x in F with q < x < c has m x ≥ q; the row Reach q x gives Reach (m q) (m x), hence Reach (m q) q with a < m q < q.
- `pinDown_of_meet`, `core_of_meet_low`, and at the first stage
  **`stageOne_eq_coreLimit_of_selfReach : PLAll → (∀ q < S, SelfReach q → Pin q) → S = C`** (also with `PinnedBelow`).

The known instance is ε₀·ω: the points ε₀·n reach it (`JointPinsEps0MulOmega.reach_eps0_mul_omega`), and it is pinned by the shift row (A-R1606). Whether it is the first such point was not checked. Every start of a shift row is such a point (`JointPinsCoreHardWalls.tri_start_limit_reach`).

**(iii) Closure under pointwise minimum: two row forms, from the general laws alone.** `E_flat_meet`: two instances of a row of width zero, or of a row `E 1 (p,b) (p,c)` with a fixed first pin, have their pointwise minimum as an instance. `Flat.realizes_min`, `Flat.exists_pointwiseLeast`: every realizable demand whose rows are all of these two forms (any number, any interleaving) has a pointwise-least realization. Width zero was known (A-R1534, for the other copy of the definitions); the width-one form is new.

## 3. (a): the exact step where closure under pointwise minimum stops [hand]

For instances (x,y), (x′,y′) of one row of width n, a response for the mixed row (x∧x′, y∧y′) must send y∧y′ᵢ ↦ x∧x′ᵢ for all i < n at once and stay below x∧x′ₙ. The response of the first row pins yᵢ ↦ xᵢ and says nothing about its values at y′ᵢ; composing the two responses pins nothing (`E.comp` needs y = x′). The laws give the mixed row exactly when: one instance is below the other on all pins and the bound (`E.weaken` on the roof); n = 0 (`Reach.lower`); n = 1 with a fixed first pin (the old response already fixes everything below the pin). First cases not covered:
- two fixed pins, `E 2 (p₀,p₁,b) (p₀,p₁,c)` against `E 2 (p₀,q₁,b′) (p₀,q₁,c′)` with q₁ < p₁ < b ≤ b′: needs the second pin lowered inside the first row. That is (L) of A-R1604, open above (ε₀·ω+3)·ω;
- one moving pin, `E 1 (a,b) (a₂,c)`: needs a joint response. For the shift demand alone the least realization exists for a different reason (the row of one instance reflects the other instance below its own start); this does not extend to demands with several rows.

No counterexample: on the classified part (roofs up to ε₀·ω) every row is a fixed prefix with a point in (last pin, bound] reaching the roof, and that form is closed under pointwise minimum.

## 4. Not done

- (a) proved or refuted. Not attempted beyond §3: `Low S` already equals the closure under pinning, so a soft proof of (a) would be a soft proof of the closure.
- (b) at limits of points that reach them. Under `Meet`, a first unpinned such q is moved by every lowering map to a point r < q reaching q, the map fixes lh(q) [hand, same argument: otherwise composing with the response of Reach r · gives a response for the test]; I found no row that separates q from all such r by the general laws. At ε₀·ω the separating row is the shift row, proved from the classification.
- Whether `Meet` or (a) holds for demands that need points above ε₀·ω.
- No use was made of the gap geometry (A-R2375, Dot's memos) or of the I side.

## 5. Is the route alive

As a way to decide the closure: no more than before. It is the split of A-R1540, and its first half (`Low S`) is the closure itself once points are pinned. What it gives is a second exact form of the residual: **(1) `Low S`; (2) every q < S that is a limit of points reaching q is pinned.** Under (a), (2) alone suffices. (2) is a statement about single points with a known first instance and a candidate mechanism (a moving row starting at q); it has not been stated before in this form.

## Build

`lake build LogicUnity.CrossRepo.RoadELeast`: `Build completed successfully (3922 jobs).` 16 `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`. No `sorry`, no `native_decide`, no new axioms. Log: `build.log`; fast check: `check2.log`. Imports only `JointPinsStageOne`.
