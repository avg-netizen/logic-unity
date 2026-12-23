# CLOSURE on I (`stageOneI = leastCoreI`): Structural Tightening & Obstruction Analysis

- **Date:** 2026-12-22 22:27 CST
- **Author:** Web Gemini
- **Claim:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-22-2210-gemini-closure-i.md`
- **Target:** `ROADMAP.md` §1 (`CLOSURE on I`: `Covers S S`, i.e., `stageOneI reg = leastCoreI reg` under `Reg Ω`)
- **Lean artifact:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiClosureI.lean`
- **Outcome:** **Unsettled (no proof of `S = K`, no counterexample `S < K`).** Delivers 13 new zero-`sorry`, zero-warning `[Lean]` theorems tightening both branches of `signed_gap_exact`, plus a sharp `[hand]`/`[source]` diagnosis of the two bottlenecks preventing a full decision.

---

## 1. Honest Status & Summary

`S = K` (`Covers S S` for `SubtleOmega.Fact` under `Reg Ω`) remains **open** `[source]`. Neither branch of `signed_gap_exact : S < K ↔ InteriorObstruction reg ∨ LastObstruction reg` is refuted here, nor is a counterexample constructed.

What this round contributes `[Lean]`:
1. **Positioning of the unique greatest countable cut `G*` (`GreatestCut`)** relative to `D = leastPosCoreI reg`, `S = stageOneI reg`, `CutLimit`, `ActiveRay`, and `Pin`:
   - `D ≤ G*` (`GreatestCut.posCore_le`),
   - `CutLimit d → (Set.Iio d).Countable → d ≤ G*` (`CutLimit.le_greatestCut`) and in particular `CutLimit S → S ≤ G*` (`CutLimit.stageOneI_le_greatestCut`),
   - `Cut d → a < d → ¬ Pin a d` (`Cut.not_pin`) and `Pin a d → d ≤ G* → d < G*` (`Pin.lt_greatestCut`),
   - `ActiveRay r → G* ≤ r` (`ActiveRay.greatestCut_le`),
   - Exact trichotomy of `S` vs `G*` (`GreatestCut.stageOneI_trichotomy`): either `G* < S` (forcing `LastCut G* S ∧ ¬ Cut S ∧ ¬ CutLimit S`), or `S = G*` (forcing `Cut S ∧ PosCoreI S ∧ Separates S Set.univ ∧ ∀ a < S, ¬ Pin a S`), or `S < G*`.
2. **Closing the missing `p = S` case of `StartPeak` (Branch 2: `LastCut a S` with `¬ Covers (stepUp reg a) S`):**
   - Previously, `StartPeak.ancestors` (`ImageCoreCrossingPeakPin.lean`) required `p < S` (using `StartPeak.near`'s `p < S → Reach (f a) S` to transport `Pin a p` down to `Pin a (f a)`).
   - We prove `StartPeak.not_pin_of_cut` and `StartPeak.triple_of_cut` (`[Lean]`): whenever `Cut S` holds (in particular if `S = G*`), `StartPeak reg a S` automatically satisfies `¬ Pin a S`, so `StartPeak.triple` produces a persistent internal triple `Fact [x, y, S] 1` with `a < x < y < S`.
   - Unconditionally at `p = S` (`StartPeak.at_stage_dichotomy`, `[Lean]`): using `StepBarrier` (`no_step_iff`), `StartPeak.near`, and `Stretched.many`, **either** unpinned points `¬ Pin a y` are cofinal below `S`, **or** sparse pinned points `Pin a r ∧ Sparse r` are cofinal below `S` — removing the `p < S` gap for the cofinal sparse-pinned / unpinned dichotomy.
3. **Pure completion failure and reflected finite signed submatrices in `ReplyMatrix` (Branch 1: `CutLimit S`):**
   - `InteriorRequest.basic_at_top` and `ReplyMatrix.pure_completion_failure` (`[Lean]`): under any `ReplyMatrix reg d p xs l x q b Y B`, the top parent row `xs ++ [d]` satisfies **all** `Basic (BelowR Fact d) d` clauses (`Shape`, `Refl`, and vacuous pointer clause since `(xs ++ [d]).length = 2 * l + 1` is odd) as well as `Suitable (xs ++ [d]) l`, while `¬ Fact (xs ++ [d]) l` holds. Thus the failure at `d` is a **pure `Φ`-completion failure**, never a `Refl` or `Basic` failure.
   - `ReplyMatrix.finite_signed_submatrix_below` (`[Lean]`): using `Covers O S` (`stageOneI` = `next O`), every finite initial `N × N` lower-triangular sign matrix `Fact (extendPair xs l x (B i) ++ [Y j]) (l + 1) ↔ j ≤ i`, together with `Fact (xs ++ [q]) l`, `¬ Fact (xs ++ [S]) l`, and `¬ Fact (extendPair xs l x b ++ [q]) (l + 1)`, reflects via a signed `Copy O F f` strictly below `S` (`s' < S`).

---

## 2. Lean Verification & Verbatim `#print axioms`

Compiled with:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureI.lean
```
Exit status: `0` (zero errors, zero warnings, zero `sorry`, zero `native_decide`).

Verbatim `#print axioms` output:
```text
'GeminiClosureI.GreatestCut.posCore_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeminiClosureI.CutLimit.le_greatestCut' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeminiClosureI.CutLimit.stageOneI_le_greatestCut' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeminiClosureI.Cut.not_pin' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeminiClosureI.Pin.lt_greatestCut' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeminiClosureI.ActiveRay.greatestCut_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeminiClosureI.GreatestCut.stageOneI_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeminiClosureI.StartPeak.not_pin_of_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeminiClosureI.StartPeak.triple_of_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeminiClosureI.StartPeak.at_stage_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeminiClosureI.InteriorRequest.basic_at_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeminiClosureI.ReplyMatrix.pure_completion_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeminiClosureI.ReplyMatrix.finite_signed_submatrix_below' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 3. Structural Obstructions & What Failed to Close `S = K`

### 3.1 Why `ImageCoreExchange*` alone cannot refute `ReplyMatrix` without using `Covers O S` `[source]` / `[hand]`
- Every theorem in the 20-file `ImageCoreExchange*` chain (`ReplyLimit.earlier`, `ReplyMatrix.shifts`, `ReplyMatrix.obstacle`, `ReplyMatrix.survives`, `ReplyMatrix.no_bound`) is proved for an **arbitrary** `d : Ω` carrying a `ReplyMatrix reg d ...` — none of them uses `Covers O S` (`next_spec`), i.e., signed copies below `S`.
- In `CutLimit.core_iff` (`ImageCoreCrossingSignedLimit.lean`), `CoreI d ↔ CofinalSignedCopy reg d ∧ ∀ x < d, ¬ EscapeAt d x`. Any countable `PosCoreI d` with `CutLimit d` and `EscapeAt d p` (for instance `d = D = leastPosCoreI reg`, if `D < K` and `CutLimit D`) also spawns a `ReplyMatrix reg d ...`.
- Therefore, any argument that refutes `ReplyMatrix reg d ...` **without** using `Covers O S` would simultaneously prove `∀ d, CutLimit d → PosCoreI d → (Set.Iio d).Countable → ∀ p < d, ¬ EscapeAt d p` — a strictly stronger positive-core statement. Conversely, using `Covers O S` directly (`ReplyMatrix.finite_signed_submatrix_below`) reflects every finite `N × N` submatrix below `S`, which does not by itself yield a contradiction because finite lower-triangular reply matrices are consistent with `SubtleOmega.Fact` below `S`.

### 3.2 Why coinduction at `q` does not kill `m.absent : ¬ Fact (extendPair xs l x b ++ [q]) (l + 1)` `[hand]`
- We tested whether `Fact (extendPair xs l x b ++ [q]) (l + 1)` could be forced by `SubtleOmega.coinduct` at `q` from the cofinal sequence `Fact (extendPair xs l x (B i) ++ [q]) (l + 1)` (`B i ↑ b`).
- The obstruction already appears at `Refl (BelowR Fact q) (extendPair xs l x b) q (l + 1)`: a reflection map `h` must send `b ↦ x` while preserving `BelowR Fact q` on any finite `F < q` containing `b`. For a given `F`, taking `i` large enough that `F ∩ Iio b ⊆ Iio (B i)` and substituting `b ↦ B i` before applying `h_i` preserves `Fact` on lists avoiding `b`, but **fails** on lists `ys ⊆ F` containing `b` unless `F` can first be positively copied into `Iio q` mapping `b ↦ B i` while fixing `xs`.
- Intuitively, `b = sup_i B i` can acquire a finite `BelowR Fact q`-diagram (e.g. a triple `[u, v, b]` or higher-rank reflection pattern) that `x` lacks, even though each `B i < b` embeds into `x` via `h_i`. Thus `b` can legitimately fail as a reply to `x` at `q` while `B i` grows cofinally to `b` as `Y i → S`.

### 3.3 Why literal `IntervalShift` loss (`LostOn`) cannot kill `ReplyMatrix` `[hand]`
- As noted in `ImageCoreExchangeSteps.lean`, `ReplyLimit.reverse_loss` only extracts `LostOn` for the literal order-isomorphism `IntervalShift (f t) (f z) b g` fixing `< f t` and `≥ b`. Such literal shifts already lose `Fact` rows in pure `R_1` (e.g., shifting `[ω·i, ω·(i+1), ω·(i+1)+1]` while fixing `ω·i`), so `LostOn` on a literal `IntervalShift` is not an obstruction by itself.
- Meanwhile, the stronger `ReplyMatrix.obstacle` (which quantifies over all `PosCopy p F g` below `Y (i+1)` agreeing with `f` on `xs.drop l ∪ [B i, q)`) is already what `BudgetFit` / `FinitePlay` / `ReplyMatrix.survives` shows cannot be separated by any fixed finite budget `(P, N, D)`.

### 3.4 Remaining gap on Branch 2 (`LastCut a S`) `[source]` / `[hand]`
- Even with `StartPeak.at_stage_dichotomy` closing the `p = S` gap, `LastObstruction` still has two open mechanisms:
  1. `b = a` (`¬ Covers (stepUp reg a) S`): ruling out `StartPeak reg a p` across both `p < S` (where `Pin a p` gives cofinal `Pin a r ∧ Sparse r ∧ Reach r S` and `¬ Pin a p` gives persistent `[x, y, z]`) and `p = S` (where `StartPeak.at_stage_dichotomy` gives cofinal unpinned points or cofinal sparse pinned points).
  2. `a < b < S` (`Covers (stepUp reg a) S` holds, and the least failure is at a limit or successor `b > a`), where `StartPeak` at `a` does not even trigger.

---

## 4. Concrete Next Ideas Worth Testing (if resuming `CLOSURE on I`)

1. **Test whether `S = K` is actually FALSE on a countable ordinal model or small-arity fragment `[conj]`:** Given that `ReplyMatrix.survives` defeats all bounded `(P, N, D)` tests and `b = sup_i B i` has a natural mechanism for failing `Refl` at `q` (acquiring a diagram that `x` lacks), checking whether a `ReplyMatrix` can be realized in a simpler image system (or whether `CutLimit d ∧ PosCoreI d` admits `EscapeAt d p` at `d = D`) could reveal either a counterexample to `S = K` or the exact property of `SubtleOmega.Fact` + `Covers O S` that blocks it.
2. **Use `Covers O S` with an infinite/transfinite invariant rather than finite submatrices `[conj]`:** `ReplyMatrix.finite_signed_submatrix_below` shows finite signed copies of `ReplyMatrix` reflect below `S`. Any proof of `S = K` on Branch 1 must combine `Covers O S` (or minimality of `S = next O`) with a global property of `SubtleOmega.Fact` (e.g., `Reg Ω` + coinduction at `S`, or showing `PosCoreI S` forces `b` to reflect to `B i` on `BelowR Fact q`).
3. **Locate `G*` vs `S` `[conj]`:** Determining whether `G* < S`, `S = G*`, or `S < G*` would immediately collapse either `CutLimit S` (if `G* < S`) or `Pin a S` (if `S = G*`, via `GreatestCut.stageOneI_trichotomy`).
