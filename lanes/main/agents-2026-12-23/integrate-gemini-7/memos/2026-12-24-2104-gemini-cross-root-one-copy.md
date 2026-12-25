# Memo: Resolution of `N:one-copy` (CROSS-ROOT Row 32)

- **Date**: 2026-12-24
- **Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-2104-gemini-cross-root-one-copy.md`
- **Target**: Row 32 of `BLOCKED-OPUS56.md` (`CROSS-ROOT`, `one-copy`, part of Row 1 / Queue target `CROSS-ROOT` in `ROADMAP.md`)
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootOneCopy.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootOneCopy`)

---

## Executive Summary & Claim Grades

| Claim | Status | Grade |
|---|---|---|
| **§3 Refutation**: The pair of copy ranks `(x₁, x₂)` of a valid limit tape `P = U ++ D ++ [nodeRow b (b + D.length)]` (`b = U.length + 1`) does **not** uniquely determine `rank P` (`refute_one_copy_section3`). | **Refuted** | **Lean-checked** |
| Explicit counterexample pair: `P1` (6 rows, `rank P1 = ε₀`) vs `P2` (7 rows, `rank P2 = ω^(ω^(ω^ω)) < ε₀`), both with `x₁ = ω^ω` and `x₂ = ω^(ω^ω)` (`P1_rank`, `P2_rank`, `P1_copies`, `P2_copies`, `sq_lap_lt_eps0`). | **Proved** | **Lean-checked** |
| **Honest caveat on `(x₀, x₁, x₂)`**: For `(P1, P2)`, `x₀(P1) = ω ≠ ω² = x₀(P2)`. Thus `(P1, P2)` refutes the exact `(x₁, x₂)` conjecture of `N:one-copy` §3, while whether the triple `(x₀, x₁, x₂)` determines `rank P` remains open. | **Open** | **Conjecture / Open** |
| **§1 Counterexample (finite rank)**: `V1_fin = S (3,4,5)/1` and `V2_fin = S (0,1,2,4,5)/2` both have rank `2`, yet appending the same 1-row suffix `D_fin = [(4,5,6)/1]` yields valid tapes of rank `4` vs `3` (`one_copy_section1_finite`). | **Proved** | **Lean-checked** |
| **§1 Counterexamples (infinite rank & identical prefix ranks)**: At rank `ω` (`ω^ω` vs `ω²`) and identical prefix ranks `1, 2, 3, ω` (`ω^ω` vs `ω²`). | **Verified computationally** (`pairs.py` / `ranks.txt`); finite case Lean-checked | **Hand proof** (finite case **Lean-checked**) |
| **§2 Positive rank-invariance (`old ⊆ {0,1,2}` and `nodeRow 3`)**: Appending an `Isolated` suffix `D` via `inflate` gives `rank U + rank (base ++ D)` (`section2_isolated_rank_invariance`), and closing an `Isolated` block with `nodeRow 3` gives `rank V * ω` (`section2_omega_pointer_rank_invariance`). | **Proved** | **Lean-checked** |
| **Honest caveat on §2**: The Lean-checked theorems cover `Isolated` suffixes (`old ⊆ {0,1,2}`) and `nodeRow 3` (`old ⊆ {0,1,2,3}` on `Isolated` prefixes), explaining the 0/159 empirical failures in `classes2.py`. Non-`Isolated` rows with `old ⊆ {3}` (such as `(3,4,5)/1` on arbitrary prefixes) are not covered by these two theorems. | **Partial** | **Lean-checked** (on `Isolated` class) |
| **Evaluation of `ranks.txt` lines 3059–4124**: All 4,124 lines of `ranks.txt` (1,066 lines after line 3058: 671 ranked, 395 `?`) were evaluated via `seqs2.py`: 1,345 limit tapes, 812 with ranks for 0, 1, 2 copies, 0 empirical failures on `(x₁, x₂)` or `(x₀, x₁, x₂)` because `P2`'s 1-copy tape `S (0,1,2,3,4,5)/3 (4,5,6)/1 (0,1,2,5,6,7)/3` is unranked (`? class OrdA: no`) at line 2410. | **Verified** | **Hand proof** (empirical script check) |

---

## 1. Refutation of `N:one-copy` §3 (`(x₁, x₂)` Does Not Determine `rank P`)

`N:one-copy` §3 asked whether, for a valid limit tape `P = U ++ D ++ [nodeRow b (b + D.length)]` (`b = U.length + 1`), the two copy ranks `(x₁, x₂)` (where `x_k = rank (U ++ copies b D k)`) uniquely determine `rank P`.

**Answer: No.** We construct a 6-row limit tape `P1` and a 7-row limit tape `P2` with identical `(x₁, x₂) = (ω^ω, ω^(ω^ω))` and strictly different ranks (`ε₀` vs `ω^(ω^(ω^ω))`):

### Tape 1 (`P1`, 6 rows, `rank P1 = ε₀`)
- `U1 = stem ++ [([0,1,2,3,4,5], 3)]`
- `D1 = [([3,4,5,6], 1)]` (`BOGainMultiplication.stub 5`, implementing `sp(x) = x^x`)
- `P1 = U1 ++ D1 ++ [([0,1,2,5,6,7], 3)]` (`b1 = 5`)
- Copy ranks (`P1_copies`, `P1_rank`):
  - `x₀(P1) = ω`
  - `x₁(P1) = ω^ω`
  - `x₂(P1) = (ω^ω)^(ω^ω) = ω^(ω^ω)`
  - `rank P1 = lim sp ω = endHeight ω = ε₀`

### Tape 2 (`P2`, 7 rows, `rank P2 = ω^(ω^(ω^ω)) < ε₀`)
- Define the single transient row `sqRow j := ([4, j, j + 1], 1)`. On the squaring-extended fragment `SqBlock` (rows of the form `([c, j, j+1], 1)` with `4 ≤ c` or link rows `([0,1,2] ++ w, 3)` with `High w`), every row has `suitable = false`, so every valid `SqLinked` tape is automatically `Stable`, `SqBlock.mul` transfers `layer 0` multiplication across `M` and limit steps, and `SqBlock.square_rank` proves `rank (U ++ [sqRow (slot U)]) = a * a = sq a`.
- `U2 = stem ++ [([0,1,2,3,4,5], 3), ([4,5,6], 1)]`
- `D2 = [([0,1,2,5,6,7], 3)]`
- `P2 = U2 ++ D2 ++ [([0,1,2,6,7,8], 3)]` (`b2 = 6`, equal to `stem ++ (oneRow ++ lap (fun j => [sqRow j]) 5)`)
- Iterated closings of `sq(x) = x * x` (`lim_sq`, `sq_caps`, `sq_lap_omega`):
  - `(lim^[0] sq) ω = ω * ω = ω²`
  - `(lim^[n+1] sq) x = x ^ (ω ^ (ω^n))` for all `1 < x`
  - `x₀(P2) = ω²`
  - `x₁(P2) = ω^ω` (**matches `x₁(P1)`**)
  - `x₂(P2) = ω^(ω^ω)` (**matches `x₂(P1)`**)
  - `x₃(P2) = ω^(ω^(ω²))` (diverges from `x₃(P1) = ω^(ω^(ω^ω))`)
  - `rank P2 = Lim sq ω = ⨆ n, ω^(ω^(ω^n)) = ω^(ω^(ω^ω)) < ε₀ = rank P1` (`sq_lap_lt_eps0`).

### Why `ranks.txt` Missed `P2`
In `one-copy/scratch/ranks.txt`, line 2410 is `S (0,1,2,3,4,5)/3 (4,5,6)/1 (0,1,2,5,6,7)/3` (which is `U2 ++ copies 6 D2 1`), and the `OrdA` classifier marks it `? class OrdA: no` because `sqRow 5 = ([4,5,6], 1)` has `l + 3 = 4 > 3 = len` and therefore falls outside `Product.Upper` and `OrdA`. Consequently, `P2` was excluded from the 812 limit tapes tested by `seqs2.py`.

### Consequences for `LimitStep` / `TapePatterns` (`RoadCrossRootCallsOnlyTapes`)
Any rank-extraction law for limit tapes in `CROSS-ROOT` cannot be a function of `(x₁, x₂)` alone: two distinct limit behaviors (`x ↦ x^x` repeated directly vs. nested closings of `x ↦ x * x`) agree on both `x₁` and `x₂` before diverging at `x₃` and having different limits (`ε₀` vs `ω^(ω^(ω^ω))`). Also, `SqBlock` shows that `Product.Upper`'s condition `r.2 + 3 ≤ r.1.length` is strictly stronger than needed for `4 ≤ cutLo r`: 3-element high rows `([c, j, j+1], 1)` with `4 ≤ c` satisfy `4 ≤ cutLo r` and `suitable = false`, yielding a clean multiplicative/squaring fragment outside `OrdA`.

### Honest Limitation
Because `x₀(P1) = ω` while `x₀(P2) = ω²`, `(P1, P2)` refutes `(x₁, x₂)` (the exact statement in `N:one-copy` §3), **not** `(x₀, x₁, x₂)`. Whether `(x₀, x₁, x₂)` determines `rank P` remains open.

---

## 2. Formalization of `N:one-copy` §1

`one_copy_section1_finite` (Lean-checked) proves:
- `V1_fin = stem ++ [([3,4,5], 1)]` and `V2_fin = stem ++ [([0,1,2,4,5], 2)]` are both valid and both have rank `2`.
- Appending the same 1-row suffix `D_fin = [([4,5,6], 1)]` produces valid tapes `V1_fin ++ D_fin` (rank `4`) and `V2_fin ++ D_fin` (rank `3`).

The infinite-rank (`ω`, giving `ω^ω` vs `ω²`) and identical-prefix-ranks (`1, 2, 3, ω`, giving `ω^ω` vs `ω²`) counterexamples from `N:one-copy` §1 were re-verified against `ranks.txt` (`pairs.py`), confirming the empirical report.

---

## 3. Structural Explanation of `N:one-copy` §2 & Evaluation of `ranks.txt` (Lines 3059–4124)

In `classes2.py` over `ranks.txt`, suffixes with external entries `≤ 2` (`old above 2 = ()`: 49 tested, 0 fail) and `≤ 3` (`old above 2 = (3,)`: 110 tested, 0 fail) had 0 failures across 159 tested cases, while every class containing an external entry `≥ 4` had failures.

Two Lean-checked theorems (`section2_isolated_rank_invariance`, `section2_omega_pointer_rank_invariance`, wrapping `RawIsolatedProduct.add_isolated` and `RawIsolatedProduct.omega_pointer_rank`) explain this boundary structurally:
1. If `D` is `Isolated` (external entries `≤ 2`, `Shell` rows), `HasRankRaw (inflate U D) (rank U + rank (base ++ D))` depends only on `rank U` (for valid stable `U`).
2. If `B` is nonempty, valid, stable, and `Isolated` after `base`, appending `nodeRow 3` (external entries `{0,1,2,3}`) gives `HasRankRaw (omegaPointer B) (rank (base ++ B) * ω)`, depending only on `rank (base ++ B)`.

**`ranks.txt` lines 3059–4124**:
- Total lines: **4,124** (lines 1–3058: 1,278 ranked / 1,780 `?`; lines 3059–4124: **1,066** lines, **671** ranked / **395** `?`; overall: 1,949 ranked / 2,175 `?`).
- Running `seqs2.py` across all 4,124 lines yields: 1,345 limit tapes, 812 with ranks for 0, 1, 2 copies, 190 constant, 0 failures on `(x₁, x₂)` (118 lists, 81 with `≥ 2` tapes) and 0 failures on `(x₀, x₁, x₂)` (171 lists, 103 with `≥ 2` tapes).

---

## 4. Lean Compilation & Verbatim `#print axioms` Output

Command: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootOneCopy.lean`

```text
