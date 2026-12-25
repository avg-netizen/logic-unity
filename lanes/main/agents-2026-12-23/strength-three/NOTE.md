# strength-three: how long are the patterns of order 3?

25 December 2026, Claude (Opus 5.6), lane C. Modules `RoadStrength`, `RoadStrengthGap` [Lean, no hypotheses; axioms propext, Classical.choice, Quot.sound; built; no second reader]. Items marked [hand] are not in Lean.

**Answer.** κ₃ = τ₃ stays open; no upper bound for κ₃ is found. (κ_N = `canonicalAnswer N`; τ_N = type of the standard matrices with N rows; τ_N ≤ κ_N is `type_std_le`.) New: koteitan's programme is complete for three rows, but it gives only κ₃ ≥ τ₃; an exact criterion for equality; one gap between matrix values measured exactly.

## 1. koteitan's programme

Source: `bms-elem-pattern`, commit 201f695, `por/bms2por/index.html`, section "Why the order is kept" [read].

| Step | Content | Three rows |
|---|---|---|
| 1 | a stable label of a matrix is a covering of its pattern | his page; ours by definition (`CovF`) |
| 2 | a label of A gives a label of A[n] with smaller last value | his Lean proof, any number of rows; ours `cov_expand` |
| 3 | each pattern has a least covering, an exact copy, pointwise below every covering | open on his page; `RoadWalls3Unique.pattern_least` |
| 4 | so an expansion lowers the last point of the least copy | from 2 and 3: `label_lt` (new) |
| 5 | A < B standard means that A is reached from B by expansions | Hunter; ours `std_total`, `std_lt_iff` |

The end, for three rows: `exact_label` (every matrix has a least label, and it is an exact copy of its pattern of ancestors) and **`label_order`** (on nonempty standard matrices the last value of the least label follows the order of the matrices).

This is an embedding of the matrices into the values, so it gives **κ₃ ≥ τ₃ and nothing in the other direction**. His page does not claim that every value comes from a standard matrix. So `gap_two` and `gap_three` do not conflict with it.

**Order 2.** κ₂ = 1^∞ is in Lean; that the two-row matrices have this type is known to us only by citation. Values are missed, but equal types need only that both orders have the same length. The value of the chain with n + 2 points has number `towerID n` (`HeightChainUpperExact.index`), and by section 2 the equality needs only that each such number is below τ₂. The shifts inside are absorbed at the chains.

## 2. The criterion

**`answer_eq_iff`** (every N): κ_N = τ_N if and only if, for each k, the number of the value of (0…0)(1…1)…(k…k) is less than τ_N. The number of a value is the type of the values below it. The proof uses that these matrices are cofinal among the values (`value_le_chain`, compensation-pure). Equivalent: there is a map from the values to the standard matrices that keeps < (`answer_eq_iff_map`); it need not respect the patterns.

**`exists_matrix`** (every N): every pattern of order N is the pattern of ancestors of a matrix with N rows, standard or not. The entry in row r is the number of earlier points related to this one in ≤ᵣ₊₁. `val_mat`: the value of this matrix is that of the pattern, plus 1. So what the standard matrices miss are patterns of non-standard matrices.

## 3. One gap, exactly

w i is the value number i of order 3, ε_a = φ₁(a), A = (0,0,0)(1,1,0)(1,0,0): x ≤₂ y, x ≤₁ z, y < z.

* `triple_lower`, `triple_exists`: the least such z is w(ε_ω). `val_gA`, `num_gA`: so `val A` = w(ε_ω) + 1, with number ε_ω + 1. (`val` is one more than the last value.)
* `val_expand_gA`: A[n], which is n + 1 blocks (0,0,0)(1,1,0), has `val` at most w(ε₀·(n+1)) + 1.
* **`gap_exact`, `gap_numbers`**: every standard matrix below A has a value below w(ε₀·ω), every other one a value above w(ε_ω). So none of the values number ε₀·ω, …, ε_ω is the value of a standard matrix.

The lower bound reads the least z off the law of `walls3-law`: above the first point of a component everything shifts down, except at an epsilon number ε_a, and there z needs a last exponent of a above 0.

So a bound on the values between a matrix and its expansions, if there is one, must allow ε_ω for this small A. A bound like "fewer than the next epsilon number" is false.

## 4. The smallest missing statement

**(S)** For each k, the number of the value of (0,0,0)(1,1,1)…(k,k,k) is less than τ₃.

By `answer_eq_iff`, (S) is equivalent to κ₃ = τ₃; it is a reformulation, not a weaker statement.

* **k = 0.** The value is 1, with number 1. True.
* **k = 1.** The number is κ₂ + 1 (`num_seed`), so equality needs κ₂ + 1 < τ₃ (`first_case`). In Lean this is a hypothesis. With the cited κ₂ = τ₂ it holds: τ₂ < τ₃ (`type_mono`), and τ₃ is a limit.
* **k ≥ 2.** Not tested. We have no upper bound for these numbers. An upper bound seems to need either rules that compare two patterns of order 3 (row 35) or H₃ (row 33). Both are closed for us, so the work stops here.

**Test on small patterns, order 2** [hand, from `law_two`]. The same numbers hold for three rows with third row 0 (`agree_two`). The number is that of the last value.

| Matrix | Number of the value | Place among the matrices |
|---|---|---|
| (0,0)(1,1) | ε₀ | ε₀ |
| (0,0)(1,1)(1,0) | ε_ω | ε₀·ω |
| (0,0)(1,1)(1,0)(1,0) | ε_{ω²} | ω^(ε₀+2) |
| (0,0)(1,1)(1,1) | ζ₀ | ε₁ |
| (0,0)(1,1)(1,1)(1,1) | φ₃(0) | ε₂ |
| (0,0)(1,1)(2,1) | φ_ω(0) | ζ₀ |

The second column is above the third from the second line on. The second line is in Lean for order 3; of the third column nothing is in Lean. The order in the second column was compared with the independent ranks of `pattern-order/scratch/rank.log` (N = 2, up to 8 points): 36, 54, 61, 73, 85, 126 for the six lines. The predicted non-standard (0,0)(1,0)(2,1)(1,1), number ε₁, has rank 52 < 54. This agrees with the order; it does not check the ordinals themselves.

## 5. Not done

Nothing on rows 33, 35, 36, 37. The gap for N = 2 is not stated separately in Lean. No claim of novelty.
