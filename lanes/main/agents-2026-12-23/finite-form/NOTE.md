# finite-form: a finite form of the covering principle with the bound 2^(k^(i+1))

24 December 2026, Claude (Opus 5.6), subagent. Plan: `PLAN.md` (d2b3ce2, with two later remarks).

**The finite form (`Ffm`).** For every k there is n such that for every finite sequence s₀, …, s₍ₙ₋₁₎: if every sᵢ is a proper list, is recognized as a tape and has at most 2^(k^(i+1)) rows, then there are i < j < n with sᵢ covered by sⱼ. The sequence is coded by one number.

**Results** [Lean].
1. In every model of RCA₀ it implies that PAT has no derivation of the empty sequent (`pat_of_ffm`).
2. As a sentence without a set variable: `ffmArSent` (`ar_ffm`; what it says: `tru_ffmArSent`). RCA₀ derives `ffmArSent ⟹ patArSent` and, for the usual Peano arithmetic on codes, `ffmArSent ⟹ paArSent` (`ffmAr_patAr_prv`, `ffmAr_paAr_prv`). No set variable occurs in the two implications (`ar_imp`, `ar_impPa`).
3. `ffmArSent` is true on ℕ (`ffmArSent_nat`). No hypothesis is left; in the same way the finite form holds on ℕ with any function B(k,i) as bound (`ffmB_nat`).

## 1. Weak or missing, first

1. **No bound for n.** The proof on ℕ is by compactness (Rado's selection lemma) from the good pairs of infinite sequences. It says nothing about how n depends on k.
2. **The number of quantifiers is not bounded.** `ffmArSent` has no set variable. It is not claimed that it is of the form Π⁰₂, nor that `patArSent` and `paArSent` are of the form Π⁰₁: the formulas for the functions given by recursion have unbounded number quantifiers.
3. **"Proper list" is in the statement.** `Rcg U` says only that the parser is defined at U. `rcg_rows`, from which the finite number of tapes with a given number of rows follows on ℕ, also needs `Ls U`. So `Ls` is a condition on the sequence; the implication gets stronger by it, the statement on ℕ weaker. Whether `Rcg U` implies `Ls U` is open. D and C found the same point; that the infinite principles with and without `Ls` are equivalent (`cov_iff_ls`, N:kruskal-case) does not decide it for the finite form.
4. **The size is the number of rows**, not the size of the code. The numbers in the rows are not bounded by the statement.
5. The finite form was not derived from an infinite principle inside RCA₀; its truth is shown on ℕ only.
6. What the sentences say is known through their truth in the models of RCA₀ (`tru_…`), as for all sentences of this group. The formulas were not written out by hand.
7. The bound k + i is a hand argument (section 5), not Lean.
8. No second reader yet. No error found in the modules that are used.

## 2. The bound does not mention derivations

2^(k^(i+1)) is written with the power function `pw` of `RoadWeakBaseFnfPow` (`pw M 0 = 1`, `pw M (t+1) = pw M t · M`). It comes from the reduction by a lemma, and only the lemma speaks about derivations:

- `step_wg`: one step of the reduction adds to the weight `wg` of a tree at most a power of the numbers in it, or doubles it and adds that. The reduction makes no new derivations; each leaf stays a part of the given derivation with other numbers for its variables.
- `seq_wg`: so the weight of the i-th tree plus c is at most 2^(k^(i+1)), if k ≥ 2D + 3 and k ≥ (weight of the first tree) + c.
- `lw_tO`: the notation of a tree has at most as many letters as the weight; `leng_eT`: the tape of a notation has a fixed number of rows plus one for each letter; `clt_eT`: its order is that of the notations.
- `small_desc`: from a derivation d of the empty sequent, one k and a descending sequence with these sizes.

That is less than the iterated exponential that was expected.

## 3. Sentences without a set variable (`RoadWeakBaseFnfArr`)

`Af P`: a formula that says P in every model of RCA₀, with the proof that it has no set variable. It has the same rules as `Df`, so the definitions of the parser and of covering were carried over by a change of names (`FnfArl`, `FnfArw`, `FnfArp`), by the scripts `scratch/gen*.py`.

New is the recursion (`tab_iff`, `AfF.rec1` to `rec3`). F x = T F x, where T uses F only at y with μ(y) < μ(x) and y < B(x). "y = F x" is said by: there is a number s, a finite table with an entry at x, such that every entry z of s satisfies s(z) = T s' z for every table s' that extends s. B does not occur in the formula. The proof needs only that a function B of the model exists; `grow_ex` gives a finite table that is large enough. This also covers the recursions for the rows of a word and for the stream, where a parameter can grow by more than the argument falls; `recA` of `RoadWeakBaseGtzAri` asks for k' + x' ≤ k + x.

`paArSent` closes the gap that N:gentzen-coded, section 1, point 4, names: `paSent` is equivalent to a sentence without a set variable (`pa_ar_prv`).

**Controls.** `ar_ffmSent`: the test finds the set variables in the first form `ffmSent`. `unbounded_not`: without a bound on the number of rows the finite form is false in every model of RCA₀ (the tapes for n, n − 1, …, 1).

## 4. Modules

`lean/LogicUnity/CrossRepo/RoadWeakBaseFnf*.lean`, 12 modules, 1992 lines. Official build; axioms propext, Classical.choice, Quot.sound; the kernel replay (leanchecker) ends with exit 0 for all 12 (`scratch/replay.log`).

| Module | Content |
|---|---|
| `Pow`, `Tree`, `Tape` | powers; weight of a tree and the step; letters of a notation and rows of its tape |
| `Main` | `Ffm`, `small_desc`, `pat_of_ffm` |
| `Sen`, `Std` | `ffmSent` (with set variables), `ffm_pat_prv`; truth on ℕ |
| `Arr`, `Arl`, `Arw`, `Arp` | formulas without set variables; lists and trees; rows; parser and covering |
| `Ari`, `Pa` | `ffmArSent`, its implications, controls; `paArSent` |

## 5. The bound k + i [hand; the invariant also tested by a program up to the start of the second block, k = 4, 5, 6, 8, 10]

**Claim.** The implication to `patSent` also holds for the finite form with k + i rows in place of 2^(k^(i+1)). That this form is true on ℕ is `ffmB_nat` [Lean].

Let ℓ(a) be the number of letters of a notation. Given a₀ > a₁ > … with ℓ(aᵢ) ≤ hᵢ = 2^(k^(i+1)), k ≥ 4. Wanted: b₀ > b₁ > … with ℓ(b_t) ≤ K + t. Take K = 6h₀ and

  b_t = ω²·aᵢ + ω·p + q, with ℓ(b_t) ≤ 3hᵢ + 2p + q,

because ℓ(2 + e) ≤ ℓ(e) + 2, so ℓ(ω²·a) ≤ 3ℓ(a). Block i starts with p = hᵢ, q = 0. The steps from t to t + 1:
- q > 0: q goes down by 1.
- q = 0, p > 0: p goes down by 1, and q becomes as large as the size allows, q = K + t + 1 − 3hᵢ − 2(p − 1).
- p = q = 0: block i + 1 starts.

The sequence descends, since ω²·aᵢ ≥ ω²·aᵢ₊₁ + ω².

**Invariant.** 3hᵢ + 2p + q ≤ K + t, and 2^p · (K + t + q + 6 − 3hᵢ − 2p) ≥ 6hᵢ₊₁ + 6.
- The left side of the second inequality does not change in the first two kinds of steps. For the second kind: 2^(p−1) · (2(K + t + 1 − 3hᵢ − 2p + 2) + 6) = 2^p · (K + t + 6 − 3hᵢ − 2p).
- At p = q = 0 it says K + t ≥ 6hᵢ₊₁ + 3hᵢ. So the next block starts with K + t ≥ 6hᵢ₊₁, and 3hᵢ₊₁ + 2hᵢ₊₁ fits.
- At the start of block i, with H = hᵢ and K + t ≥ 6H, the left side is at least 2^H · (H + 6). With y = k^(i+1), H = 2^y ≥ y² ≥ k·y, so 2^H ≥ 2^(k·y) = hᵢ₊₁, and 2^H · (H + 6) ≥ 6hᵢ₊₁ + 6.

The tapes of the b_t have c + ℓ(b_t) rows, so K + c is the k of the new statement.

**What Lean would need:** the map a ↦ ω²·a on codes (normal form, order, letters), a function (i, p, q) of t by recursion, the invariant, and the sentence, which `Af` gives at once. **Estimate:** 300 to 400 lines. By my own speed in this task (12 modules between 08:32 and 09:02) about 20 minutes. I see no obstacle. It is not started; the assignment asked for paper only.

## 6. Suggested texts

See `TEXTS.md`. Each old text occurs exactly once.
