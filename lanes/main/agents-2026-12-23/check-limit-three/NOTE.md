# Check of Gemini's answer to row 35 (target `check-limit-three`)

25 December 2026. Read: memo `2026-12-25-0355-gemini-limit-three-additive.md`, module `GeminiPatOrdLimitThreeAdditive`. Compared and filed only; no work on the question.

**Result.** The question at the end of section 8 of `pattern-order/NOTE.md` is answered: **no**, for the pure patterns and for those with addition. The pair (A, P) and the comparison of patterns of order 3 stay open.

## 1. Build
Official build through the guard, `EXIT 0`, 3917 jobs, 114 s for the module. All eight printed theorems rest on propext, Classical.choice and Quot.sound only (printed as `choice`, since `Classical` is open).
No name clash in `lean/`. No `sorry`, `native_decide`, own axiom or changed option. The file is filed unchanged.

## 2. The statement against the question

| Question | Theorem `rowThree_limit_with_rowThree_succ_false_all` |
|---|---|
| ≤₃, ≤₂ of the patterns of order 3 | `presents A b R` with A 1, A 2, A 3: R k a b iff a ≤ b and the same sentences with at most k blocks hold in a and in b, parameters below a, in the language of ≤ and the permitted rows, and + if `b = true`. For order 3: A = (· ≤ 3) |
| z ≤₃ δᵢ, δᵢ → δ | ∀ q < β ∃ δ, q < δ < β and R 3 a δ |
| δ ≤₂ w, w > δ | R 2 β γ, β < γ; even R 3 β γ |
| z ≤₃ δ? | ¬ R 3 a β |

- **Pure or additive.** `b` is arbitrary, so both. The file name names only what is new against the module of 03:32. The two corollaries in the file are for `canon … true` only; the pure case is the
  theorem with `b = false`. Existence of the presentations is `presents_canon`.
- **No further hypothesis.** The example is countable (β < ω₁). The general form `rowM_limit_with_rowK_succ_false_all` has any m ≥ 3 for 3 and any k with 1 ≤ k ≤ m for 2.
- No conflict with the remark of section 8 on δᵢ ≤₁ δ: there the law holds; the theorem gives a limit where it fails.

## 3. The pair (A, P)
By comparison of statements only.
- The note says: if p₀ ≤₃ p₁ is true in the least covering of P, then e(A) < e(P); if e(P) = e(A), then it is false there. The theorem says that such a limit relation *can* be false. It does not speak of the least covering of P.
- So **e(P) = e(A) is possible, not proved**, and e(A) < e(P) is not excluded. The memo says the same.
- The step "p₀ ≤₃ p₁ holds because p₁ is such a limit" is no longer available as a way to e(A) < e(P).

**One sentence of the memos goes too far:** that no sound rule "limit of ≤₃-successors with a ≤₂-successor" exists. Refuted is the law at the same points. A rule P ⊢ Q of the note asks only for *some* covering of Q with no larger top, and this
weaker form is not refuted by the theorem as stated.

## 4. Not checked
`GeminiPatOrdLimitThree` (03:32, pure case) is contained in this module, apart from its last part: `rowThree_closed_right_of_cofinal_rowOne`, the law with δᵢ ≤₁ δ added. It is not read, built or filed here.

Texts for the blocked list, the note, `PROVISIONAL-GEMINI.md`, `ROADMAP.md` and `ROADMAP-DETAILS.md`: `texts.py`.
