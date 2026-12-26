# Overview of four texts on patterns of resemblance, Bashicu matrices and Laver patterns

25 December 2026 · Written by a language model (Claude, Opus 5.6). **Draft; not sent to anyone.**

Carlson's **patterns of resemblance** are finite configurations of ordinals with relations α ≤ₖ β: "α is a Σₖ-elementary substructure of β", where the relations themselves belong to the language. Rₙ has ≤₁, …, ≤ₙ; Rₙ⁺ also has addition. The **core** is the set of ordinals that occur in least copies of finite configurations. **Bashicu matrices** are finite lists of columns of numbers with a rule that makes them smaller; the standard ones are well-ordered (Hunter). |T| is the proof-theoretic ordinal of T; Z₂ is second order arithmetic. The texts can be read separately: **A** `additive-text`, **W** `walls3-text`, **L** `total-f-text`, **P** `patterns-text`.

## 1. Main statements

**Lean**: checked in our library, no hypotheses. **Lean + outside**: checked by Lean together with projects of other people, whose proofs we have not read. **By hand**: on paper only.

| | Statement | Grade | Text |
|---|---|---|---|
| 1 | The core of R₂⁺ has order type \|Π¹₂-CA₀\|, and so have the standard matrices with three rows | *Matrices ≤ core*, and the core as a union of explicit computable well-orders: Lean. *\|Π¹₂-CA₀\| ≤ matrices*: Lean + outside. ***Core ≤ \|Π¹₂-CA₀\|*: the count of the strength is by hand**, and cites a theorem on β₂-models | A |
| 2 | For n ≥ 1 the matrices with n+1 rows are at most as long as the core of Rₙ⁺, those with n rows at most as long as the values of pure patterns of order n. So the core of Rₙ⁺ has length at least \|Π¹ₙ-CA₀\|, and all orders together reach at least \|Z₂\| | Matrices: Lean (the idea for pure patterns is koteitan's). Theories: Lean + outside | A, P |
| 3 | The core of R₁⁺, the core of R₂ and the matrices with two rows have the same order type, Wilken's 1^∞ (values known before) | Lean | A |
| 4 | In R₃ every pattern has exactly one minimal covering, and it is an exact copy. The core of R₃ is not an initial segment of the ordinals (this last part was known) | Lean; full proof also on paper | W |
| 5 | For orders 2 and 3 some pattern has a least value that no standard matrix with as many rows has | Lean | P |
| 6 | Neither "Qi's function f on Laver patterns is total" nor "every such pattern has a rank" is derivable from Z₂, even with all true Π⁰₁ (for f) or Σ¹₁ (for ranks) sentences added | Lean + outside | L |

## 2. What we ask of a reader

| Text | Right reader | Questions that matter |
|---|---|---|
| **A** | (i) Someone who has worked on R₂⁺: G. Wilken, T. Carlson. (ii) Someone who knows β-models and second order arithmetic | (i) Are our R₂⁺ and its core the usual ones, and how does the value fit Wilken's printed claim (section 3)? (ii) Is section 6 right, the count by hand? |
| **W** | Someone who knows the papers on R₂ and R₃ | Is uniqueness for order 3 known? Does the proof extend to order 4? |
| **L** | A proof theorist; for the credits R. Qi, hzyhhzy | Do the formal sentences of section 1 say what they should? Is anything credited wrongly (section 9)? |
| **P** | Someone who knows matrices and patterns: koteitan, R. Hunter | Were the bounds on order types known? Is an upper bound for order 3 known? |

With time for one thing only: text A, section 6 or question (i).

## 3. What is not claimed

- **Wilken's sentence (2021).** He claims, without a printed proof, that notations from the first ω weakly inaccessible cardinals cover the core of R₂⁺. As we understand these notations, statement 1 gives a larger value. We may have misread a definition. This is a question, not a correction.
- **Carlson's expectation (2001)** that the core of R_ω, with all ≤ₖ, yields a notation system for the ordinal of Z₂. We have "at least". If copies keep all the infinitely many relations, the core is strictly longer, but his paper does not settle that this is meant. We neither prove nor refute it.
- **Compensation** (conjecture of Carlson, reported by Wilken: order n with addition matches pure order n+1). Proved here for n = 1; for n = 2 one half, R₂⁺ is not longer than R₃, which rests on statement 1; nothing for n ≥ 3.
- **Upper bounds by a theory for orders n ≥ 3:** none.
- **Laver patterns:** not that f is total, nor that all ranks exist. The known proofs use large cardinals.

*How the work was done.* Proofs and texts are by sessions of a language model, mainly Claude (Opus 5.6); some older parts of the library are by other models. Lean is the only independent check. The count in A had a second reader, another session of the same model. **No person outside the project has read any of it.**

## 4. How to check it

A person has to check that the definitions are the right ones. Five files have definitions and statements only and rest on mathlib alone. In brackets: the number of formal definitions, without the statements.

| File | For | To read |
|---|---|---|
| `RoadOrderThreePlain` | 4, and the core in all others | sections 1–3 (28); for the core alone 1 and 3 (18) |
| `RoadStrengthPlain` | 2 | also its sections 1–2 (18) |
| `RoadCoreTwoPlain` | 1 | also its sections 1–3 (11); the program (18 more) |
| `RoadCompensOnePlain` | 3 | also section 3 of `RoadStrengthPlain` (5) |
| `RoadRomegaPlain` | R_ω | also its sections 1–2 (10) |

The proofs are in the files with `Proof` added to the name; their last lines print the axioms used (`propext`, `Classical.choice`, `Quot.sound`). Statement 5 is stated on the definitions of the library only (`gap_two`, `gap_three`); for 6 see L, section 10.

Lean 4.32.0-rc1, mathlib `360da6f`; in the folder `lean`, for example

    lake build LogicUnity.CrossRepo.RoadCoreTwoPlain         (statements)
    lake build LogicUnity.CrossRepo.RoadCoreTwoPlainProof    (proofs)

The proofs use more than 2,600 modules, some in three neighbouring repositories. All are private at present and can be made available; the commands were not tried on a fresh copy.

**Outside projects**, cited and not copied. For none did we find a licence for the whole.
- github.com/apgoucher/z2_eq_bm4, `fd800ecc`: |Z₂| is the type of all standard matrices. (One subfolder is under Apache 2.0.)
- github.com/hzyhhzy/proof-theoretic-ordinal-results, `dc3aa06`: |Π¹ₙ-CA₀| is the type of the matrices with n+1 rows.
- github.com/hzyhhzy/laver-table-results, `e293216`: used for f in statement 6.

They are made for a newer Lean; with ours they compile after small changes that we made in proofs, none in statements or definitions. The files that join them to our library were replayed by Lean's kernel with everything they import.
