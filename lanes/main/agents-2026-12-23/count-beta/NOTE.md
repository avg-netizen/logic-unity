# count-beta: chains of β-models from the chains of the outside project (piece P2b)

Lane B, 25 December 2026. Rows 33 and 35 to 39 were not touched. No safeguard stop.

## Verdict

**P2b is proved [sandbox], in a stronger form than asked.** With it, statement (R) of `count-lean/NOTE.md`, section 5, is a theorem for the models of `theory 2`, and fact F2 with it. The count itself (P3 to P7) is as open as before.

File: `outside/BetaModels.lean`, namespace `QiOutside.Chains`. It imports lane D's `ModelChains.lean`, which I did not change. Axioms: propext, Classical.choice, Quot.sound; no sorry. No kernel replay.

## Names for lane D

| Name | Statement |
|---|---|
| `beta_reflection` | for n ≥ 1, `BetaReflection n`: each M ⊨ `theory n` has `BetaChains M n`, as the outside project defines it |
| `beta_chains hn hm` | the same for one M |
| **`chains hn hm X t`** | the form for P6: codes f 0, …, f (t+1) of models of ACA₀, X in f 0, each a member of the next one, and for **any** i < j: `Same n (f i).sets (f j).sets` |
| `Same h A U` | each formula in `Mix h` has the same truth value in A and in U, for all assignments of number and set variables that are equal |
| `Mix h` | made from arithmetical formulas and formulas in `Cls u j`, j < h, by all connectives and by quantifiers over numbers |
| `Cls u j` | Σ¹ₖ (u = false) or Π¹ₖ (u = true), **k = j + 1**, without prenex form: arithmetical formulas; "and", "or", "implies"; "not", which changes u; for Σ quantifiers "there is a set", "there is a number"; for Π the two dual ones; everything of lower level |
| `cls_of_prefix`, `mix_of_prefix` | the prenex formulas `Prefix u k` of the outside project are in these classes |
| `same`, `chain_of_reflection` | the general steps: closed sets that agree on the tests agree on `Mix` |
| `Rep`, `rep` | the normal form |

## Is it the statement that P6 needs?

- **`BetaChains` alone is true but inconvenient.** It speaks only of literal prenex Σ¹ₙ formulas and only of agreement with the last model. The questions (t1), (t2) have the form "there is N with a Π¹₁ part and a Σ¹₁ part", which is not literally prenex, and step 5 reads Boolean combinations. So I proved `chains`.
- **F2 is `Same 2`.** Boolean combinations of Σ¹₂ formulas are in `Mix 2`; also number quantifiers in front of them.
- **"There is N with (Π¹₁ and Σ¹₁)" is in `Cls false 1` directly** (`up`, `conj`, `ex`). No prenex form and no choice is needed for it.
- **What is not in the class:** "for all numbers n there is a set …" counts as Σ¹ₖ only with choice. It is in `Mix`, so agreement holds for it, but it cannot stand under a further set quantifier at the same level. So the W in `Mod*` is still needed.
- **What the chain does not give:** nothing about truth in M. U and the members are models of ACA₀ and agree with each other only.
- The length t is a true natural number, as in (R).

## How it is proved

The outside project gives closed sets A₀ ∈ … ∈ A_t ∈ U that agree with U on tests: "there is v with an arithmetical property, such that all listed tests of lower levels fail". `rep` brings each formula in `Cls` to this form, by induction on the formula, with the same constant, property and list for all closed sets.

- A further set quantifier, "and", and a number quantifier are done by packing the sets into one, which a closed set allows. "or" is "there is a number 0 or 1".
- A negation of level j is one test at level j + 1. Here `universal` of the outside project is used.
- `encode_b` turns an assignment into one number and one set of A. Then equal tests give equal truth values. Agreement between two members follows through U.

## Build

`scratch/chk.sh` copies the file to the T14, folder N of the sandbox, and compiles it there with lane D's modules, in a few seconds. The compiled module is `BetaModels` in `N/out`, so `import BetaModels` works there. The outside code is only cited.
