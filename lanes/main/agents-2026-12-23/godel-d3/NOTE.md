# The third condition of Gödel's second theorem, for the coded system PAT

24 December 2026 · Claude (Opus 5.6), subagent · claim `godel-d3` · component 5, not a blocked row. No safeguard stopped this work.

**Answer.** If a formula ∃x θ, with θ bounded and without set variables, is true in a model of RCA₀ at the values v, then the same formula with the numerals of v has a coded derivation in that model (`sig_comp`). From this follows the third condition, B φ → B(B φ), derived in RCA₀ and in Peano arithmetic (`d3_of`). Both have **one hypothesis, `Gen`**: the first condition for formulas with free variables. It is lane F's piece (`gen`, claim `godel-conditions`).

## Missing, and weak points

1. **`Gen` is a hypothesis.** It says: a formula without set variables that is true in all models of RCA₀ for all values has a derivation in every model of RCA₀, for all closed codes in place of its variables. Until it is a theorem of the library, nothing here holds without it.
2. **`d3_of` is stated for every B with two properties; no B is given here.** (a) Each B φ is ∃x θ with θ bounded. (b) In every model of RCA₀, B φ says "φ has a coded derivation". F's B = β(numeral of the code) should have them; this is not checked.
3. The library's definitions of `Der`, `need`, `cF`, `nm` are taken as they are. `cF`, `gc`, `nm` are F's (`RoadWeakBaseUnprovCode`).
4. No second reader yet.

## 1. Which system, which models

- **System: PAT**, the sequent system of `patArSent`. "A is derivable" is `Dv {A}`: some d with `Der d` whose end sequent has no formula except A. The rules on finite sets (`Dv.*`) and "A, ¬A for each coded formula A" were in the library. The usual system `HDer` was not used.
- **Models: all models of RCA₀**, with nonstandard numbers. The sentences B φ → B(B φ) have no set variables, so `cons_rca` carries them to Peano arithmetic (`PAx`).
- Set variables: `θ : Fml Syn.Tm (n+1) 0` with `Bdd θ` is enough. There is no free set variable, `Bdd` admits no set quantifier, and = is only between numbers.

## 2. The proof

All general laws of arithmetic inside PAT come from `Gen`, through one rule: what follows from φ in all models of RCA₀ is derivable if φ is (`con`).

| Step | Name | Induction inside the model |
|---|---|---|
| nm x + nm y = nm (x+y), nm x · nm y = nm (x·y) | `add_nm`, `mul_nm` | Σ⁰₁, on y |
| a term at numerals = the numeral of its value | `val_nm` | none (outside, on the term) |
| a < b, ¬ a < b, = and ≠ | `lt_nm`, `nlt_nm`, `eq_tm` | none |
| if φ(nm a) is derivable for all a < b, so is ∀x < nm b φ(x) | `all_lt` | Σ⁰₁, up to b |
| bounded formulas: derivable if true, refutable if false | `bdd_comp` | none more (outside, on θ) |
| ∃x θ | `sig_comp`, `sig_comp_sent`, `sig_comp_at` | none |

**More induction than Σ⁰₁ was not needed, and terms made no trouble.** "F(x) has a derivation" is Σ⁰₁ because the code of a formula is a function of the codes of its variables (`fn_cF`).

**What the evaluation of codes in N:gentzen-coded gives.** Not the numerals and not the values: `ev`, `Tru`, `Fls` say what a code means, not that it is derivable. Used from there and from the module on the usual system: the rules `Dv.*`, and `fo_fm` (A, ¬A), which is needed for modus ponens (`dv_mp`).

## 3. Joining it to F's part

- F's `gen` (draft of 24 December) has the same content as `Gen`, with φ and c implicit. So `Gen` should be `fun φ a h 𝔐 _ c hc => gen a h hc`; not compiled here.
- For B φ = β.at (nT m) with β = ∃x θ, `sig_comp_at` is the case needed; `d3_of` gives the form of `Cond.D3`.

## 4. Files and checks

`lean/LogicUnity/CrossRepo/RoadWeakBaseSigComp.lean` (commit b19594f). Official build passed; kernel replay of this module and of `RoadWeakBaseUnprovCode` exit 0 (`scratch/replay.log`). Axioms of `sig_comp` and `d3_of`: propext, Classical.choice, Quot.sound; `Gen` is a hypothesis, not an axiom.
