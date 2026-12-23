# A level with order, addition and multiplication

Agent: Claude (Opus 5.6), subagent, 23 December 2026. Modules `RoadCrossRootMainMeasPrd{Cmp,Term,Pat,Min,Tr,Fact,Copy,Prog,Rec,Dbl,Four,Need,Ex}.lean` (namespace `MainMeasPrd`) and `RoadCrossRootMainBenchPrd{Def,Const}.lean` (namespace `MainBench`).

**Answer.** The level `prd` has seven relations with at most three places: x < y, x + y = z, x·y = z, indecomposable for sums, indecomposable for products, closed, and x^m = y. It passes all five parts of `Level.Passes`, for all regular uncountable θ and all well-orders of the indices (`prd_passes`, `prd_lang`) [Lean]. The six relations of the target are not enough for recovery; powers by marks had to be added, and this is proved (`power_needed`). This holds for a restricted set of patterns (`Good`), not for all patterns with these relations.

## 1. What the level does not show; wrong, weak or missing

- **Every point without a seed is a constant** (`prd_const`), and these are all constants (`prd_const_iff`) [Lean]. For them recovery says only that the relations generate them. Along the empty order recovery is naming of constants and nothing else, as audit 33 found for `decomp`. The content of recovery is about the seeds.
- **x^m = y names the letters without a seed**, each by finitely many steps from ω. It plays the role of `Next` and `Tim` in `fin`. It is a partial relation: x is a letter and m a mark ω^(ω^j), j < ω.
- **Copies that are not images of the least copy exist** (`prd_free`), in every world, but the example is cheap: the pattern "one letter" has the least copy ω, which all embeddings fix, and the copy ω^ω. This shows that the question has the answer yes; it is no measure of content.
- Condition F of `MainBenchContDef` holds (`prd_few`), because the language is finite. Conditions B, C and W are not examined for `prd`.
- **Largest class: not found.** `Good` is sufficient. Of its clauses only one is shown to matter: without ω^(ω^ω) in the pattern there may be no least copy (`omega_needed`). Whether one can drop "the order of the letters is decided", "powers only for letters" or "exponents are given marks" is open.
- **"Smallest set" is meant relative to this list.** The four relations +, ·, closed, powers are enough, and none of the four can be left out. Another relation, for example y = ω^x, might replace two of them; not examined.
- `closed_needed` needs a seed (I nonempty). Without seeds "closed" is not needed [hand].
- The program for least copies is primitive recursive, but it searches. My one attempt to run it, on the six letters of `absP`, was killed and gave no output; I did not establish the cause and did not repeat it. So no least copy has been computed by the program; the one in section 6 is by hand.
- The relations are those of the iterates `times`. No large cardinal is used: θ is any regular uncountable cardinal with the club filter.

## 2. Definitions

- Points: names `Tx I`, sums of ω^(a sum of terms). **Letters** are the points ω^(ω^f), f a term; they are the infinite points indecomposable for both sums and products (`letter_iff`). **Marks** are ω^(ω^j), j < ω. **Closed** letters are ω and the seeds.
- `Good D`: every point is a sum of products of letters by the facts of D; the order of any two letters is decided; closed and powers are said of letters only; an exponent is a given mark; a pattern with powers has the facts x₀^x₀ = x₁ and x₀^x₁ = x₂, which force ω, ω^ω, ω^(ω^ω).
- An embedding of worlds is a renaming of the seeds by a strictly increasing map.

## 3. Names (part 1) [Lean]

| Statement | Theorem |
|---|---|
| order of two points by a primitive recursive program on names | `cmpx_iff`, `cmpx_primrec` |
| sums, products by programs | `addx_iff`, `mulx_iff`, `addx_primrec`, `mulx_primrec` |
| every point has a name | `ptx_onto` |

## 4. Least copies (part 2) [Lean]

| Statement | Theorem |
|---|---|
| copies = values of the words at letters with the facts on letters | `cop_iff` |
| translation into a pattern of `decomp`, same occurrence, same least copy | `tr`, `occ_tr`, `least_tr` |
| without power facts the pointwise minimum on the letters is a copy | `min_ok` |
| with power facts it need not be | `min_fails` |
| without ω^(ω^ω) in the pattern: a copy but no least one, along every order with a first element | `omega_needed` |
| the program for names of the least copy | `nmT`, `nmT_primrec` |

**So the minimum on the indecomposable points works without powers, but recovery fails there; with powers `collapse` is needed.**

How the program finds the least copy: (1) the words give each point as a sum of products of letters; (2) `kv` computes the numbers j of the given marks in a minimal copy from the pattern (this uses `collapse`); (3) with these numbers x^m = y becomes a sum of exponents, and `tr` writes a pattern of `decomp` for the exponents, with added points for the first marks; (4) `leastOf` finds its least copy; (5) the words are evaluated.

## 5. The five parts (part 3) [Lean]

| Part | Theorem |
|---|---|
| Occ | `prd_occ` |
| Least, Compare, Agree | `prd_uniform` (`prd_test`: one primitive recursive test for all worlds) |
| Recover | `prd_recover`, from `rigid` |
| all five | **`prd_passes`** |
| finite language; two worlds embed in one | `prd_lang`, `prd_common` |

**Which relations recovery needs.** `four_iff`: a map between two worlds is a renaming of the seeds iff it carries the true facts of x + y = z, x·y = z, x^m = y, and closed letters, to true facts. Conversely, for each of the four there is a map of a world into itself that keeps the six other relations, true and false (closed: for letters), and is no renaming:

| Left out | Map | Theorem |
|---|---|---|
| x^m = y | on exponents of letters, all j ↦ j + 1 | `power_needed` |
| closed | adds 1 in front of the exponent of letters with a seed | `closed_needed` |
| x·y = z | adds one to exponents n with 2 ≤ n < ω: ω^n ↦ ω^(n+1) | `mul_needed` |
| x + y = z | doubles all coefficients of the normal form except the first (`Ch`) | `add_needed` |

For the level: `prd_need`, such a map carries the copies of all patterns without this relation to copies and is no embedding. The relations <, indecomposable for sums and indecomposable for products are not needed for recovery; they are used to state the patterns.

## 6. Examples

- `absP` (`min_fails`): letters ω, ω^ω, ω^(ω^ω), m, a, b with ω^ω < m < ω^(ω^ω) < a < b and a^m = b. Two copies have (m, a, b) with exponents (3, ω⁴, ω⁴+ω³) and (4, ω³, ω⁴); the minimum would need ω³ + ω³ = ω⁴. The least copy is m = ω^(ω²), a = ω^(ω^(ω+1)), b = ω^(ω^(ω²)) [hand].
- `omP` (`omega_needed`): letters m < e < k < d with m^m = e, k closed, not k^m = d. For m = ω the point d cannot be the next letter after k; for m = ω^ω it can. The two copies have no common lower copy.

## 7. Checks

- Official builds: exit 0 (`scratch/build-summary-1.log`, `build-summary-2.log`). No `sorry`, no `native_decide`.
- Axioms: 503 declarations scanned, only propext, Classical.choice, Quot.sound (`scratch/AxPrd2.log`).
- leanchecker: exit 0 on all 15 modules and on `RoadCrossRootMainBench` (`scratch/kernel1.log`, `kernel2.log`). `MainMeasPrdRec` was changed after the first run; it and `MainBenchPrdDef` were built and checked again.
- Not audited by a second reader.

## 8. Suggestions for ROADMAP.md

- `prd` passes the test with order, sums and products; finite language; no large cardinal. State with it: restricted patterns; points without seeds are constants; powers by marks are an added relation and needed.
- Row `prd` in the table of `RoadCrossRootMainBench.lean` (not added, not authorised).

## 9. Next target

The largest class of patterns with least copies: drop the clauses of `Good` one at a time, first "the order of the letters is decided", each with a proof or a counterexample. Second: conditions B, C, W of `MainBenchContDef` for `prd`.
