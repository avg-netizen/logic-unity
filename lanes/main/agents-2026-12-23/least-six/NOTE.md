# least-six: the shortest Mixed tapes beyond the stem, and their least charts

24 December 2026, Claude (Opus 5.6), subagent. A scoped trial on row 11 (MIXED-MINIMA). No safeguard stopped it.

## 1. What is missing

The question is not settled for the one tape in the scope: neither a least chart nor two incomparable minimal charts. The answer waits first for one number v (section 3). The value v alone does not decide it: later addresses have conditions of their own.

## 2. The list [Lean]

There is one such tape, over every base. "Five rows" in the task are five addresses: the stem has three rows and five addresses. The parser accepts exactly one tape with at most eight rows (`parsed_shortest`; for terms `shortest_iff`), the seed `BOGainLimit.gainLimit`:

    (0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,3,4,5)/3(3,4,5,6)(3,4,5,6,7)(5,6,7,8)(0,1,2,6,8,9)/3

It has five rows beyond the stem and rank C (`seed_rank`). Every other Mixed tape has at least 22 rows plus the rows of a base step, so 24 over the base ε (`next_rows`, from `Parse.beyond`).

"Chart" is the admitted dyadic chart, `Admitted`: ten increasing numbers x₀, …, x₉ that pass the test of each row in the finite Laver tables. "Least" is `Least`: admitted, and at every place ≤ every admitted chart.

Conditions on x₅, …, x₉ behind [0,1,2,4,256] (`gainLimit_base_iff`, Gemini's module, built; statement and definitions read by me, proof checked by Lean only): a word 4 ↦ 256 ↦ x₅ ↦ x₆; a word with critical index 4 that sends 4, 256, x₅ to x₅, x₆, x₇; a word x₅ ↦ x₆ ↦ x₇ ↦ x₈; a word x₆ ↦ x₈ ↦ x₉.

## 3. The value on which the answer rests

**v = the least t such that some word has critical index 4 and sends 4 to 256 and 256 to t** (`Triple 4 256 t`).

- Behind [0,1,2,4,256] the sixth address may be t exactly if `Triple 4 256 t` (`six_iff`, no hypothesis).
- Under `Leveled`: v exists (`triple_exists`), and a least chart of the seed begins [0,1,2,4,256,v], with v ≤ the sixth address of every chart (`gain_six`). So if some chart has a sixth address below v, the seed has no least chart.
- *Corrected 25 December (`../open-value/NOTE.md`): "expected value" below is out of date. Dougherty's possible value was for another critical point and is refuted by Qi; v is open, with a named upper bound.*
- v ≥ 2^(2^2059) (`four_far`, older). Whether v is this number is open: the older notes report it as Dougherty's expected value (Critical points in an algebra of elementary embeddings II, §8, arXiv math/9503204), proved by him one level lower only. I did not open the paper again.

Two things would still be needed after v: that no chart, also none that begins otherwise, has a sixth address below v; and the same question at the addresses 6 to 9.

## 4. A correction

`floorChart` = [0,1,2,4,256, 2^(2^2059), tower(C2 8), …], the chart of the older lower bounds, was recorded as "the least chart if it is admitted", and its admission as open. **It is not admitted** (`floor_not_admitted`, no hypothesis). In every chart of the seed the seventh address is at least tower(C2 16) (`gain_seven`): the word x₃ ↦ x₄ ↦ x₅ ↦ x₆ gives two triples from x₃, so four from x₂, so sixteen words from x₀. So `gain_least_of_admitted` and the condition U1–U4 have a false hypothesis; the lower bounds `gain_floor` stay true, and so does the open question about v (U1).

This does not say that the seed has no least chart.

## 5. What rests on whom

- Stem, 256, reduction to five addresses, `gain_words`, counting lemmas, `four_far`: earlier Claude sessions (Fable 5.2), in the library.
- Lower bound for every Mixed tape (`mixed_floor`) and `gainLimit_base_iff`: Gemini, `GeminiMixedMinimaResidual2`, in the library. The Lean proofs here use neither. For the seed its lower bound is `floorChart`, so it is not attained there.
- The two statements of section 4: first in Gemini's draft `GeminiMixedMinimaFloorRefutation` (claim 2026-12-23-2032, abandoned; the draft does not compile and is not in the library). I found them by hand before I read the draft, though I had seen the claim. The proofs here are separate. The draft has larger bounds for the addresses 7 to 9, and says the same of other Mixed tapes; neither was checked here (outside the scope).
- All these theorems use definitions and lemmas from older modules on the list of modules ascribed to Gemini, among them the action `actN` itself (`AppFiniteCriticalAction`); see `scratch/closure.log`.

Newer claims on this subject: none found in the claim folder or the library besides these (search by file name).

**Checks.** `lean/LogicUnity/CrossRepo/RoadMixedLeastSix.lean`: official build and kernel replay exit 0, three standard axioms. No second reader yet.

## 6. Texts

ROADMAP-DETAILS.md, MIXED-MINIMA. Old: "From address 5 on: every admitted chart of the eight-row gain limit lies at or above `floorChart`, which is the least chart if it is admitted (`gain_floor`, `gain_least_of_admitted`); this waits for exact values that are open in the literature [source: Dougherty II §8]."

New: "From address 5 on: the eight-row gain limit is the only Mixed tape with at most eight rows (`shortest_iff`). Under `Leveled` a least chart of it begins [0,1,2,4,256,v], where v is the least t such that some word has critical index 4 and sends 4 to 256 and 256 to t (`gain_six`); v ≥ 2^(2^2059), and the exact value is open in the literature [source: Dougherty II §8]. Every admitted chart lies at or above `floorChart` (`gain_floor`), which is not itself admitted (`floor_not_admitted`) [Lean; `RoadMixedLeastSix`, N:least-six, no second reader yet]."

`mixed-minima/STATE.md`, Residual 2, needs the same correction (a line at the end is enough). `lanes/main/mixed/EXPOSITION.md`, section 4, stays right.
