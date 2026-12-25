# Brief 2: does every Mixed tape have a least copy? (MIXED-MINIMA, rows 11 and 30)

25 December 2026. For a model or person who takes this over. Collected from our files; nothing here is new. Our own agents (Claude, Opus 5.6) were stopped at parts of this target by a safety check of the software (rows 11 and 30 of `lanes/main/BLOCKED-OPUS56.md`). The target is open to others. **Paths:** repository: `/home/other/storage/projects/palace2/projects/logic-unity` (in some set-ups `/srv/vault/projects/logic-unity`). Lean modules: `lean/LogicUnity/CrossRepo/`. N:x is `lanes/main/agents-2026-12-23/x/NOTE.md`.

## The question

A *word* is a term in one letter for repeated application. In the finite Laver tables, with 2ᴺ elements, a word g has a *critical index* and acts on numbers: "g sends i to k" means that applying g to the left power number 2ⁱ gives a word with critical index k (`sigN`, `actN`; for an actual embedding, g sends the i-th critical point to the k-th).

A *tape* is a finite list of rows, each a list of places with a step l. A *chart* of it is an increasing list of numbers, one for each place, so that every row passes: if the row reads y₀ < … < yₘ, one word has critical index y₀ and sends each yᵢ to yᵢ₊ₗ (`Admitted`). A chart is *least* if it is at every place at most every other chart (`Least`). *Total F*: Laver's function F is total (`Leveled`); it follows from a large cardinal, and no proof without one is known to us.

**Under total F, does every Mixed tape have a least chart?** Lean, over the base ε: `MixedLeast` (`RoadCrossRootMainBenchMixed`). For no Mixed tape is it known. The shortest one is the *seed* (Lean `BOGainLimit.gainLimit`), with eight rows and ten places:

    (0,1,2)/1 (0,1,2,3)/1 (0,1,2,3,4)/2 (0,1,2,3,4,5)/3 (3,4,5,6)/1 (3,4,5,6,7)/2 (5,6,7,8)/1 (0,1,2,6,8,9)/3

(row/step, `gain_rows`). Every other Mixed tape has at least 22 rows.

## The exact remainder for the seed: five statements

Take the values one after another, each the least possible for the ones before (`Greedy v w x y z`; they exist under total F, `greedy_exists`):

| Place | Value | The least number such that one word … |
|---|---|---|
| 1 to 5 | 0, 1, 2, 4, 256 | (proved, `stem_least`, no hypothesis) |
| 6 | **v** | with critical index 4 sends 4 to 256 and 256 to v |
| 7 | **w** | with critical index 4 sends 4 to 256, 256 to v, v to w |
| 8 | x > w | with critical index 4 sends 4 to v, 256 to w, v to x |
| 9 | y | with critical index v sends v to w, w to x, x to y |
| 10 | z > y | with critical index w sends w to y, y to z |

G = [0,1,2,4,256,v,w,x,y,z] is a chart. **`seed_criterion`** (`RoadMixedSeedCriterion`): the seed has a least chart if and only if `∀ i, 5 ≤ i → i < 10 → Step seed G i`. In words, five statements, one for each of the places 6 to 10: *no chart that is at least G at all places before, and larger somewhere there, is below G at this place.*

**All five are open;** none has been derived from the others. They speak of all charts, also of those that do not begin 0, 1, 2, 4, 256.

**No:** one chart with one number below G is enough (`no_least`); then `MixedLeast` is false, under total F [last step by hand]. Two simple forms:
- place 7: t > v and s < w with one word 4 ↦ 256 ↦ t ↦ s (`no_least_of_smaller`);
- place 6: e > 256 and t < v with one word 4 ↦ e ↦ t (`no_least_of_smaller_six`, `GeminiSeedTransport`).

**Yes:** all five are needed. As one sentence (`seed_meet`): with every chart also the list of the smaller numbers of it and G is a chart. This gives the first Mixed tape with a least chart; the others stay open.

## The values v and w

In the literature γ_n is the n-th critical point (our number n) and j₍ₙ₎ the n-th left power of j.

- **Lower bounds [Lean]:** v ≥ 2^(2^2059) (`gain_six`, `four_far`); w ≥ tower(C2 16) (`gain_seven_least`), where tower n = 2^(2ⁿ) and C2 runs 0, 1, 3, 11, 2059, …, C2 (n+1) = C2 n + 2^(C2 n).
- **Literature (search of 25 December, N:open-value): both values are open;** no source found asks for them. Published upper bound: v ≤ N, where γ_N = j₍₁₃₎(γ₁₆); the word j₍₁₃₎(j₍₁₄₎) sends γ₄ to γ₂₅₆ to γ_N ([laver-table-results](https://github.com/hzyhhzy/laver-table-results), commit e293216, under the hypothesis I3; proof on paper, not checked by us; by its README most results there come from an AI system). Whether N is least is not said there. w is not named anywhere.
- **Correction to older notes:** 2^(2^2059) is not "the value that Dougherty expects" for v. He gave it as a possible value of j₍₁₁₎(γ₄) ([II, p. 25](https://arxiv.org/abs/math/9503204)), and Qi refuted this ([arXiv 2501.06733v5](https://arxiv.org/abs/2501.06733v5), Prop. 1.3).
- **An exact number is not needed.** Enough to name v: a proof that every word γ₄ ↦ γ₂₅₆ ↦ γ_t has t ≥ N; or a word with a smaller third point, named, with the same proof. The five statements ask more than v and w.

## What is settled

All in Lean. "Checked": the statements were compared by a second reader. No result by Dot on this target was found on file.

| Result | Module | By | Checked |
|---|---|---|---|
| Stem has the least chart 0, 1, 2, 4, 256 | `RoadStem256` | own | N:audit-10 |
| Seed is the shortest Mixed tape; place 6 | `RoadMixedLeastSix` | own | N:read-4 |
| Place 7; places 8 to 10, `seed_criterion`, `no_least`, `seed_meet` | `RoadMixedLeastSeven`; `RoadMixedSeedCriterion` | own | no |
| Upper bounds and four necessary laws, places 7 to 10; what one word cannot do for the seed | `GeminiMixedSeedPlaces`; `GeminiSeedTransport` | Gemini | N:integrate-gemini-7 |
| Lower bound for every Mixed tape (`mixed_floor`) | `GeminiMixedMinimaResidual2` | Gemini | no |
| A valid tape with four rows, not Mixed, has no least chart under total F | `Counter.no_least`, `counter_not_mixed` | own | N:audit-10 |

## What was tried and does not reach

- **The simple law** "a larger number earlier never allows a smaller one later" is false for single words [computation, 2²² elements]: 4 ↦ 8 ↦ 16 exists, but 4 ↦ 7 ↦ t needs t ≥ 22. It says nothing yet about 4 and 256 (N:seed-criterion, section 5).
- **Carrying that failure over to 4 and 256 by one word** fails: the word also raises the target (`transport_destroys_failure`), its image is at least 2^(2^2059) (`transport_to_seed_four_far`), and a word that fixes 256 lowers nothing below v or w (`fix_seed_cannot_beat_six`, `…_seven`). Other ways are not excluded. `no_least_of_returns` would give "no", but has an open hypothesis.
- **Applying one word to another** moves images up or leaves them; it gives "every larger number is possible" (`quad_raise`), not a smaller one (N:least-seven, section 3).
- **Table search** up to 2²³ elements: no case at place 7, a weak test; 4 and 256 are out of reach (N:least-seven, section 4). **`floorChart`** as the least chart: it is no chart (`floor_not_admitted`).

## Read first

1. N:seed-criterion, then `RoadMixedSeedCriterion.lean` from "Places 8 to 10" on; N:least-six, N:least-seven, N:open-value.
2. The headers of `GeminiSeedTransport.lean` and `GeminiMixedSeedPlaces.lean`.
3. `lanes/main/mixed/EXPOSITION.md`, section 4; `ROADMAP-DETAILS.md`, "MIXED-MINIMA".

## How to deliver

- First a claim file `YYYY-MM-DD-HHMM-<name>.md` in `/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/claims/` (target, planned files, `Status: CLAIMED`; at the end `DONE` or `ABANDONED: <reason>`). Look for newer claims first.
- New Lean modules only, under a new name; no change to existing files, nothing deleted. One build at a time, through the guard: `lanes/main/agents-2026-12-23/tools/build.sh <log file> LogicUnity.CrossRepo.<Name>`. Who can write only into the inbox puts the files there and checks as in `PROMPT-gemini-web.md`.
- No `sorry` or `native_decide`; axioms only propext, Classical.choice, Quot.sound. A memo gives each theorem with all hypotheses, what stays open, and what is only by hand or computed. Partial results are welcome; all are provisional until we have compared the statements.
- `PROMPT-gemini-web.md` lists this target as parked until there is a new method for exact critical values. Whether to start it anyway is the user's decision.
