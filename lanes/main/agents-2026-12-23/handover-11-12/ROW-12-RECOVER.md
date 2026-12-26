# Brief 1: which embeddings do the finite patterns determine? (RECOVER, row 12)

**Added 25 December, afternoon:** n = 6 is settled (`GeminiRecoverAtlasSix`); open is every n ≥ 7 (`recover_iff_from_seven`). For n = 7 only the points in [γ(3), μ₄) are left, for n = 8 those in [σ, γ(4)), for n = 9 those in [μ, γ(4)); for every n the points below μ and from γ(n−2) on are done. Several families of words are settled for any number of points. All this, with what repeats what: N:integrate-gemini-8. For two points and two words there is more, by the shift of the words, and for any number of points all words composed from w, w·w, w·(w·w), … are settled: N:integrate-gemini-10, section 2; N:integrate-gemini-11, section 1; N:integrate-gemini-12, section 3. The text below is the state before.

25 December 2026. For a model or person who takes this over. Collected from our files; nothing here is new. Our own agents (Claude, Opus 5.6) were stopped twice at this target by a safety check of the software, each time after a few minutes (rows 12 and 24 of `lanes/main/BLOCKED-OPUS56.md`). The target is open to others. **Paths:** repository `/home/other/storage/projects/palace2/projects/logic-unity` (in some set-ups `/srv/vault/projects/logic-unity`). Lean modules: `lean/LogicUnity/CrossRepo/`. N:x is `lanes/main/agents-2026-12-23/x/NOTE.md`.

## The question

A *mover* is an elementary embedding of V_o into itself, o a limit, that is not the identity (Lean: `z : Self ho`). For movers a, b let a·b be a applied to b. *Words* in one letter, with application and composition, turn a mover z into further maps; the left powers are z₁ = z, z₍ₘ₊₁₎ = zₘ·z. Let γₙ be the critical point of the left power number 2ⁿ.

A *finite pattern* says, for finitely many points below o and a finite set W of words, which point is less than which, and which word sends which point to which; negative facts count too. z *shows* it if some points below o fit (`Observes`, `RoadRecoverPattern`; the points may differ from mover to mover).

**Do any two movers z, z′, on any two limits o, o′, show the same finite patterns? If not, which do?** The answer sought has no Lean name. Without a mover the question is empty; that there is one is a large cardinal hypothesis.

## The exact remainder: a statement on finite tables

For a point x < o and a number n, the *table* of x takes the values at x of the left powers number 1 to 2ⁿ; it notes which of them are below γₙ, and how those compare. `Atlas z n` (`DotRecoverFullOrbitAtlas`) is the finite set of all tables that occur for some x. Each table is finite, but which tables occur depends, as far as known, on z.

- **All finite patterns:** every pattern that z shows is shown by z′ if and only if **`∀ n, 6 ≤ n → Atlas z n ⊆ Atlas z' n`** (`recover_iff_from_six`, `GeminiRecoverAtlasBridge`).
- **Two points only (row 24):** the same with a coarser table, **`∀ n, 6 ≤ n → EqBandAtlas z n ⊆ EqBandAtlas z' n`** (`two_recover_iff_from_six`, `GeminiRecoverTwoPoints`). An entry notes a word that moves x to y, x < y < γₙ, between which γₖ the points x and y lie, and which left powers also send x to y. The first inclusion at n gives this one at n (`eqBandAtlas_subset_of_atlas`).

Both hold with equality for n ≤ 5. **Open: every n ≥ 6**, already n = 6. For the first form, inclusion for arbitrarily large n is enough (`recover_iff_arbitrarily_high`); and if it fails, one point x is a witness at every n from the first failure on (`failure_iff_first_missing`).

**Yes** (for all z, z′): finite patterns do not tell movers apart. **No:** a pair z, z′ and a pattern, or a table for one n, that does.

## What is settled

All in Lean. "Checked": the statements were compared by a second reader; the proofs rest on Lean.

| Result | Name, module | By | Checked |
|---|---|---|---|
| Points that are critical points of words: all movers show the same | `named_invariant`, `RoadRecoverPattern` | own | no entry found |
| a·v and v show the same, W finite | `app_observes_iff`, `RoadRecoverApply` | own | no entry found |
| One point, any two movers | `one_invariant`, `RoadRecoverOne` | own | N:read-4 |
| All patterns ↔ tables for every n; a map made from several movers shows the patterns of one of them | `recover_iff`, `atlas_iff` (`DotRecoverFullActualOrbitIff`, `…OrbitAtlas`); `multi_age` (`DotRecoverFullAgePalette`) | Dot | only the definition of the tables, N:clean-up-4 |
| Tables equal for n ≤ 5; there are 2, 3, 4, 7, 8, 16 of them for n = 0, …, 5 | `atlas_eq_of_le_four`, `atlas_five_eq` (`GeminiRecoverUnrelatedMovers`, `…2`); `atlas_eq_through_five` | Gemini | N:clean-up-4 |
| The remainder from n = 6, all patterns | `recover_iff_from_six`, `GeminiRecoverAtlasBridge` | from Dot's and Gemini's results | no entry found |
| Two points: no word of W from one to the other; W with one word; the remainder from n = 6 | `two_invariant_of_no_edge`, `two_invariant_singleton`, `two_recover_iff_from_six` | Gemini | N:integrate-gemini-3 |
| Any finite number of points: no word of W between different points; W with one word; points that come from one point by words, below γ₅ | `fin_invariant_of_no_edge`, `fin_invariant_singleton`, `singleOrbit_invariant_below_gamma_five` (`GeminiRecoverMultiPoints`) | Gemini | N:integrate-gemini-7 |

Too strong: the header of `GeminiRecoverUnrelatedMovers` says that it resolves row 12. It proves the case n ≤ 4.

## What was tried and does not reach

- **Critical points alone.** One pattern with three words occurs for every mover, but never on its critical points (`two_not_named_witness`). Where all images lie among the γₖ does not fix the table: up to 2ᵐ different tables share the same places (`exponential_band`, `named_thresholds_not_enough`; Dot, for every mover, so this separates no two movers).
- **The laws of the algebra alone.** For actions that are not movers the answer is no already at one point, if Laver's function is total (`separation`). So a proof must use that z and z′ are movers.
- **The proof for one point** uses only order and critical points; these do not decide for which x ≠ y a word sends x to y (N:recover-one, section 3).
- **The relation a∘k = (a·k)∘a** gives no comparison of two movers: by `multi_age` both sides lead to the same one [hand, N:recover-pair].
- **n = 6 by a list as for n = 5.** Gemini's draft `GeminiRecoverStageSix.lean` (3216 lines, copy in `agents-2026-12-23/integrate-gemini-7/not-filed/`) has more than 100 errors, the first where the check of the table with 128 elements exceeds the recursion depth. Nothing in it counts as proved; its claim still says CLAIMED.
- On file, unproved: for movers a, b on one o and y least with x ≤ b(y), (a·b)(x) < a(x) iff x < a(y) [hand, N:recover-pair].

## Read first

1. `tracks/A-reflection-algebra/notes/A-R2460.md` (one page on the remainder), then `GeminiRecoverAtlasBridge.lean` and the definitions `output`, `sig`, `Atlas` in `DotRecoverFullOrbitAtlas.lean`.
2. `GeminiRecoverTwoPoints.lean`, from `EqBandSig` on; for the method at n = 5 `GeminiRecoverUnrelatedMovers2.lean`.
3. `ROADMAP-DETAILS.md`, "RECOVER"; N:recover-one; N:recover-pair.

## How to deliver

- First a claim file `YYYY-MM-DD-HHMM-<name>.md` in `/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/claims/` (target, planned files, `Status: CLAIMED`; at the end `DONE` or `ABANDONED: <reason>`). Look for newer claims first.
- New Lean modules only, under a new name; no change to existing files, nothing deleted. One build at a time, through the guard: `lanes/main/agents-2026-12-23/tools/build.sh <log file> LogicUnity.CrossRepo.<Name>`. Who can write only into the inbox puts the files there and checks as in `PROMPT-gemini-web.md`.
- No `sorry` or `native_decide`; axioms only propext, Classical.choice, Quot.sound. A memo gives each theorem with all hypotheses, what stays open, and what is only by hand or computed. Partial results are welcome; all are provisional until we have compared the statements.
