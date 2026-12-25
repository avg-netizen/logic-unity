# ladder-use: what the maximal order types say about tapes, ranks and heights

25 December 2026 · Claude (Opus 5.6), subagent · claim `ladder-use`

**Answer.** On the recognized (Mixed) tapes the bound holds for every well-founded order and every monotone function, but for the rank it says less than what was known: the ranks there have the type φ(1,0,1,0), and the bound is φ(1,1,Γ₀+1,0). Outside Mixed the ladder bounds nothing on the classes `OrdK`, `OrdC`, `OrdA`, `OrdB`, `OrdE`: their ranks are all ordinals below the height H, and H is larger than every number of the ladder. So on these classes no order that is monotone for the rank can be read off trees over Σ [Lean; no second reader].

## Missing, and weak points

1. The bounds φ(1,1,Γ₀+1,0) and φ(1,1,φ(ω,0)+1,0) are proved for the base ε. Over another base the covering of the parser has names below φ(4,0,0,3) only (`base_names`). Covering "by some legal sources" does not depend on the step (`Cvb.cvr_change`); that the parser over another step gives the same relation was not carried over.
2. That H is a lower bound is a negative statement: it excludes readings into the ladder. It gives no maximal order type for `covA` or `covE`. No upper bound for these is known to me.
3. `covA_max` is written out for `covA`. For `covE` the same follows from `class_max` with `covE_wqo`, `covE_rank`, `covE_refl`, `covE_trans`, `ordE_ranks`; not written in Lean.
4. The table below lists the relations I found by searching the modules and notes for coverings and well-quasi-orders. It may not be complete.

## Theorems (modules `RoadWeakBaseLadUse{Gen,Tape,Cone}`)

| Statement | Name |
|---|---|
| r has names below μ; ◁ is well-founded and transitive, and r x y excludes y ◁ x. Then each x has a rank below μ in ◁ | `Names.rank_lt` |
| The values of a function to the ordinals that is monotone for r are ordered like ordinals below μ | `Names.values` |
| If in addition each ordinal below θ is a value, then θ ≤ μ | `Names.all_le`, `MaxType.all_le` |
| **Recognized tapes: heights and sets of values below φ(1,1,Γ₀+1,0)** | `rec_height`, `rec_values` |
| Canonical codes: the same with φ(1,1,φ(ω,0)+1,0) | `cod_height`, `cod_values` |
| Over each supported base the ranks of the recognized tapes have exactly the type φ(1,0,1,0); this is smaller than both bounds | `rec_ranks`, `rank_below` |
| φ(4,0,0,3) < H | `kt_low` |
| A class in which each tape has a rank and each ordinal below θ occurs as rank: a relation monotone for the rank has a maximal order type ≥ θ, if it has one and is a WQO | `class_max`, `class_large` |
| **On no class that contains the chain cones is there a map f to the trees over Σ such that "f(P) embeds in f(Q)" implies rank P ≤ rank Q; nor one to the recognized tapes with their covering** | `no_reading`, `no_reading_rec` |
| A maximal order type of `covA` is at least H | `covA_max` |

The first three are in the namespace `WeakBase.MaxTy`, like the names of `max-types`, and so are those on Mixed; the last four are in `RoadWeakBaseLadUse`.

*Proofs.* Heights: let all elements below x in ◁ be in the set of the name W. If y ◁ x, then nothing below y is above y in r, so all of it is in the set of W/y, which has a smaller value; by induction the rank of x is at most the value of W. Values: apply this to "f x < f y". Classes: the ranks are such values. No reading: a map f as described would pull the names of `kt_max` back to the chain cones, so H ≤ φ(4,0,0,3).

`no_reading` strengthens `no_exact_map` of N:cover-orda, which excludes only maps that carry `covA` exactly, to terms over five symbols.

## The table: "U covered by V ⟹ rank U ≤ rank V"

| Where | Relation | Monotone for the rank? | Does the ladder bound the type of the ranks? |
|---|---|---|---|
| Mixed, any supported base | `Parse.covers` | **true** (`Parse.covers_mono`, also between two bases F ≤ G) | yes, but not sharply: φ(1,0,1,0) is exact (`rec_ranks`) |
| Canonical codes | `Covers` | true (same theorem; `compatible`) | the same |
| Canonical codes | `RCov`, by positions of rows | true: not V ≺ U (`MixedRows.not_before`), a WQO (`rcov_wqo`) | its own maximal type is open; at least φ(1,0,1,0) [hand, from `MaxType.all_le`]. That it contains `Covers` is seen on 6369 tapes, not proved |
| Recognized tapes | the relation of N:rows-recognized-2 | true for the order of the values (`rs_not_less`) | its own maximal type is open |
| Recursive class `TreeBase` | `cov`, `covT`, `own` | true (`cov_rank`, `covT_rank`, `own_rank`), WQOs | not looked at; the type of the ranks was not computed |
| `OrdP`, `OrdW` | `covP`; `covW`, `covL` | true (`covP_rank`, `covW_rank`, `covL_rank`), WQOs | open; the types of the ranks were not computed |
| `OrdA`, with `OrdC`, `OrdK` inside | `covA` | true (`covA_rank`), WQO | **no**: at least H (`covA_max`) |
| `OrdE`, with `OrdB` inside | `covE` | true (`covE_rank`), WQO | **no**: at least H (point 3 above) |
| Chain cones, ranks below a fixed θ < C | `NestEmb` | true (`nest_rank`), WQO (`nest_wqo`) | not in general: at least θ |
| Chain cones, all ranks below C | `NestEmb` | true (`nest_rank`) | not a WQO (`nest_antichain`) |
| Names of ranks below C | `liftC` | true (`liftC_ord`), WQO (`names_wqo`) | no: at least C [hand] |
| Chain cones, from C on | `LiftEmb` | **open: blocked row 19** (`LiftOrd`); left | |
| All valid tapes | orders read from the rows | **blocked row 18**: false for the relations that `gap_rows` gives (N:check-row-order); left | |
| All valid tapes | `PatternCoverings.Covers`, by realizations | **false** (`covers_not_rank_monotone`: rank 1 covered by rank 0; `covers_rank_gap`: ω^ω by 0) | not a WQO (`covers_antichain`) |
| Patterns with a normal last row; patterns without a transient case | the same | false (`lrn_not_rank_monotone`, `noM_covers_not_rank_monotone`) | |
| Hereditarily normalized patterns `HN` | the same | true (`hn_covers_rank_mono`); there it only says that P is a beginning of Q | not looked at |
| Forest patterns | `Emb` on forests | true (`rank_mono_emb`) | not looked at |

**RANK.** For the supremum R of all ranks and for U nothing follows. A covering that is a WQO and monotone on all valid tapes is not known (row 18). Rows 3 and 31 (RANK (W)) are about width; I left them. Of CROSS-ROOT, rows 1, 17 and 32 ask for programs and comparisons, not for a covering; left too.

## What this gives the programme

- A general rule for Mixed: any measure of recognized tapes that respects covering, whatever its definition, has at most φ(1,1,Γ₀+1,0) values in order, and any procedure that always ends and never leads, in one or more steps, from U to a tape that covers U has at most this height.
- For the ranks beyond Mixed a limit: whoever wants a covering for `OrdA` or `OrdE` cannot do it with trees over Σ [Lean]. Trees over any other finite list of symbols are not enough either, if one uses the known bound ϑ(Ω^ω) for them [memory] and ϑ(Ω^ω) < H (`svo_lt`). This agrees with how `covA` and `covE` are built: they have infinitely many labels at the leaves.

## Checks

Official build of the three modules: "Build completed successfully (13036 jobs)" (`scratch/log/build.log`). Axioms of the main theorems: propext, Classical.choice, Quot.sound. No name clash (`scratch/clash.py`). The parts by Gemini that are used: `covA` with its four theorems.

## The text (`TEXT.md`)

A text for a logician outside the project on the whole ladder; draft, not sent. All Lean names in its table exist and use the three usual axioms (`scratch/Names.lean`, run on the second machine). Literature: short search on 25 December; opened were Carlson, arXiv 1603.01900, and Uftring, arXiv 2507.21877 (the first two thirds), through summaries, and the abstract of Chopra and Pakhomov, arXiv 2602.09830. No maximal order type of a covering was found. Schmidt 1979 was not opened; it may contain the types for the rows of terms and trees.

**Pages:** `texts.py` (2 texts, check only; `LOGTEXT` for the log).
