# Finitely many tapes: natural sums as ranks and as longest runs

Four new modules `RoadCrossRootBases{Hsum,DuoRank,NsumRun,Play}`; no existing module was changed. `⊕` is the natural sum: `hsum` on ordinals, `nsum` on names. `H_u` is `hardy u`. "Part": a term of the Cantor normal form, counted with its multiplicity.
A tape "of a chain cone" is one reached from `family epsStep m` for some `m`.

## Which steps [Lean]

| Step | What is allowed | For which tapes | Rank of one tape by these steps |
|---|---|---|---|
| `StepR rawStep` | one call by any of the five rules, rule 4 with every `n` | all ranked tapes | `accR`, at least `HasRankRaw` (`rk_le_all`), and not a function of it |
| `CallS` | rules 2 and 5 as long as they apply, then rule 3, or rule 4 with any `n` | cones of roots (`Root`) | `HasRankRaw` (`call_rk`) |
| `DropS` | any number of calls, ending at a tape of smaller rank | all ranked tapes | `HasRankRaw` (`drop_rk`) |

Rules 2 and 5 keep `HasRankRaw`, so with all rules as steps the two notions differ. **`all_not_rank`**: `preW` and `wwT` both have the rank `ω^ω`, and by all steps `preW` has one more than `wwT`.

## 1. Pairs and lists [Lean]

- **`rank_of`**: if `f` falls at every step, and for every `z < f p` some step from `p` leads to a point with `f ≥ z`, then `p` is accessible and its rank (supremum of the successors) is `f p`.
- **`IsRk.pair`, `IsRk.list`**: for any relations, if one step moves one component, the rank is the natural sum of the ranks.
- On tapes: **`pair_call`**, `pair_drop`, `pair_all`; `list_call`, `list_drop`, `list_all`. `pair_name`: for two tapes of the chain cones the rank is the name `nsum a b`, and `tapeC (nsum a b)` is one tape with this rank.
- Used for it, on all ordinals (`BasesHsum`): `hsum` is commutative, associative and strictly monotone; `hsum_pow`: the ordinals below `ω^e` are closed under `hsum`.

## 2. Multisets [Lean]

One step takes away a tape `P` and puts back finitely many tapes, each of them one step below `P`. The same call may be put back several times.

- **`IsRk.cut`; `cut_call`, `cut_drop`, `cut_all`**: every such multiset is accessible, and its rank is the natural sum of the `ω^(rank P)`. So the value in the question is right. `cut_one`: one tape of rank `x` gives `ω^x`.
- `cut_name`: for tapes in cones of roots, with ranks below the height, the rank is that of some name, so of one tape. Only existence is shown; there is no program.
- `cut_powW`: with finite ranks `k` the name is computed, the natural sum of the `powW k`.

## 3. Runs with one counter [Lean]

`PlayT t d l k n`: some order of steps on the tapes `l`, starting with the counter `k`, ends with the counter `n`. Rule 3 adds 1, rule 4 adds `d`, rules 2 and 5 add `t`; rule 4 calls with the current counter. The Hardy functions need `t = d = 0` and tapes of the chain cones.

- **`play_greatest`: the greatest final counter over all strategies is `H_s(k)`, `s` the natural sum of the ranks.** For every finite list and **for every `k` from 0 on**; no condition on the start is needed. It is attained by always moving a tape whose last part is least.
- `play_ge`: no play ends before the run of any one of its tapes alone.
- **`duo_ends`**: for two ranked tapes every strategy ends, and it is a play (any `t`, `d`). A strategy sees the number of the step, both tapes and the counter. `duoK` is its final counter; `duo_le` the bounds for it.
- **`duo_left`**: left first is the run of the left tape and then the run of the right one, for all ranked tapes and every `t`, `d`. In the chain cones it ends at `H_b(H_a(k))` (`duo_left_hardy`), `a` the rank of the left tape.
- **Is it the run of an ordinal sum?** As a literal sum always: `inflate U D` runs like "first `base++D`, then `U`" (`duo_left_sum`; hypotheses of `run_sum`: `U` valid and stable, `D` isolated). As a tape of a chain cone with the rank `b+a` only without absorption:
  **`duo_left_iff`, `left_first`**: `H_(b+a)(k) ≤ H_b(H_a(k)) ≤ H_(a⊕b)(k)`. If no part of `b` is below the first part of `a`, both are equalities at every `k`; otherwise both are strict at every `k`.
- Alternating: only the bounds of `duo_le`, and `alt_ww`: two tapes of rank ω end at `k + 2^(k+2)`. Left first ends there at `m + 2^(m+1)`, `m = k + 2^(k+1)`.
- **Neither is always longer** (`alt_or_left`, at `k = 0`): ranks ω and ω give 4 alternating and 10 left first; ranks ω² and 2 give 134 alternating and 12 left first.
- `play_fin`: if all ranks are finite, every strategy ends at the same counter.

Why there is no condition on `k` (`BasesNsumRun`):
- **`step_hardy`**: `H_(a[k]⊕b)(k) ≤ H_(a⊕b)(k)` for every limit `a`, every `b`, every `k`. Equality exactly if the last part of `a` is at most every part of `b`.
- **`down_nsum`**: if the descent from a power `p` of ω passes `a, b < p` with index `j`, it passes `a⊕b` with index `j+1`. This needs `fs_twice`: `r[n]⊕r[n] ≤ r[n+1]` for powers `r` of ω.
- **`fs_indec`**: for a limit `r` that is a power of ω and not `q·ω` for a power `q` of ω, all entries `r[n]` are powers of ω. The proof uses the number of rows as a norm (`rowsC_max`, `rowsC_mulW` of the `row-norm` agent, commit baa6de5).
- `rows_hardy`: `rowsC u + n ≤ H_u(n) + 2`.

## 4. Examples

[Lean] `pair_ww`: two tapes of rank ω, rank of the pair `ω·2`. `cut_ex`: the multiset of tapes of ranks 1 and ω has the rank `ω^ω + ω`. `alt_ww`, `alt_or_left`; `left_two`: ranks ω and 2 at `k = 0`, ω first gives 4, 2 first gives 10.

[computation] `scratch/plays.py`, ordinals below `ω^3`, `k = 0`. "All plays" goes through every order of steps. A dash: the greatest value was too large to go through all plays; `>` : above 100000.

| Ranks (left, right) | left first | right first | alternating | greatest | least of all plays |
|---|---|---|---|---|---|
| ω, ω | 10 | 10 | 4 | 10 | 4 |
| ω+1, ω | 69 | 19 | 9 | 69 | 7 |
| ω, ω+1 | 19 | 69 | 11 | 69 | 7 |
| ω+1, ω+1 | 134 | 134 | 18 | 2058 | – |
| ω·2, ω | 2058 | 2058 | 36 | 2058 | – |
| ω², 2 | 12 | > | 134 | > | – |
| ω², ω | 2058 | > | 36 | > | – |
| ω, ω² | > | 2058 | 134 | > | – |

Where all plays were tried, the greatest value was `H_s(k)`. For eleven runs the Lean function `duo` on the tapes gave the same numbers as the Python program (`scratch/AxN.lean`).

## Not covered

- A formula for alternating beyond ranks ω and ω, and the least final counter over all strategies.
- `d = 1` or `t = 1` in the bound for every strategy; outside the chain cones there is no bound here either.
- `CallS` for ranked tapes outside the cones of roots: there a call of a limit tape is not shown to have smaller rank. `DropS` and `StepR rawStep` cover these tapes.
- Multisets where only a bounded number of calls may be put back.
- No statement that some tape has a rank, and no program for `ω^x` on names.

Build: `build-summary.log` (6443 jobs, EXIT 0). All 120 theorems use at most `propext`, `Classical.choice`, `Quot.sound` (`scratch/AxN.lean`).
