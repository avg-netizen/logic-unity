# CROSS-ROOT — names as walks: plain walks are forced and too long; walks with prefix cuts are short, compared directly, and computed by a navigator that is sound and complete

22 December 2026, 13:27–14:10 CST · Claude lane (Fable 5.2), `lanes/main/agents-2026-12-22/cross-root-walk` · [Lean] Candidate A · CROSS-ROOT, Execution · no A-R number taken

**Result.** (1) Walk addresses with acceptance, denotation and comparison are equal to the path-code versions; the existing comparison never was a scan over codes. (2) A plain walk is not a usable name either: every plain walk that names the seed image contains a walk of zero calls that removes a whole second copy of `factorRows` [Lean], and that walk has more than 1 034 072 steps [computation]. (3) With one more kind of step, `cut k` (pass to the prefix of length `k`), names are short. A navigator computes them from the target tape alone, with no scan over codes; it is sound for every input and returns on every tape that has a path-code name [Lean]. (4) Executed in Lean by kernel evaluation: names of the seed image (7 steps), of the image of `move seed seed` (27), of the image of `move (move seed seed) seed` (47), and of the chain twin of `missed epsStep` (29), with executed comparisons. (5) The last scan of `transMixed` and the comparison scan `lessTrial` have proved replacements; the translator as a whole is still not runnable, because `writeExpr` calls `lessTrial` and `pick` inside Codex's modules.

Modules (new, each built alone with `lake build`; nothing existing edited): `RoadCrossRootWalk`, `RoadCrossRootWalkCut`, `RoadCrossRootWalkRun`, `RoadCrossRootWalkTrans`, `RoadCrossRootWalkLess` in `lean/LogicUnity/CrossRepo/`, namespace `LogicUnity.CrossRepo.RoadCrossRoot.Walk`.

## (1) Walk addresses [Lean, `RoadCrossRootWalk`]

A path code is `number xs = Encodable.encode xs` and `pathOf (number xs) = xs`, so the decoding is exact.

- `WalkAddr := ℕ × List ℕ`; `WalkAddr.code (n,xs) = (n,number xs)`; `walkOfCode (n,c) = (n,pathOf c)`; `walkOfCode_code`, `code_walkOfCode`.
- `nameWalk T (n,xs) = childAt (family T n) xs`; `acceptsW`; `denotesW T (n,xs) a = Names (family T n) xs a`; `ltWalk T i j = scan (|xs|+|ys|) (family T i.1) (family T j.1) xs ys`; `cmpWalk`.
- Equalities: **`nameChild_code : nameChild T i.code = nameWalk T i`**, `accepts_code`, `denotes_code`, **`ltName_code : ltName T i.code j.code = ltWalk T i j`**, `cmpName_code`; converse forms `nameWalk_ofCode`, `acceptsW_ofCode`, `denotesW_ofCode`, `ltWalk_ofCode`, `cmpWalk_ofCode` (all `rfl`).
- Laws on walks: `domainW`, `comparisonW`, `cmpWalk_spec`, `spectrumW`, `nameWalk_sound`.

The comparison: `ltName` decodes its two codes and runs `BOPath.scan` on the walks (two cursor tapes, the longer one advanced, equal lengths mean equal tapes). `ltWalk` is that scan without the decoding. Its cost is at most `|xs| + |ys|` calls. The scans over codes are only in the name-producing steps (`search` in `literal`, `atRoot`, `lessTrial`, `pick`, `endpoint`).

## (2) A plain walk cannot be short

[Lean, `RoadCrossRootWalk`]
- `child_prefix`: of two children of one tape, the one with the smaller index is a prefix of the other. `first_child`.
- **`through`**: a walk from a root `N` to a tape that does not keep a prefix `B` of `N` passes through `B` (`xs = zs ++ ys`, `walk N zs = some B`, `walk B ys = some Q`).
- **`zero_least`**: for a root `N` and a prefix `Q` of `N`, every walk from `N` to `Q` is at least as long as a walk `replicate L 0` that arrives at `Q`.

[Lean, `RoadCrossRootWalkRun`]
- **`seed_forced`**: for every `T` with `Jumps T F` and every walk `xs` with `nameWalk T (0,xs) = some (stem ++ factorRows)` there is `L` with `L + 4 ≤ xs.length` and `walk rawStep zTape (replicate L 0) = some zHead`. Here `zHead = stem ++ factorRows ++ [nodeRow 0 9]` (the successor call whose child is the seed image) and `zTape = zHead ++` a second copy of `factorRows` (14 rows). The forced passage is `p1 … p6`, with the single calls `e1`, `e2`, `e4`, `e6` evaluated by the kernel.

[computation, `scratch/m2.py`, `m5.py`, `w3.py`; Python port, `ulimit -v 2000000`, one process]
- The all-zero walk from `zTape`: after 12 520 steps the tape has 1 021 561 rows and `zHead` has not been passed. A call shortens a tape by at most one row (by the definitions; control `m5.py`: largest loss observed 0). So `L > 1 034 072`, and by `seed_forced` every plain walk naming the seed image is longer than that. Its path code has on the order of 2^L digits.
- Trend, all-zero walk from `stem ++ X` to `stem`: chains `[nodeRow 3 4, nodeRow 4 5, …]` of 1, 2, 3, 4 nodes: 2, 7, 37, 161 914 steps; 5 nodes: more than 200 000 rows at step 6 946. Prefixes of `factorRows` of 1, 2, 3 rows: 2, 8, 703 steps; 4 rows: more than 200 000 rows at step 7 355. The bound 1 034 072 is where the run was stopped, not an estimate of `L`.
- [hand] Removing a copy of `factorRows` by calls is the descent, with constant index, through an interval of the order type of `coreBound`. No bound for `L` is proved.

The source of the length is `reach_pre` (`complete_prefix_reached`): "a root reaches each of its prefixes" is proved by the all-zero walk. Every `InPlace.pre` step, `located_at`, `prefix_named`, `pb_reached` uses it.

## (3) Walks with cuts, and the navigator [Lean, `RoadCrossRootWalkCut`]

- `Step = call i | cut k`; `cstep P (cut k) = some (P.take k)` if `2 ≤ k < P.length`; `cwalk`; `CutAddr := ℕ × List Step`; `nameCut T (n,ss)` (the child of the successor call at the end); `acceptsC`; `denotesC`.
- A plain walk is a walk with cuts: `cwalk_plain`, `nameCut_plain : nameCut T (n,xs.map .call) = nameWalk T (n,xs)`, `denotesC_plain`.
- A walk with cuts stands for a plain walk: `cwalk_walk`, **`nameCut_code : nameCut T i = some U → ∃ c, nameChild T (i.1,c) = some U`**, `denotesC_code`, `code_denotesC`. Laws: `nameCut_sound`, `domainC`, `spectrumC`.
- Comparison without forming a code or a plain walk: `cscan` (the two-cursor scan on steps), `ltCut`, `cmpCut`; **`comparisonC : denotesC T i a → denotesC T j b → (ltCut T i j = true ↔ a < b)`**, `cmpCut_spec`. At most `|ss| + |ss'|` steps, each a call or a `take`.
- The navigator `nav fuel P U`, `nameFor T fuel n U = nav fuel (family T n) U`. At tape `P`, target child `U`: stop if `P` is a successor call with child `U`; if `P` has more than `lcp P U + 1` rows, cut to `lcp P U + 1`; otherwise call the least child (index below the fuel) that is not a prefix of `U`.
  - **`nameFor_sound : nameFor T fuel n U = some ms → nameCut T (n,ms) = some U`**, for every `T`, with no hypothesis.
  - **`nameFor_complete : nameChild T (n,c) = some U → ∃ fuel ms, nameFor T fuel n U = some ms ∧ nameCut T (n,ms) = some U`**; `nameFor_of_cut`; `nav_complete` (from any root that reaches a successor call); `nav_mono`, `nameFor_mono`.

The one search left is the child index at a limit call. In `prefix_named` that index comes from `Ordinal.lt_iSup_iff` (classical); in the navigator it is the least index whose child is not a prefix of the target. In every run below it is 0, 1 or 2.

## (4) Names constructed and executed [Lean, `RoadCrossRootWalkRun`]

General:
- `walkOf T fuel s = nameFor T fuel 0 (stem ++ im4 T s)`; `walkOf_sound`; **`walkOf_halts`**: for `lv4 s = some m` there are `fuel`, `ms` with `walkOf T fuel s = some ms`, `nameCut T (0,ms) = some (stem ++ im4 T s)` and `denotesC T (0,ms) (s.term.rank F)`.
- `inplace_walk` (every block in place below a self-position base, followed by one more row); `twin_data`, `missed_walk` (the chain twin `missedTwin T` of `missed T`; the name denotes the rank of `missed T`).

Executed at the epsilon base, each by `decide +kernel` on the navigator itself (kernel evaluation; no `native_decide`):
- **`seed_run : nameFor epsStep 7 0 (stem ++ factorRows) = some seedWalk`**, `seedWalk = [cut 9, call 0, cut 9, call 0, cut 9, call 0, cut 9]`; `seed_name`; `seed_denotes : denotesC epsStep (0,seedWalk) coreBound`.
- **`move_run : walkOf epsStep 27 (mv seed seed) = some moveWalk`** (27 steps: 14 calls, 13 cuts; listed in the module); `move_name`; `move_denotes`; **`first_translated`**: the Mixed tape `first.tape epsStep` (`move seed seed`, in no chain cone) has a rank denoted by `(0,moveWalk)`.
- `moveSeed_run : walkOf epsStep 47 (mv (mv seed seed) seed) = some moveSeedWalk` (47 steps, first step `call 1`); `moveSeed_name`.
- **`twin_run : nameFor epsStep 29 0 (missedTwin epsStep) = some twinWalk`** (29 steps); `twin_name`; **`missed_translated`**: the rank of `missed epsStep`, the tape `transFirst` misses, is denoted by `(0,twinWalk)`.
- Executed comparisons: `seed_lt_move`, `move_not_lt_seed`, `move_lt_moveSeed : cmpCut … = .lt`, `move_lt_missed : cmpCut … = .lt`.

The whole module, with all evaluations, builds in 11–25 s.

[computation, `scratch/m1.py`, `m3.py`, `m4.py`; each walk re-checked by evaluating it]

| target (root 0, epsilon base) | rows | steps | calls | largest index | longest tape |
|---|---|---|---|---|---|
| seed image | 8 | 7 | 3 | 0 | 16 |
| `stem ++ pb 0` | 15 | 8 | 4 | 0 | 28 |
| `stem ++ pb 1` | 22 | 8 | 4 | 1 | 42 |
| `mv seed seed` | 31 | 27 | 14 | 0 | 60 |
| twin of `missed` | 32 | 29 | 16 | 0 | 62 |
| `mv (mv seed seed) seed` | 61 | 47 | 24 | 1 | 120 |
| level 3, `mv (mv (mv s s) s) s` | 98 | 65 | 34 | 1 | 194 |
| level 3, both parts of level 2 | 151 | 103 | 54 | 1 | 300 |
| level 4, `mv (… ) seed` | 142 | 85 | 44 | 2 | 282 |
| level 4, both parts of level 3 | 338 | 218 | 114 | 2 | 674 |

All six source walks in 0.07 s; the 36 comparisons among them by the two-cursor scan in 0.28 s, in the order of the levels. The Python navigator is a port of the Lean `nav`; on the four Lean instances it gives the same lists.

## (5) What a walk-based translator needs [Lean, `RoadCrossRootWalkTrans`, `RoadCrossRootWalkLess`; then assessment]

Proved:
- **`transMixedC`**: `transMixed` with `atRoot` (scan over all path codes for the tape `writeExpr` built) replaced by the navigator on that tape. `transMixedC_sound`, `transMixedC_mono`, `transMixedC_described`, **`transMixedC_total`** (every legal Mixed term: a name with cuts of its rank at root `lastStage (form p)`), `transMixedC_domain` (halts exactly on `describe`-recognized tapes).
- **`child_unique`**, **`name_unique`**: in one root, all names of one ordinal name the same tape. So the navigator on the named tape is a normal form at a fixed root: `normC`, **`normC_same`** (same root, same ordinal: same normal form at every fuel), `normC_sound`, `normC_halts`, `normC_iff`. This is the part of `qiNormalize` ("least path code") that does not depend on the order of codes.
- Other roots: `lowerC`, `lowerC_sound`, `lowerC_halts`, **`boundary_cut`** (the smaller root itself is a navigator target in every larger root), `lower_test` (movable to root `m` iff one `ltCut` against the boundary name).
- **`lessC`**: the comparison `lessTrial` of two blocks (scan over pairs of path codes for a plain walk) replaced by the navigator in both directions. `nav_lt`, `lt_nav`, `lessC_yes`, `lessC_no`, **`lessC_agrees`** (same value as `lessTrial` on two blocks of a common cone).

Assessment of Codex's programs. Every scan over codes in them has the same form: `search` over path codes for a plain walk to a known target tape. A walk with cuts to a known tape is what the navigator returns, so each is replaceable:

| program | search | kind | status here |
|---|---|---|---|
| `transMixed` → `atRoot` | code `c` with `nameChild T (n,c) = some (stem ++ X)` | scan over codes | replaced, `transMixedC` |
| `writeExpr` → `record`, `runMove`, `pass`, `debit`, `chooseBase`, `earlier` → `lessTrial` | pair of codes of plain walks between two blocks | scan over codes | drop-in `lessC` proved equal; not threaded through those programs |
| `writeSum` → `pick f` | small code with notation `f`, and a path code from `stem ++ factorRows` to its initial node | scan over small codes (syntactic) and over path codes | not done; the path part is a navigator target |
| `transComposite` → `endpoint` | root, path code to the input tape, and a code of its rank | scan over codes | not done; needs the navigator for an arbitrary cone tape (Python `nav` in `mw.py`; same proof, not written in Lean) |
| `transComposite` → derivations | checked derivations on the rows | a search proper | untouched |
| `qiNormalize`, `qiRebase` | least root (`Nat.find`), least code (`Nat.find`) | least root: a search over roots, decided per root by `lower_test`; least code: tied to the code order | replaced at a fixed root by `normC`; `lowerC` for other roots; the three not assembled into one least-root function |
| `spend`, `pass`, `cycle` loops | iteration with fuel | loops, not scans | untouched |

`transMixedC` is not runnable as it stands: `writeExpr` still calls `lessTrial` and `pick`. On the smallest input, `first.tape epsStep`, `runMove` reaches `lessTrial factorRows (pb 0)` [read off the definitions: `chooseBase` returns `factorRows`, `pass` appends one self-position segment, `runScan` compares]. Its witness is the code of a plain walk from `stem ++ pb 0` (15 rows) to the initial node over the seed. Such a walk passes through the 14-row prefix (`through`), and the shortest walk to that prefix has more than 335 063 steps [computation, `scratch/m6.py`: 322 611 rows after 12 466 steps]. So `transMixed` cannot return on this input, whatever is done about `atRoot`; larger inputs were not traced. The executed translations in (4) run the navigator on the image tape of the source, not `writeExpr`.

## Not done

- No plain-walk `walkOf s : List ℕ`. By `seed_forced` and the measurement it would be longer than 10^6 already for the seed. What is delivered is the walk with cuts.
- `walkOf`, `nameFor`, `normC`, `lowerC`, `lessC`, `transMixedC` are fuel-indexed. Existence of the fuel is proved; no bound on the fuel as a function of the input is proved. (Measured: steps ≈ 0.65 × rows of the target.)
- The navigator is not proved to halt on tapes that have no name. Missing statement: the children `E P (m+1)` of a limit tape strictly increase in length; with it the child search is bounded by the length of the target and `nav` terminates on every input by accessibility. Not proved.
- `lessC` is not threaded through `record`, `runMove`, `pass`, `debit`, `chooseBase`, `earlier` (Codex's modules; parallel copies with `record_hits`, `run_move`, `choose_spec`, `earlier_exact` re-proved would be needed). `pick`, `endpoint`, the derivation search of `transComposite`: no replacement written.
- A single least-root normal form (the analogue of `qiNormalize`) is not assembled from `boundary_cut`, `lower_test`, `lowerC`, `normC`.
- No bound for the length `L` of the forced plain walk beyond the measured `L > 1 034 072`.
- `ltCut` on plain walks is not proved equal to `ltWalk` as a function (both are characterized by the order of the denoted ordinals).

## Tried and dropped

- A navigator aimed at the successor call itself (`U ++ [nodeRow 0 _]`): completeness would need the successor row of a valid tape to be that row. Replaced by the target "child `U`", with stop test "successor call with child `U`"; no row lemma needed.
- Extracting the walk from each `InPlace` proof (`seed_inplace`, `image_initial`, …) as data: not needed; the navigator needs only the target tape and is complete, so `walkOf_halts` follows from `named4` and no proof of the calculus is re-done.

## Checks

- `lake build LogicUnity.CrossRepo.RoadCrossRootWalk`: Build completed successfully (5826 jobs). `…WalkCut`: 5827 jobs. `…WalkRun`: 5832 jobs. `…WalkTrans`: 6065 jobs. `…WalkLess`: 6048 jobs. No error, no warning in the five modules. Trimmed logs `build-walk.log`, `build-walkcut.log`, `build-walkrun.log`, `build-walktrans.log`, `build-walkless.log`; full logs in `archive/`; logs of the first builds of two modules that were extended afterwards in `archive/superseded/`.
- `#print axioms`: 12 + 15 + 22 + 15 + 5 = 69 lists; each is `[propext, Classical.choice, Quot.sound]` or the sublist `[propext, Quot.sound]` (the pure evaluations `seed_run`, `twin_run`, the comparisons, `nameFor_sound`, `nav_mono`, `nameCut_plain`). No `sorry`, no `native_decide`, no new axiom.
- One Lean or lake process at a time. Python: one process, `ulimit -v 2000000`, logs `scratch/*.log`. No claim file touched, no commit, no existing file edited. Scratch Lean copies in `scratch/lean/` are identical to the built modules.

---

# Round 2 (22 December 2026, 14:09–14:38 CST): the Mixed translator runs — from the raw tape, with no scan over path codes, executed by the kernel on eight tapes

**Result.** `transMixedR T fuel P` takes a raw tape alone and returns a name with cuts. It is sound, total on the `describe`-recognized language, and agrees with `transMixed` and `transMixedC` [Lean]. Its compiler is a parallel copy of Codex's with `lessTrial` replaced by `lessC` and `pick` replaced by `pickR`; no path code is formed anywhere. It is executed by kernel evaluation on eight Mixed tapes, among them `first.tape epsStep` (fuel 27, 27 steps), a tape with an index word, a stage-one tape (name in root 1) and tapes of level two. The navigator is proved to halt on every root, with or without a name, and decides which. The normal form at the least root is one function with an unconditional uniqueness theorem, and is executed.

Modules (new this round, each built alone; the five modules of round 1 and all other existing files untouched): `RoadCrossRootWalkCompile`, `RoadCrossRootWalkExec`, `RoadCrossRootWalkHalt`, `RoadCrossRootWalkNormal`, `RoadCrossRootWalkNormalRun`.

## (1) `lessC` threaded through — which way it was

Per program, not by one transfer lemma. `RoadCrossRootWalkCompile` contains copies of the 13 programs that reach `lessTrial` or `pick` — `debitR`, `spendStepR`, `spendR`, `passStepR`, `passR`, `afterScanR`, `runScanR`, `runMoveR`, `earlierR`, `chooseBaseR`, `recordR`, `writeExprR`/`writeSumR`, `smallTrialR` — and of their 19 specifications: `debit_stopR`, `debit_stepR`, `spend_boundR`, `spend_totalR`, `spend_fixedR`, `pass_boundR`, `axis_passR`, `scan_passR`, `free_spendR`, `exact_spendR`, `run_scanR`, `run_moveR`, `earlier_exactR`, `choose_specR`, `letterR`, `moreR`, `record_hitsR`, `write_spec_auxR`, **`write_specR`**. Each statement is the original statement about the copy; each proof is the original proof with `less_yes`, `less_no`, `pick_sound`, `pick_total` replaced by `lessC_yes`, `lessC_no`, `pickR_sound`, `pickR_total`. The 32 declarations were produced from Codex's sources by a script (`scratch2/gen.py`, reads only) and compiled without a single manual correction.

Why not once: a lemma "original and copy return the same value" needs, at every call of `lessTrial` in the run, that both arguments are roots. `Hits (lessTrial X Y) v → Hits (lessC X Y) v` is false without that (the navigator is complete only from roots), and "the tapes compared along the run are blocks of the cone" is exactly what the inductions of `spend_bound`, `pass_bound`, `choose_spec` prove. So a transfer lemma would repeat those inductions; copying them is the same work with less risk.

## (2) `pick`

What it chooses: the block `X` of rank `ω^f` whose initial node is in place in `factorRows`; it is unique (`pick_unique`). Is there a closed form: not for all `f`. The existence proof (`small_available`, through `FullCode.cuts`) is by transfinite recursion on the exponent and gives no function from notes to tapes; blocks of one rank are not unique as tapes, so a block built from the notation is not known to be the one in place. Closed forms exist for natural exponents (`finitePowerBlocks`); they are not used here.

Replacement [Lean]: **`pickR f fuel`** scans the small codes `c < fuel` (the syntactic codes `smallAt c` of A-R2405, not path codes) for one with exponent note `f` whose block the navigator names from the seed tape. `initial_nav`, `smallTestR_sound`, **`pickR_sound`** (the same guarantee as `pick_sound`), `pickR_unique`, `pickR_mono`, **`pickR_total`**. Soundness uses `carries` and `child_unique`: a block named from the seed tape is the block of its rank that has its initial node in place. The scan over small codes is a scan over syntax trees, not over walks; which code it stops at on the executed tapes was not recorded.

## (3) `transMixedR` [Lean, `RoadCrossRootWalkCompile`]

`transMixedR T fuel P = (describe (T 5) P).bind fun u => ((writeExprR T u).run fuel).bind fun r => (nameFor T fuel (lastStage u) (stem ++ r.1)).map fun ms => (lastStage u,ms)`.

- **`transMixedR_sound`**: a result `i` is accepted, `P` is valid, and `i` denotes the rank of `P`, below the chain height.
- **`transMixedR_total`**: for every legal Mixed term `p` there are `fuel`, `ms` with `transMixedR T fuel (p.tape T) = some (lastStage (form p),ms)` denoting `p.rank F`. `transMixedR_described`, `transMixedR_domain` (it returns exactly on `describe`-recognized tapes), `transMixedR_mono`.
- **`transMixedR_agrees`**: results of `transMixedR`, `transMixedC` and `transMixed` on one tape: the two names with cuts are in the same root and name the same tape, and all three denote the rank of the tape.

### Executed [Lean, `RoadCrossRootWalkExec`; `decide +kernel` on `transMixedR epsStep fuel (p.tape epsStep)`; no `native_decide`]

| theorem | term | rows of the tape | fuel | root | steps |
|---|---|---|---|---|---|
| **`first_exec`** | `move seed seed` (`first`) | 24 | 27 | 0 | 27 (`moveWalk`, the list round 1 found from the image) |
| `letter_exec` | `letterSrc`: one child, index word `[0]` | 45 | 31 | 0 | 31 |
| `raise_exec` | `raise (move seed seed)` | 30 | 27 | 1 | 27 |
| `level2_exec` | `move (move seed seed) seed` | 56 | 47 | 0 | 47 (`moveSeedWalk`) |
| `coef_exec` | `move seed (move seed seed)` | 40 | 39 | 0 | 39 |
| `both_exec` | `move (move seed seed) (move seed seed)` | 72 | 66 | 0 | 66 |
| `raiseLetter_exec` | `raise letterSrc` | 57 | 31 | 1 | 31 |
| `letter2_exec` | two children, index word `[0,1]` | 66 | 31 | 0 | 31 |

In every case the fuel is the least one (`first_low`: fuel 26 returns `none`; the others found by the interpreter, `scratch2/T3.log`) and equals the number of steps of the name: the compiler needs less fuel than the final navigator run. `exec_denotes`, `first_rank`, `letter_rank`, `raise_rank`, `level2_rank`: the results denote the ranks of the terms. Executed comparisons of the results, one across two roots: `first_lt_letter`, `letter_lt_level2`, `level2_lt_raise`, `coef_cmp`; **`executed_order`**: `first.rank < letterSrc.rank < (move (move seed seed) seed).rank < (raise (move seed seed)).rank`, from the executions alone.

Time: the module with all eight translations and four comparisons checks in 45 s with `lean` directly; `lake build` took 164 s for the module under load (3 m 52 s for the command). `first_exec` alone as a file: 3.7 s including the imports. With the interpreter (`#eval`) all eight tapes, with a search for the least fuel, take 26 s.

## (4) Fuel and halting [Lean, `RoadCrossRootWalkHalt`]

The statement I listed as missing is already in the repository: `BOPath.longer` (the children `E P m` of a valid limit tape strictly increase in length). Consequences proved here:

- `child_long`: the child with index `m` of a valid limit tape `P` has at least `P.length + m` rows; `child_exists`.
- `navD`: the navigator with the child index searched below `U.length + 1` (no fuel in that search) and three answers — out of fuel, no name, a walk with cuts. `navD_sound`, `navD_mono`, `navD_complete`, `navD_names`.
- **`navD_halts`**: on every root `P` and every `U` there is a fuel at which `navD` answers.
- **`navD_decides`**: on a root `P`, the answer "no name" is returned for some fuel exactly if no successor call with child `U` is in the cone of `P`. So "has a name in this cone" is decided.

No bound of the fuel in terms of the target tape is proved, and none of that form should be expected [hand]: at one row position the navigator alternates `call`, `cut` through the first rows of successive children until the row of the target appears, and the number of those depends on the row it starts from, not on the target. Measured: steps ≈ 0.65 × rows of the target; in the eight executed translations and the six navigator runs of round 1 the least fuel equals the number of steps of the name.

## (5) The normal form at the least root [Lean, `RoadCrossRootWalkNormal`, `RoadCrossRootWalkNormalRun`]

`leastRootC T fuel i`: for `m = 0, 1, …` below the root of `i`, compare `i` (`ltCut`) with the name of the root `m`, which the navigator returns (`boundary_cut`); `none` if such a name is not returned within the fuel. `qiNormalizeC T fuel i = (leastRootC T fuel i).bind (lowerC T fuel i)`.

- `leastRootC_sound`: whatever it returns is the least root in which the ordinal has a name. `leastRootC_halts`.
- **`qiNormalizeC_sound`**: at every fuel, a result denotes the same ordinal and its root is the least root in which the ordinal has a path-code name.
- **`qiNormalizeC_unique`**: two names of one ordinal, in any two roots, with any two fuels: whatever is returned is the same name. **`qiNormalizeC_halts`**; `qiNormalizeC_iff` (results equal iff ordinals equal).
- Executed: `seed_at_one`, `move_at_one`, `boundary_run` (the name of root 0 in root 1, 11 steps); **`norm_seed : qiNormalizeC epsStep 11 (1,seedWalk) = some (0,seedWalk)`**, `norm_low` (fuel 10: `none`), **`norm_move : qiNormalizeC epsStep 27 (1,moveWalk1) = some (0,moveWalk)`**, `norm_move0`, `norm_raise` (the stage-one name is its own normal form), `translate_normal` (translation then normal form, from the raw tape), `raise_not_root_zero` (the rank of `raise (move seed seed)` has no name in root 0, from the execution).

A first version returned a sound but non-least root when the fuel was too small for a boundary name (found by running it: fuel 7 on the seed gave root 1); it is replaced, the first version is in `archive/superseded/`.

## Not done (round 2)

- `transFirst`: `transComposite` (its `endpoint` scan and its search over derivations) is not copied. Only the Mixed translator runs.
- No closed form for the block that `pick` chooses; `pickR` scans small codes. For a nested exponent note the first matching code may be large (codes nest `Nat.unpair`); not measured beyond the notes that occur in the executed tapes.
- No bound on any fuel as a function of the input. All totality statements are "for some fuel"; least fuels are measured.
- The copies are not proved to return the same block as the originals step by step; `transMixedR_agrees` is at the level of the named tape and the denoted ordinal.
- `navD` is not substituted for `nav` in `nameFor`, `lessC`, `pickR` (those keep the fuel-bounded child search of round 1).

## Checks (round 2)

- `lake build` of `RoadCrossRootWalkCompile` (6067 jobs), `…WalkExec` (6070), `…WalkHalt` (5828), `…WalkNormal` (6066), `…WalkNormalRun` (6072): each "Build completed successfully"; no error, no warning in the five modules. Trimmed logs `build-walkcompile.log`, `build-walkexec.log`, `build-walkhalt.log`, `build-walknormal.log`, `build-walknormalrun.log`; full logs in `archive/`.
- `#print axioms`: 27 + 19 + 7 + 6 + 10 = 69 lists, each `[propext, Classical.choice, Quot.sound]` or `[propext, Quot.sound]`. No `sorry`, no `native_decide`, no new axiom.
- One Lean or lake process at a time. Scratch in `scratch2/` (generator `gen.py`, the assembled sources in `scratch2/lean/`, identical to the built modules; interpreter runs `T2`–`T4` with logs). No claim file touched, no commit, no existing file edited, nothing deleted.

---

# Round 3 (22 December 2026, 14:38–15:28 CST): the limit clauses run on `missed epsStep` from the tape alone; one entry point `nameR`; the derivation search of `transComposite` is out of reach on every input

**Result.** (1) `sameGR`, a runnable copy of the sibling lane's clause `sameG`, returns the name `twinWalk` on the raw tape `missed epsStep` with fuel 29, by kernel evaluation; it is sound on every input and halts on the class `SameG`. (2) `allWR`, the copy of the general one-function clause `allW`, runs on a base outside every finite window and on a base above the step (name in root 1). Both clauses find their sources and word by a scan over syntactic codes; that scan and the scan over small codes in `pickR` are feasible only for the smallest words — sizes measured. (3) The `endpoint` scan is replaced by a navigator to an arbitrary cone tape, with names that may end at any tape and a comparison theorem for them. The derivation search of `transComposite` enumerates numbers that encode tapes: the code of the 2-row base tape has 72 decimal digits, so nothing in it can be executed. (4) `nameR`: one entry point, sound for every tape and fuel, proved to halt on Mixed tapes, the two clause classes and all chain endpoints; a mixed pair is compared from the two raw tapes.

Modules (new this round, each built alone; nothing existing edited): `RoadCrossRootWalkLimit`, `…WalkLimitRun`, `…WalkAll`, `…WalkAllRun`, `…WalkEnd`, `…WalkName`, `…WalkNameRun`.

## (1) One limit clause that runs [Lean, `RoadCrossRootWalkLimit`, `RoadCrossRootWalkLimitRun`]

- Copies (generated as in round 2, `scratch3/gen3.py`): `smallWR`, `writeSmallR`, `writeSmall_specR` (the sum writer with digits below the seed); `snoc_namedR`, `trySR`, `bodySR`, `tryS_soundR`. Written by hand: `atRootR` (the navigator as a trial), `atRootR_hits`, `nameHeadR`, **`nameHead_hitsR`** (the compiler on heads with such sums, ending in the navigator).
- `LimitCodeC := Pat → ℕ → Option CutAddr`; `LimitLawOnC K f`: `safe` (on every target a result denotes the rank) and `solves` (on `K` it returns from some stage on); `LimitLawOnC.names`, `orCodeC`, `LimitLawOnC.or`. The table of child answers of `LimitCode` is not an input: `sameG` and `allW` ignore it.
- **`sameGR`**, `sameGR_safe`, `sameGR_solves`, **`sameGR_law : LimitLawOnC SameG sameGR`**, `sameGR_names`. The class `SameG` is the sibling lane's, unchanged.

Executed (`decide +kernel` on `sameGR P fuel`, raw tape as the only input):

| theorem | tape | rows | fuel | result |
|---|---|---|---|---|
| **`missed_exec`** | `missed epsStep` | 41 | 29 | `(0,twinWalk)`, 29 steps — the name round 1 found for the chain twin |
| `ss_exec` | closing row over two steps, same base | 57 | 29 | `(0,twinWalk)`: the same ordinal |
| `cap_exec` | closing row over the closed step `cap(s)` | 42 | 124 | `(0,capWalk)`, 30 steps |
| `letterBase_exec` | closing row over one step on the base `letterSrc` (outside every finite window) | 62 | 35 | `(0,letterBaseWalk)`, 35 steps |

`missed_low` (fuel 28: `none`); `missed_eq`; `same_denotes`, **`missed_from_tape`**, `cap_from_tape`, `letterBase_from_tape` (the results denote the ranks of the tapes); executed comparisons `move_lt_twin`, `twin_lt_cap`, `cap_lt_letter`, `letter_lt_letterBase`. The module checks in 22 s (`lean`), 22 s in `lake build`.

The fuel 124 of `cap_exec` is not the length of anything: it is the index of the first small code for the block of rank ω² in the scan of `pickR` (code 123), and the clause's own scan reaches the word `cap(s)` at code 81.

## (2) The general one-function clause [Lean, `RoadCrossRootWalkAll`, `RoadCrossRootWalkAllRun`]

- Copies: `all_namedR`, `tryAR`, `bodyAR`, `tryA_soundR`; **`allWR`**, `allWR_safe`, `allWR_solves`, **`allWR_law : LimitLawOnC AllW allWR`**, `allWR_names`, `one_function_lawR`; `limitR = orCodeC sameGR allWR`, `limitR_law`.

Executed (`decide +kernel` on `allWR P fuel`):

| theorem | tape | rows | fuel | result |
|---|---|---|---|---|
| `all_missed_exec` | `missed epsStep` | 41 | 29 | `(0,twinWalk)` |
| `all_letterBase_exec` | one step over `letterSrc` (outside every finite window) | 62 | 35 | `(0,letterBaseWalk)` |
| **`all_raise_exec`** | one step over `raise (move seed seed)` (base above the step) | 47 | 49 | `(1,raiseBaseWalk)`, 49 steps, root 1 |
| `all_index_exec` | a word that is one index letter, over `move seed seed` | 46 | 257 | `(0,indexWalk)`, 33 steps |
| `all_raiseCap_exec` | the closed step over `raise (move seed seed)` | 48 | 124 | `(1,raiseCapWalk)`, 50 steps, root 1 |

`all_denotes`, `all_raise_rank`, `all_index_rank`, `all_raiseCap_rank`. The module checks in 25 s.

**Where it stops [measured].** The clause finds sources and word by `firstSome` over codes `c = pair p.code (pair q.code (wCode e))`. For `p = q = seed`: the step alone 0; `cap(s)` 81; one index letter 256; `cap(cap(s))` 50 625; **`s·x` (a step followed by an index letter) 17 850 625**. The fuel must exceed the code, and every smaller code is tried, so a word that mixes the step with a letter is out of reach. Independently, `pickR` scans small codes: rank ω 3, rank ω² 123, rank ω³ 221 592 999 (the least code with that exponent note by the pairing of `smallRead` [hand]; that this code has the note is checked by evaluation, `scratch3/T16.log`; the scan was not run). So `cap(cap(s))` is out of reach on both counts.

**Missing, exactly.** (a) A parser in place of the scan: `parseW : Pat → Pat → Option (Src × Src × SegE (Option Src))` with `e.den (advAtoms (gStep p q) LX) (slot U) = S → ∃ p' q' e', parseW U S = some (p',q',e') ∧ e'.den (advAtoms (gStep p' q') LX) (slot U) = S` and the level conditions. Soundness of a clause built on it is free (`tryA_free` below needs no promise); completeness is the statement. Not written. (b) The block of rank `ω^(h+1)` in closed form in place of `pickR` for natural exponents: `omegaLetter h` with `omega_factor` (sibling lane) is that block; using it needs one more copy of the writer with the choice function replaced. Not written.

## (3) `transFirst`: the endpoint scan runs; the derivation search does not

[Lean, `RoadCrossRootWalkEnd`]

A cone tape that is the image of a transient call is the child of no successor call, so it has no name of the form used so far (executed below: `end_no_child`). Codex's `endpoint` names its rank by scanning for a child name of equal value. Here names may end at any tape:

- `CResult`, **`denotesE`**; `toE`, `denotesE_of` (a name ending at a successor call, extended by one call, is such a name); `denotesE_unique`, `denotesE_lt`.
- `strictS`, `cdrops`, `cdrops_iff`; `cscanE`, `ltE`, `cmpE`; **`comparisonE : denotesE T i a → denotesE T j b → (ltE T i j = true ↔ a < b)`**, `cmpE_spec`.
- **`navT`**: the navigator to a tape (cut to the target if it is a prefix; cut to one row more than the common prefix; otherwise the least child that is not a proper prefix of the target). `navT_sound`, `navT_mono`, **`navT_complete`** (from a root to every tape of its cone). This is the Python `nav` of round 1.
- `rootFor`, `family_lt`, `family_len`, `cone_down`, **`cone_any`**: a tape in the cone of some chain root is in the cone of the first chain root that has more rows than the tape. **`endpointE`**: one run of the navigator from that root. `endpointE_sound`, **`endpointE_halts`**, `endpointE_iff`: it returns exactly on the tapes in the cone of a chain root — the domain of `endpoint` — with no scan over path codes and none over roots.

A first version scanned the roots below the fuel; on a tape in no cone it ran the navigator from every root (31 s at fuel 21 in the interpreter). Replaced; first version in `archive/superseded/`.

**The derivation search [measured, `scratch3/enc.py`, `enc.log`].** `transComposite fuel P = (composite.fromTape P).run fuel` dovetails over tree codes; a leaf `rawStart i` reads its tape as `tapeAt i.unpair.2` (`Encodable.decode`), and inside the leaf `rawTrial` runs `certificate`, a `search` over recipe codes in which a recipe `.mixed P` again carries `Encodable.encode P`. So on input `P` the search index is at least `encode P`:

| tape | rows | decimal digits of `encode P` |
|---|---|---|
| `base` (rank 0) | 2 | 72 |
| `stem` (pure; a chain endpoint) | 3 | 339 |
| `stem ++ [nodeRow 0 4]` (pure; a chain endpoint) | 4 | 764 |
| `stem ++ [nodeRow 3 4]` (pure) | 4 | 1 528 |
| `stem ++ factorRows` (the seed) | 8 | 32 101 |
| `family epsStep 0` (a chain root) | 16 | 10 431 979 |
| a chain endpoint after one call | 22 | about 7.4 · 10^8 |
| `first.tape epsStep` (Mixed) | 24 | about 3.0 · 10^9 |
| `missed epsStep` | 41 | about 4.6 · 10^14 |

(The last three by the doubling recurrence of the pairing, beyond 4 · 10^7 bits.) The search is a scan to a number with at least that many digits, for every input including the 2-row base tape. Nothing in it is executed here, and no instance is feasible. It is a search over what: over all finite trees whose leaves are (kind, number of a tape) and whose inner nodes are sum, product with ω, and a backward unary call with the number of the target tape; the input tape is found when the number of a leaf or of a `back` node equals its code.

What replaces it for the leaf kinds: Mixed tapes — `transMixedR`; chain endpoints — `endpointE`; pure tapes, assembled blocks, sums, ω-pointers and backward calls — not replaced. Those rules produce their names by arithmetic on path-code names (`qiPure`, `plusTrial`, `timesOmega`, `rewind`, A-R2413–A-R2417), each built on the same scans; no copy of that arithmetic on names with cuts exists. So no pure tape outside the chain cones, no isolated sum and no ω-pointer tape was executed.

## (4) One entry point [Lean, `RoadCrossRootWalkName`, `RoadCrossRootWalkNameRun`]

- `tryS_free`, `sameGR_free`, `tryA_free`, `allWR_free`, `limitR_free`: the clauses with no promise on the input — a result denotes a rank of the tape (which therefore has one).
- `firstC` (the Mixed translator, then the clauses); **`nameR fuel P`**: `firstC`, its result extended by one call, otherwise `endpointE`.
- **`nameR_sound : nameR fuel P = some i → ∃ x, HasRankRaw P x ∧ denotesE epsStep i x ∧ x < height ε`** — every tape, every fuel.
- `NameClass P`: `describe` recognizes `P`, or `SameG P`, or `AllW P`, or `P` is in the cone of a chain root. **`nameR_halts : NameClass P → ∃ f, ∀ fuel ≥ f, (nameR fuel P).isSome`**.
- **`nameR_cmp`**: for results `i`, `j` on tapes of ranks `x`, `y`: `(cmpE epsStep i j).Compares x y`.

Executed (`decide +kernel` on `nameR fuel P`):

| theorem | tape | rows | fuel | result |
|---|---|---|---|---|
| `name_first` | `first.tape epsStep` (Mixed) | 24 | 27 | `(0,moveWalk ++ [call 0])` |
| `name_missed` | `missed epsStep` (limit, no composite input) | 41 | 29 | `(0,twinWalk ++ [call 0])` |
| `name_end` | `endTape`: the chain endpoint after two calls, image of a transient call | 33 | 3 | `(3,[cut 16, call 0, call 0])` |
| `name_root` | `family epsStep 0` | 16 | 1 | `(1,[cut 16])` |

`endTape_walk`; `end_decided : navD 60 (family epsStep 0) endTape = some none` and **`end_no_child`** (no successor call in the cone of root 0 has `endTape` as child). Executed comparisons `cmp_first_missed`, `cmp_missed_end`, `cmp_end_root`; **`mixed_pair`**: for any ranks `x` of `first.tape epsStep` and `y` of `missed epsStep`, `x < y` — from the two raw tapes and one executed comparison; `missed_below_end`: rank of `missed epsStep` < rank of `endTape` < rank of the chain root 0. The module checks in 13 s.

## Not done (round 3)

- The parser of (2a) and the closed-form small blocks of (2b). Without them the clauses run only on words whose code is small.
- The other clauses of `allCode13` (`closeG`, `exprG`, `indexG`, `fixG`, `wordG`, `epsG`, `innerG`, the twin clauses): no runnable copies. `closeG` and the twin clauses call `transFirst` on auxiliary tapes; for chain twins `endpointE` would serve.
- The arithmetic leaves of `transComposite` (pure tapes, assembled blocks, sums, ω-pointers, backward calls). `nameR` does not cover them.
- The normal form `qiNormalizeC` of round 2 is for names ending at successor calls; none for names ending at arbitrary tapes (two such names of one ordinal are compared equal by `cmpE`, not rewritten to one name).
- Fuel bounds: none. In (1), (2) the least fuel is the larger of the number of steps of the name, the clause's word code + 1, and the small code + 1.

## An incident to report

While searching for least fuels with the interpreter I saw one `lean` process at 3.5 GB resident memory and stopped it (my own process). Measured afterwards: 2.4 GB of the resident memory of any `lean` run in this tree is file-backed (the imported `.olean` files), present from the start; the anonymous memory of the stopped run is not known. Since then every `lean` check of this lane runs under `scratch3/runlean.sh`, which stops the process if its anonymous memory passes 1.8 GB; it never triggered. The cause of the slow run was the first `endpointE` (a navigator run from every root below the fuel), since replaced.

## Checks (round 3)

- `lake build` of `RoadCrossRootWalkLimit` (6149 jobs), `…WalkLimitRun` (6152), `…WalkAll` (6156), `…WalkAllRun` (6160), `…WalkEnd` and `…WalkName` (one command, 6158 jobs), `…WalkNameRun` (6164 jobs): each "Build completed successfully"; no error and no warning in the seven modules. Trimmed logs `build-walklimit.log`, `build-walklimitrun.log`, `build-walkall.log`, `build-walkallrun.log`, `build-walkname.log` (covers `WalkEnd`), `build-walknamerun.log`; full logs in `archive/`; first builds of the two modules rewritten afterwards in `archive/superseded/`.
- `#print axioms`: 11 + 14 + 8 + 9 + 13 + 5 + 12 = 72 lists, each `[propext, Classical.choice, Quot.sound]` or `[propext, Quot.sound]`. No `sorry`, no `native_decide`, no new axiom.
- One Lean or lake process at a time. Scratch in `scratch3/` (generators `gen3.py`, `gen4.py`; sources in `scratch3/lean/`, identical to the built modules; interpreter runs `T5`–`T15` with logs; `enc.py`). No claim file touched, no commit, no existing file edited, nothing deleted.

---

# Round 4 (22 December 2026, 15:30–16:13 CST): small blocks in closed form; the word read from the rows; an entry point without the three scans; arithmetic on names stops at `findTerms`

**Result.** (1) `pickQ` takes the block of rank `ω^(h+1)` in closed form (`omegaLetter h`); the closing rows over `cap(cap(s))` (ω³) and `cap(cap(cap(s)))` (ω⁴) are executed with fuel 29 and 30. (2) `allWP b` reads the word from the rows; it is sound on every input and is executed on words whose scan codes were 50 625, 17 850 625 and numbers of 35–37 digits. **Completeness of the parser is not proved**; the lemmas that are missing are listed. (3) Not done: `timesOmega` and `plusTrial` both start with `findTerms`, which finds the digit decomposition of a name by enumerating encoded lists of tapes; replacing it needs a new algorithm, stated below. (4) `nameQ`, executed across three kinds of tape. (5) No fuel bound proved; measured table. Also: a memory finding about the round-2 module `RoadCrossRootWalkExec`.

Modules (new this round, each built; nothing existing edited): `RoadCrossRootWalkSmall`, `…WalkParse`, `…WalkParseRun`, `…WalkNameQ`, `…WalkNameQRun`.

## (1) Small blocks in closed form [Lean, `RoadCrossRootWalkSmall`]

- `natOf`, `natOf_repr`; **`pickQ f fuel`**: `[]` for exponent 0, `omegaLetter h` for exponent `h+1`, `pickR f fuel` otherwise. `pickQ_sound` (from `omegaLetter_block`, `omega_factor`, sibling lanes), `pickQ_mono`, `pickQ_total`.
- Copies on `pickQ` (generated, `scratch4/gen5.py`): `letterQ`, `moreQ`, `smallTrialQ`, `writeExprQ`/`writeSumQ`, `write_spec_auxQ`, `write_specQ`, `smallWQ`, `writeSmallQ`, `writeSmall_specQ`, `all_namedQ`, `tryAQ`, `tryA_soundQ`; by hand `nameHeadQ`, `nameHead_hitsQ`, `tryA_freeQ`; `transMixedQ` with `transMixedQ_sound`, `_mono`, `_described`, `_total`, `_domain`.
- Executed (in `RoadCrossRootWalkParseRun`, from the raw tape through the parser): **`p_cap2`** — the closing row over `cap(cap(s))`, increment ω³, fuel 29, 29 steps (before: scan code 50 625 and small code 221 592 999); **`p_cap3`** — ω⁴, fuel 30, 30 steps.

## (2) The word read from the rows [Lean, `RoadCrossRootWalkParse`, `RoadCrossRootWalkParseRun`]

- `closeItems`, `bestLetter`, `finishItems`, `capRow`, **`parseE b L`**: at slot `j`, if the rows continue with the step `L j`, the item is the index step by the source (code below `b`, with a level) with the longest matching image, or else the step alone; if the next row is a closing row `nodeRow j₀ j`, the items from slot `j₀` on are closed; the result is the left-nested concatenation. Linear in the number of rows.
- `segOf`, `bodyP`, **`allWP b`**: for the pairs of sources with codes below `b` whose step begins the segment, parse the word and run `tryAQ`, which checks the tape against the parse.
- **`allWP_free`**: for every `b`, every tape and every stage, a result denotes a rank of the tape. `allWP_safe`.
- `ParsedW b P` (the parser's answer passes the check); `allWP_solves`, **`allWP_law b : LimitLawOnC (ParsedW b) (allWP b)`**; `parsed_class : ParsedW b P → AllW P`.

**Not proved: completeness of the parser**, i.e. `AllW P`, with the sources of the step and of the letters of codes below `b` → `ParsedW b P`. So the law is on `ParsedW b`, not on `AllW`. The parser returns a canonical bracketing (`(s(ss))` is read as `((ss)s)`, `s^3` as `((ss)s)`), which the statement allows. What a proof needs, none of it written:

1. (step against closing row) the first row of `gStep p q j` is `stub j`, and no closing row is.
2. (index letter against closed step) `placed L (LX s) j` and `capStep L j` both continue `L j` with the row `nodeRow j (j + (L j).length)`; they differ in the next row. Needed: the second row of a relabeled image is neither the first row of a step nor a closing row at its slot.
3. (longest image) images are prefixes of one another (`im4 (mv p seed)` of `im4 (mv p q)`), so the letter is the longest match. Needed: a relabeled image followed by a top-level row is not a prefix of a longer relabeled image; this follows from "no row of an image after the first has pointer 3" and "a relabeled row contains neither 3 nor 4", both by induction on `im4`.
4. (items) `parseE` on `e.den A j ++ rest` continues as on `rest` with items whose concatenation has the segment of `e`, by induction on `e` from 1–3.

The sources `p`, `q` and the letters are found by a scan over codes of single sources below `b` (seed 0; levels 1–4: 1, 3, 13, 183), not by inverting `im4`. A structural inverse of `im4` is not written.

Tested [computation, interpreter, `scratch4/U2.log`]: nine words over three bases, with nested closings, repetitions and letters of two sources; in every case the parsed word has the rows of the segment and the clause returns.

Executed (`decide +kernel` on `allWP 4 P fuel`):

| theorem | word (`s` step, `x`, `y` index letters of `seed`, `move seed seed`) | rows | scan code before | fuel | result |
|---|---|---|---|---|---|
| `p_cap2` | `cap(cap(s))` | 43 | 50 625 | 29 | root 0, 29 steps |
| `p_cap3` | `cap(cap(cap(s)))` | 44 | — | 30 | root 0, 30 steps |
| **`p_sx`** | `s·x` | 62 | 17 850 625 | 33 | `(0,indexWalk)` — the ordinal of `x` alone |
| `p_five` | `((s·x)·cap(s·s))·x` | 116 | 1.95 · 10^36 | 33 | `(0,indexWalk)` again |
| **`p_six`** | `cap((s·y)·cap(x·s³))` | 156 | 3.8 · 10^34 | 38 | root 0, 38 steps |
| `p_raise` | `cap(s·x)·s` over `raise (move seed seed)` | 85 | 5.9 · 10^21 | 54 | root 1, 54 steps |

`parsed_denotes`, `p_cap2_rank`, `p_six_rank`, `p_raise_rank`; `cap_chain` (executed: ω² < ω³ < ω⁴ increments, below the index letter, below `p_six`). The module checks in 36 s with peak anonymous memory 1.45 GB (elaboration made sequential in the file).

## (3) Arithmetic on names: stops at `findTerms`

What the programs do on tapes:

- `timesOmega T i`: `findTerms T i.1 i` gives digits `(X₁,k₁), …` — blocks with initial nodes in place, `x = rank X₁ · k₁ + …`; the product `x·ω` is the rank of the tape `stem ++ initial X₁` (the initial node over the leading block; `base` if there are no digits); then `endpoint` scans for a name of that tape. `endpointE` replaces that scan.
- `addTrial T i j` (`plusTrial`): `findTerms` on both names, `joinTerms` (merge of the two digit lists, with `lessTrial` on blocks — `lessC` replaces it), then `readSum`: a scan for a code naming the tape `base ++ sumRows ds`. `nameFor` replaces that scan.
- `rewind T P h`: for a backward successor call it is `plusTrial` with the name of `stem` (rank 1); for a backward transient call the name is unchanged.
- `qiPure P`: `qiNote 0 (score P)`: an ordinal notation is read off the pure tape (`score`) and compiled to a name by the arithmetic on notes (A-R2416–A-R2417); not examined further.

**Where it stops.** `findTerms T n i` is `search (certifies T n i)` over pairs (code of a list of digits, path code): it enumerates `Encodable.encode` of lists of tapes until one is found whose sum tape is named and compares equal to `i`. The codes are tape codes (72 decimal digits for two rows). So neither `timesOmega` nor `plusTrial` has a first step that can run, and replacing the scans at their ends would not make them run. No copies were written and no sum or ω-pointer tape was executed.

**Missing, exactly.** A program `digitsOf` that computes the digits of a named ordinal from the name: for a block `B` and a name `i` of `x < rank B`, a list `ds` with `Fits B ds x`. The existence proof (`digits_exist`, through `carries_acc`) descends the cone of `B` to the first block whose rank is the leading power of `x`, deciding at each tape by a comparison of ordinals. As a program the comparison is `ltE` between `i` and the name of the current tape (the navigator's own walk to it), the multiplicity is found by comparing with the tapes `sumRows ((X,k)::…)`, and the recursion continues inside `X`. Its correctness is the constructive form of `digits_exist`; not written. With it: `timesOmegaR i = endpointE (stem ++ initial X₁)`, `addR i j = nameFor (base ++ sumRows (joinTermsR ds rs))`.

**A composite translator without the derivation search** would be: on a valid tape, by the last row — a successor or transient row: translate the child (`rawStep P 0`) and apply `rewind`; a limit row: by `limit_split` / `nodel_limit_split` / `close_form` (sibling lanes) it is an ω-pointer tape (`timesOmegaR` on its body) or a closing row over a prefix base (the limit clauses), tried in that order; before all of these, `transMixedQ`, `endpointE`. The recursion is on the tape, so no enumeration is needed. Of this, what exists is `nameQ` below (Mixed, closing rows of one-function words, chain endpoints). The unary and ω-pointer cases need `digitsOf`.

## (4) The entry point without the three scans [Lean, `RoadCrossRootWalkNameQ`, `RoadCrossRootWalkNameQRun`]

- **`nameQ b fuel P`**: `allWP b`, then `endpointE`, then `transMixedQ` (in this order for cost: `describe` on a tape that is not Mixed is the expensive test). **`nameQ_sound`** (every tape, bound and fuel), `NameClassQ b P` (recognized Mixed tape, or `ParsedW b P`, or in the cone of a chain root), **`nameQ_halts`**, **`nameQ_cmp`**.
- Executed: `nq_first` (Mixed, fuel 27), `nq_cap2` (fuel 29), `nq_five` (116 rows, fuel 33), `nq_end` (the transient-image endpoint, fuel 3); `cq_first_cap2`, `cq_cap2_five`, `cq_five_end`; **`across_kinds`**: rank of `first.tape epsStep` < rank of the closing row over `cap(cap(s))` < rank of the five-letter tape < rank of `endTape`, from the four raw tapes. Peak anonymous memory 0.65 GB.

A first version tried the Mixed translator first; `nameQ` on the 62-row and 116-row limit tapes then passed 1.8 GB (in `describe`), and was stopped by the watchdog. Reordered; first version in `archive/superseded/`.

## (5) Fuel

No bound is proved. With the scans gone, in every run of this round the least fuel equals the number of steps of the returned name (12 instances, interpreter, `scratch4/U1.log`, `U2.log`), so the fuel of a clause is the fuel of its last navigator run. It is not a function of the rows of the input:

| input rows | 41 | 43 | 44 | 62 | 73 | 85 (root 1) | 93 | 116 | 128 | 156 |
|---|---|---|---|---|---|---|---|---|---|---|
| least fuel = steps | 29 | 29 | 30 | 33 | 29 | 54 | 37 | 33 | 37 | 38 |

(The 116-row and the 62-row tape have the same ordinal and the same name.) The steps are those of the name of the compiled twin block, whose rows the clause does not expose; a bound would be a bound on the navigator's steps to a block in terms of that block (round 2: none expected in terms of the target alone).

## Memory [measured, `scratch4/memory.log`, `U4.log`, `U6.log`, `U8.log`]

`lean` elaborates the theorems of a file in parallel, and several kernel evaluations then run at once. Peak anonymous memory of the executed modules, checked with `lean` under the watchdog (limit 1.8 GB):

| module | default | `-DElab.async=false` |
|---|---|---|
| `RoadCrossRootWalkRun` (round 1) | 1.18 GB | 0.96 GB |
| **`RoadCrossRootWalkExec` (round 2)** | **above 1.8 GB, stopped** | **above 1.8 GB, stopped** |
| `RoadCrossRootWalkNormalRun` (round 2) | 1.25 GB | 1.00 GB |
| `RoadCrossRootWalkLimitRun` (round 3) | 1.31 GB | 0.73 GB |
| `RoadCrossRootWalkAllRun` (round 3) | 1.72 GB | 1.36 GB |
| `RoadCrossRootWalkNameRun` (round 3) | 0.92 GB | 0.78 GB |
| `RoadCrossRootWalkParseRun` (this round, sequential in the file) | — | 1.45 GB |
| `RoadCrossRootWalkNameQRun` (this round, sequential in the file) | — | 0.65 GB |

So every build of `RoadCrossRootWalkExec` — mine in round 2 and any rebuild — used more than 1.8 GB of anonymous memory, how much is not known (I stop at the watchdog). I did not know this in round 2; the rule was 2 GB. The module is fixed and I have not changed it. Per theorem, each checked alone (`scratch4/U8.log`): `first_exec` 0.46 GB, `letter_exec` 0.59, `raise_exec` 0.65, `raiseLetter_exec` 0.88, `letter2_exec` 0.70, `coef_exec` 1.29, `level2_exec` 1.49, **`both_exec` above 1.8 GB, stopped** (the 72-row tape, fuel 66). So one theorem of that module cannot be checked under the limit at all as it stands, and the module could be brought under it only by removing `both_exec` and splitting the rest; that is a decision for the main thread.

## Not done (round 4)

- Completeness of the parser (the four lemmas of (2)); a structural inverse of `im4`.
- `digitsOf`, hence `timesOmega`, `plusTrial`, `rewind` on names with cuts; no isolated sum and no ω-pointer tape was executed; the recursive composite translator is described, not built.
- `sameGR` on `pickQ` (superseded by `allWP`, which covers its class when the parser succeeds); the other clauses of `allCode13`.
- Fuel bounds.

## Checks (round 4)

- `lake build` of `RoadCrossRootWalkSmall` (6157 jobs), `…WalkParse` (6158), `…WalkParseRun` and `…WalkNameQ` (one command, 6166 jobs), `…WalkNameQRun` (6169): each "Build completed successfully"; no error and no warning in the five modules. Trimmed logs `build-walksmall.log`, `build-walkparse.log`, `build-walkparserun.log` (covers `WalkNameQ`), `build-walknameqrun.log`; full logs in `archive/`; first build of `WalkNameQ` (before the reordering) in `archive/superseded/`.
- `#print axioms`: 11 + 5 + 10 + 3 + 8 = 37 lists, each `[propext, Classical.choice, Quot.sound]` or `[propext, Quot.sound]`. No `sorry`, no `native_decide`, no new axiom.
- Every `lean` check of this round ran under `scratch4/runlean.sh` (stops the process when its anonymous memory passes 1.8 GB, prints the peak). It stopped: the first draft of `WalkParseRun` (parallel elaboration; made sequential, 1.45 GB), the first `WalkNameQRun` (reordered entry point, 0.65 GB), and the measurements of `WalkExec` above. `lake build` is not under the watchdog; the two executed modules of this round carry `set_option Elab.async false`.
- One Lean or lake process of this lane at a time. Scratch in `scratch4/`. No claim file touched, no commit, no existing file edited, nothing deleted.

---

# Round 5 (22 December 2026, 16:15–17:10 CST) — closed on the coordinator's stop

**Status.** (0) done. (1) done: parser completeness, the structural inverse of the image, and a
clause with no scan over sources that is a law on the whole class `AllW`. (2) `digitsOf`: only
a specification on paper (below); nothing executed, nothing proved. (3), (4): not started.
The round was closed by the coordinator's stop message, not by a resisting statement.

## (0) `RoadCrossRootWalkExec` under the memory limit

- Edited (the one authorised edit of an existing file): `set_option Elab.async false` added;
  theorem `both_exec` and its `#print axioms` line removed (`bothWalk`, `tBoth`, `tBoth_legal`
  kept). Old file: `archive/superseded/RoadCrossRootWalkExec.round2.lean`.
- `both_exec` is dropped, not moved: alone its kernel evaluation passes 1.8 GB of anonymous
  memory. Its statement `transMixedR epsStep 66 (tBoth.tape epsStep) = some (0,bothWalk)`
  (72 rows, fuel 66, a name of 66 steps) is now only **[computation, interpreter]**
  (round 2, `scratch2/T3.log`).
- Dependents: `…NormalRun` and `…LimitRun` import it; `…AllRun` imports LimitRun; `…NameRun`
  and `…ParseRun` import AllRun; `…NameQRun` imports ParseRun and NameRun. None used
  `both_exec`. All seven were rebuilt, one `lake` process at a time, under a watchdog on the
  anonymous memory of every descendant process (`scratch5/runlake.sh`, limit 1.8 GB):

| module | `lake build` | peak anonymous memory |
|---|---|---|
| `RoadCrossRootWalkExec` | Build completed successfully (6070 jobs) | 1.50 GB |
| `RoadCrossRootWalkNormalRun` | (6072 jobs) | 1.23 GB |
| `RoadCrossRootWalkLimitRun` | (6152 jobs) | 1.21 GB |
| `RoadCrossRootWalkAllRun` | (6160 jobs) | 1.78 GB |
| `RoadCrossRootWalkNameRun` | (6164 jobs) | 0.98 GB |
| `RoadCrossRootWalkParseRun` | (6163 jobs) | 1.44 GB |
| `RoadCrossRootWalkNameQRun` | (6169 jobs) | 0.66 GB |

  `…AllRun` is 20 MB under the watchdog limit (it has no `Elab.async false`; it was not mine to
  edit this round; sequentially it measured 1.36 GB in round 4). Logs: `build5-*.log`, full
  logs in `archive/`.

## (1) Parser completeness

Test before the proof [computation, interpreter, `scratch5/lean/V1.lean`, `V1.log`]: all words
with at most 4 nodes over the step and the index letters of the sources with codes below 4
(atoms `s, x0..x3`; `cap`, `rep · 0`, `rep · 1`, `cat`; 450 words), steps (seed, seed) and
(move seed seed, seed), slot 30: `parseE 4` returns a word with the same segment on every one.
0 failures of 900.

`RoadCrossRootWalkImage` (new, built):
- `jump_ne_three`, `jump_small`, `jump_four`, `jump_three`, `jump_ge`, `sh_small`, `sh_ge`.
- `Ptr m r` (a row beginning `0,1,2` has fourth entry at least `m`), `AllPtr`.
- **`image_rows : ∀ s, ∃ R, Src.im4 epsStep s = nodeRow 3 4 :: R ∧ AllPtr 4 R`**.
- `image_factor : factorRows <+: Src.im4 epsStep s`.

`RoadCrossRootWalkParseComplete` (new, built). The four lemmas, in the order asked:
1. first row: `Head L` (the step begins with its stub); `den_head`; in `good_cap` the closing
   row is not the start of a step.
2. index letter against a closed step: **`letter_none`** (after a step alone no image matches)
   and `best_none`.
3. longest image: **`letter_long`** (after an index step no longer image matches), `best_spec`
   (the fold returns a matching candidate of greatest length), `best_some`.
4. stack invariant: `Tail`, `Run` (with `Run.append`, `Run.close`, `Run.finish`), `Good`,
   `good_two`, `good_many`, `good_cap`, **`good_den`**.
- **`parse_complete`**: `Head L → 4 ≤ j → Visible b e → ∃ e', parseE b L (|D|+1) j D [] = some e'
  ∧ e'.den (advAtoms L LX) j = D`, `D = e.den (advAtoms L LX) j`.
- `Below b e` (every index letter `i` has `(ltr i).code < b`), `AllWB b P` (the tapes of `AllW`
  whose step sources have codes below `b` and whose word is `Below b`).
- **`parsed_of_class : AllWB b P → ParsedW b P`**, **`allWP_class_law : LimitLawOnC (AllWB b)
  (allWP b)`**, `class_allW : AllWB b P → AllW P`, `allW_bounded : AllW P → ∃ b, AllWB b P`.

## (1, second half) The structural inverse of the image

Design: whether a row is a node (first entry 0) is unchanged by every relabeling (`jump`,
`sh`), so the source is read from the list of Booleans `rows.map isNode`, with no un-relabeling:
after the five header rows, count the position copies (7 rows, the seventh not a node), read
the first factor at offset 6 of the next block, count the reader copies (the row after the
factor is not a node), read the second factor. Every result is then checked by recomputing
the rows, so soundness needs nothing.

Test before the proof [computation, interpreter, `scratch5/lean/V2.lean`, `V2.log`]: the 293
sources with codes below 400 that have a level and an image of at most 4000 rows (longest 670
rows): `kindsOf` equals the kinds of the image, `unK` returns the source after each of five
tails and inside a relabeled index step. 0 failures. The word test of (1) again with `parseS`
and `stepS`, plus the step (seed, move seed seed) up to 3 nodes: 0 failures of 990.

`RoadCrossRootWalkInverse` (new, built):
- `isNode`, `kindsOf`, **`kinds_image : (Src.im4 epsStep s).map isNode = kindsOf s`**,
  `kinds_relabel`, `kinds_copies`, `gStep_kinds`.
- `unK`, **`unK_complete : (kindsOf s).length ≤ f → ¬ mvK <+: rest → unK f (kindsOf s ++ rest)
  = some (s,(kindsOf s).length)`** (induction on `Src`).
- `letterS`, `parseS` (the parser with `bestLetter b` replaced by `letterS`), `stepS`.
  `letterS_some`, `letterS_none`, `GoodS`, `goodS_den`,
  **`parseS_complete : Head L → StepK L → 4 ≤ j → ∀ e, ∃ e', parseS L (|D|+1) j D [] = some e' ∧
  e'.den … = D`** (every word, no bound), **`stepS_complete : stepS (e.den (advAtoms (gStep p q)
  LX) j) = some (p,q)`**.
- `allWS : LimitCodeC` (sources of the step from `stepS`, word from `parseS`, then `tryAQ`).
  `allWS_free` (sound on every input), `allWS_safe`, `allWS_solves`,
  **`allWS_law : LimitLawOnC AllW allWS`**. No scan over sources and no bound `b` remains.

Runs of `allWS` on raw tapes [computation, interpreter, `scratch5/lean/V3.lean`, `V4.lean`]:
the same results as `allWP 4` on `closeW first (cap(cap(s)))` (fuel 29, `cap2Walk`),
`closeW first wSix` (156 rows, fuel 38, `sixWalk`), `closeW tRaise wRaise` (85 rows, fuel 54,
root 1). A tape with an index letter of source code 5 (`s · x5`, 167 rows): `allWP 4` returns
nothing at fuel 60 (the letter is outside its bound); `allWS` returns a name of 68 steps at
root 0 at fuel 100 (nothing at fuel 60; least fuel not measured). These runs are not kernel
theorems: no `…InverseRun` module was written.

## (2) `digitsOf`: specification only (not executed, not proved)

Read: `Fits`, `digits_exist`, `carries_acc`, `carries`, `sumRows`, `Body`, `lift_reach`,
`findTerms`, `certifies`, `readSum`, `addTrial`. What Codex's addition needs is, for a root `n`
and a name of `x` below the rank of the block `ceilingRows T n`, a list `ds` with
`Fits (ceilingRows T n) ds x`; `findTerms` gets it by a search over the codes of evidence lists.

Proposed program (on paper). One oracle: for a tape `Q` in the cone of root `n`,
`below Q := cmpE i (n, navT … Q)`, the comparison of the given name `i` of `x` with the
endpoint name of `Q`. State: the digits so far `pre`, the block `X'` of the last digit (at the
start the root block), a current block `U` in the cone of `X'`. Test tape of a block `W`:
`base ++ stack (sumRows pre) (leaf ++ W)`, of rank `value pre + rank W`.
- last row of `U` of upper kind: `U :=` the block of child 0 (same rank);
- `U = D ++ [nodeRow 3 (slot D)]`: if `x < value pre + rank D` then `U := D`; otherwise `D` is
  the block of the leading power: find the multiplicity `k` by comparing `x` with the tapes of
  `pre ++ [(D,k)]`, `k = 1,2,…`, append `(D,k)`, continue in `D`;
- `U = D ++ [nodeRow p (slot D)]`, `3 < p`: the first child `i` whose block `W` has
  `x < value pre + rank W`; `U := W`;
- stop when the tape of `pre` compares equal to `x`.
Intended statements: (a) for every run, `Fits B ds (value ds)` — structural, from the three
step facts inside the proof of `carries_acc` (`upper_calls`/`rank_m`, `Block.prefix`,
`rank_lim`/`later_calls`) read forwards, and independent of the comparisons; with the final
equality test this gives soundness on every input; (b) halting with `Fits B ds x` when `i`
names `x` below the rank of the block — the constructive form of `digits_exist`.
Facts (b) would need that I have **not** checked: that every test tape is in the cone of root
`n` (from `Fits.name` and `lift_reach`, for blocks `W` that are not in place); that `navT`
halts on them at a usable cost; that `stack [] V` is `V`. The classical steps in Codex's
proofs that the program replaces by tests: `lt_or_ge x z` and `Ordinal.lt_iSup_iff` in
`carries_acc`, `Ordinal.log`/`div`/`mod` in `digits_exist`. I found no further fact that is
only classical, but this was not tested by writing the proof.

## Not done (round 5)

- (2): no Lean definition of `digitsOf`, no execution on small instances, no proof.
- (3) `timesOmegaR`, `addR`, `rewindR`; (4) the recursive composite translator and the
  comparison of its halting class with `CompositeInput`: not started.
- No kernel-checked instance of `allWS`; no entry point built on `allWS` (`nameQ` still uses
  `allWP b`).
- `both_exec` is no longer a theorem.
- The least fuel of `allWS` on the code-5 letter tape was not measured.

## Checks (round 5)

- `lake build` (single modules, one process at a time): `RoadCrossRootWalkImage` — Build
  completed successfully (6159 jobs), peak 0.31 GB; `RoadCrossRootWalkParseComplete` — (6160
  jobs), 0.33 GB; `RoadCrossRootWalkInverse` — (6161 jobs), 0.38 GB; the seven rebuilds in the
  table above. Logs `build-walkimage.log`, `build-walkparsecomplete.log`,
  `build-walkinverse.log`, `build5-*.log`.
- `#print axioms`: 5 + 8 + 6 lists in the three new modules, every one
  `[propext, Classical.choice, Quot.sound]` except `jump_ne_three`: `[propext, Quot.sound]`.
  No `sorry`, no `native_decide`, no warnings in the three new modules.
- Every olean of the ten modules is newer than its source; the scratch copies in
  `scratch5/lean/` of the three new modules and of the edited `…Exec` are identical to the
  files in the tree. Nothing of mine in the tree is unbuilt; nothing was moved out of the tree.
- No commit, no git state change. Tracked files changed in the working tree
  (`I1-PROGRAMME.md`, `ROADMAP.md`, two files under `lanes/main/i1-review-2026-12-19/`) are
  not mine.
