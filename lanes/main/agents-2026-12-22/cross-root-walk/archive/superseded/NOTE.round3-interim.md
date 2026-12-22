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

# Round 3 (22 December 2026, 14:38 CST –)

**STATUS: IN PROGRESS (interim list; replaced at the end).** Built and executed: `RoadCrossRootWalkLimit` (`sameGR`, `sameGR_law`), `…WalkLimitRun` (`missed_exec : sameGR (missed epsStep) 29 = some (0,twinWalk)`, `ss_exec`, `cap_exec` fuel 124, `letterBase_exec` fuel 35), `…WalkAll` (`allWR`, `allWR_law`, `limitR_law`), `…WalkAllRun` (`all_raise_exec` fuel 49 root 1, `all_index_exec` fuel 257, `all_raiseCap_exec` fuel 124), `…WalkEnd` (names ending at any tape: `comparisonE`, `navT_complete`, `endpointE_halts`), `…WalkName` (`nameR`, `nameR_sound`, `nameR_halts`, `nameR_cmp`). Measured: scan codes of the clauses (`step·letter` 17 850 625; `cap(cap(step))` 50 625), small code of the block of rank ω² 123, tape codes of the derivation search (`scratch3/enc.log`: 72 decimal digits for the 2-row base tape, 10 431 979 digits for the 16-row chain root). In work: executions of `nameR`.
