# CROSS-ROOT — the increment operation exists in Codex's block calculus; connected to the limit rule, with one clause proved to stabilize on an explicit class

22 December 2026, 01:28–01:58 CST · Claude lane (Fable 5.2), `lanes/main/agents-2026-12-22/cross-root-increment` · [Lean] Candidate A · Components 3, 4, 5, 6 · no A-R number taken

**Result.** The operation the limit lane named as missing — a name for `G (offset G z + δ)` — was already in the repository, in Codex's modules of A-R2404, A-R2407 and A-R2408, as an operation on blocks in a common cone. It has no bound at ω^ω (that bound belongs only to the arithmetic on names of A-R2416–2417). The limit lane did not use it. This round connects it: the open in-place statement is true, both level functions (`level a F b` and the base function `F` itself) get the operation over chain bases, and the word clause is a limit law on an explicit class with a membership theorem. **The full `LimitLaw` is not reached.**

Modules (new, each built alone): `RoadCrossRootInc`, `RoadCrossRootIncStep`, `RoadCrossRootIncIndex` in `lean/LogicUnity/CrossRepo/`, namespace `LogicUnity.CrossRepo.RoadCrossRoot.Calc`. Nothing existing was edited.

## (1) Audit: what existed

| Lean (Codex) | what it gives | G | increments | bases |
|---|---|---|---|---|
| `carries` (`RoadCrossRootInitial`), `digits_exist` (`RoadCrossRootDigits`) | every power of ω below the rank of a block has a block with its initial row in place; every `x` below that rank is a finite list of such digits | — | — | any block |
| `Fits.emit`, `Fits.place` (`RoadCrossRootEmit`) | for any advancing step `T` of a normal `F`, a base `U` of rank `F α`, and digits fitting below a block `B`: `emitDigits T U ds` has rank `F (α + x)` and is in place below `U ++ placed T B (slot U)` | any `Advances T F` | all `x` below the rank of `B` | any `U` over which the index step by `B` is in the cone |
| **`window_exists`** (`RoadCrossRootWindow`), `window_ready`, `named_ready` (`RoadCrossRootIndices`) | `windowTape` of rank `sectionAfter F a b x`, in place below `pb T (n+1)`, hence named in root 0 | `level a F b` | **every `x` below the rank of the reading base** | reading bases `seqB T V n j` in the window (existence only: the digits come from `digits_exist`) |
| **`spend_total`**, `spend_fixed` (`RoadCrossRootFeedback`), `Spare.feed_emit` (`RoadCrossRootSpare`) | the executable loop `spend T U xs` halts on a block of rank `F (α + x)` with a spare step | any advancing `T` with epsilon range | amounts `Amount E xs x` (a list of blocks with initial rows in the cone) **below every fixed point of `F` above `F α`** | `U` with the upgraded step in place: `Spare E (upgrade T) U (F α)` |
| **`run_move`** (`RoadCrossRootOrigin`) | the executable `runMove T U V W xs` halts on a block of rank `sectionAfter F a b x` with a spare inscribed step | `level a F b` | amounts under `Bounds F a b x z`, `x = 0 ∨ ω ≤ x` | an origin `U` with `Origin E T F U V W z a b`; supplied from syntax only inside the Mixed translator (`record_hits`, `RoadCrossRootRecord`) |
| `finitePowerBlocks_place` (`RoadCrossRootPowerRange`), `fixedPair_covers`, `epsilon_index` (`RoadCrossRootEpsilonPath`, `…PowerRange`) | the blocks of rank `ω^k` are in place in `factorRows`; ε-steps with index `< ω^ω` over the block of rank ε₀ | ε | `< ω^ω` | `rootZero` only (index 0) |
| `qiEpsilon`, `qiEpsilonIndex` (A-R2417) | names to names | ε | index `< ω^ω` | — |

So: for `G = level a F b` the operation existed for every increment below the rank of the reading base (existence) and as a program on block lists (`run_move`). For `G = F` (ε) it existed as a program (`spend_total`) wherever the upgraded base step is in place over the base; the instance over a chain base was not stated. Inputs are blocks with initial rows in a common cone, not names; no names-to-names map is assembled.

## (2), (3) What is proved here

**The open in-place statement of the limit lane is true** [Lean, `RoadCrossRootInc`].
- `omegaLetter_copies : omegaLetter h = finitePowerBlocks (h+1)`; `omega_factor : InPlace factorRows (omegaLetter h)`; **`omega_chain : InPlace (seqB T V n k) (omegaLetter h)`** for all `T V n k h`. In particular `omegaLetter h ++ [nodeRow 3 _] = omegaLetter (h+1)` is in place in every reading base.

**G = `level a F b`** [Lean, `RoadCrossRootInc`].
- `offset_shift`: `zB ≤ zU < G (offset G zB + t)` and `ω ≤ δ` give `offset G zU + δ = offset G zB + δ`. `offset_window`.
- **`increment_named`**: for chain data (`V` with initial row in place below `pb T n`, `W` with initial row in place in `seqB T V n j`, `a < zr F (n+1)`, `rB F a n j < nextOf (level a F b) a`), every `z` with `a ≤ z < sectionAfter F a b t` (`t` finite) and every `δ` with `ω ≤ δ < rB F a n j`: there are digits `ds` and a code `c` with `windowTape T (seqB T V n j) V W ds` a block of rank `level a F b (offset (level a F b) z + δ)`, in place below `pb T (n+1)`, and `denotes T (0,c)` of that rank. Existence form (the digits are not computed).
- **`omega_twin`**, `omega_named`: for `δ = ω^(h+1)` the twin is literal: `seqB T V n j ++ placed (inscribe (atBlock V) W T) (omegaLetter h) (slot (seqB T V n j))` is in place below `pb T (n+1)` with rank `sectionAfter F a b (ω^(h+1))`, and is named.

**G = `F` (the base function; ε at the epsilon base)** [Lean, `RoadCrossRootIncStep`].
- `upgrade_move : upgrade T j <+: movePosition T j`: the self-position step begins with the base step, a feedback row and a closing row. Found by one single-step evaluation in the Python port (`archive/scratch/e1.py`), then proved.
- **`fed_inplace`**: over an epsilon base `B`, `B ++ feed T (slot B)` descends in place to `B ++ placed T X (slot B)` for every `X` in place in `B`. `fed_rank`: its rank is `F (offset F z + x')` for `Block X (1 + x')`.
- `zr_fixed : F (zr F (n+1)) = zr F (n+1)`; `step_letter`: every letter in place in `pb T n`, placed on the base step over `pb T n`, is in place below `pb T (n+1)`.
- **`step_increment_named`**: for every `n` and every `δ < zr F (n+1)`: `emitDigits T (pb T n) ds` is a block of rank `F (zr F (n+1) + δ)`, in place below `pb T (n+1)`, with an accepted name of root 0. Existence form.
- **`step_block`**: the operation on tapes — for ANY block `X` of rank `δ` in place in `pb T n`, the tape `pb T n ++ placed T X (slot (pb T n))` is in place below `pb T (n+1)` and has rank `F (zr F (n+1) + δ)`. **`eps_block_named`**: at the epsilon base `transFirst` halts on that tape and its answer denotes `ε_ (z + δ)`.
- `step_omega`: the literal twin for `δ = ω^(h+1)`. `omega_omega`: `[nodeRow 3 4, nodeRow 4 5]` is in place in `factorRows` and has rank `ω^ω`.
- **`eps_words_named`**: the closing row over any word in the epsilon step and its closings, over `pb epsStep n`, has rank `ε_ (z + ω^(ht e + 1))` (`z = zr ε (n+1)`), and `transFirst` names it through the letter twin. **`inner_named`**: the limit lane's smallest interior pointer over `pb epsStep n` has rank `ε_ (z + ω^ω)` and `transFirst` names it through the twin with the letter of rank `ω^ω`.
- **`chain_upgrade : Spare (pb T (n+1)) (upgrade T) (pb T n) (F (zr F (n+1)))`** and **`step_spend`**: for an amount `Amount (pb T (n+1)) xs x` below every fixed point of `F` above `zr F (n+1)`, Codex's loop `spend T (pb T n) xs` halts on a block of rank `F (zr F (n+1) + x)` and that rank has an accepted name of root 0. This is the operation as a program, with the increment given as a list of blocks.
- `spare_upgrade`, `section_spend`: every block carrying a spare inscribed step (every output of `run_move`) carries the upgraded base step, so the same loop runs there.

## (4) One clause, completely: words in one inscribed step

[Lean, `RoadCrossRootInc`.] The limit lane's `exprTwin` clause put the twin on the given base and returned the first matching code, so it had no membership theorem. The new clause puts the twin on a chain reading base and searches for a code on which the whole attempt succeeds.

- `segCode`, `segCode_spec : segCode e ≤ f → SegE.ofNat (fun _ => ()) f (segCode e) = e` (the encoding the limit lane had not written).
- Program `exprG` (`tryX`, `bodyX`): on input `P`, search sources `p`, `q`, numbers `m`, `k`, `t` and a word `e`; check `lv4` on both sources, `P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P)))`, `goodBase (baseOf P)`; name the base, `stem ++ im4 p`, the reading base `gBase p m k`, and `t+1` steps over it; require (base ≥ reading base, or position-led and base ≥ position) and base < the `t+1` steps; output `transFirst` of `xTwin p q m k (ht e)`, the index step with the letter `omegaLetter (ht e)` over the reading base.
- **`expr_same`**: under those comparisons the parent has the rank of the twin. `exprG_safe`: sound on every target.
- **`exprG_law : LimitLawOn ExprG exprG`**.
- Membership: `exprG_chain` (twin over any reading base in the window with the coefficient in place in it; any tested composite base between that reading base and a finite sequence over it; any word). **`exprG_led`**: sources with `lv4 q ≤ lv4 p`, ANY word `e`, any base that passes `goodBase`, is a composite input, and has rank in `[rank p, sectionAfter ε (rank p) (rank q) t)` for some finite `t`.
- **`exprG_names`**: on that class the parent is a target of rank `sectionAfter ε (rank p) (rank q) (ω^(ht e + 1))` and from some fuel on `exprG` returns a name of it. **`expr_first`**: with no rank hypothesis at all — for every word `e`, the closing row over `e` in the first inscribed step over the Mixed tape `move seed seed` is named by `exprG` from some fuel on; for `e` the single step this is the tape `transFirst` misses.
- `allCode6`, `all_law6 : LimitLawOn Covered6 allCode6`, `limitLaw_of_rest6`.

The class is syntactic in the shape (two position-led sources, any word in `atom`, `cat`, `rep`, `cap`) and in the base families of `goodBase`; the window on the base's rank is decided by the program through names, not syntactically. Repeated steps (`many_close`, the `TwiceClosing` clause) are words `rep`, `cat`, so they are inside this clause.

**A second clause in the same shape** [Lean, `RoadCrossRootIncIndex`]: `class_key`, `indexG`, `index_same`, `indexG_law : LimitLawOn IndexG indexG`, **`indexG_led`** (closing rows over an index step by a source image of level at most that of the position; twin with the letter `im4 r ++ [nodeRow 3 _]`), `allCode7`, `all_law7`, `limitLaw_of_rest7`.

## Not done

- No names-to-names map. The operation takes blocks in a common cone. `increment_named` and `step_increment_named` are existence statements; the executable forms are Codex's `run_move` and `spend` on block lists, and the literal twins for `ω^(h+1)`, `β·ω` (β a source rank) and `ω^ω`.
- Bases outside the window. Every clause needs the base's rank between a chain reading base (or the position) and a finite point above it. For a base beyond all finite points the rank is `sectionAfter F a b (γ + δ)` with γ the index of the base relative to the position, and γ is not computed. [hand] For a Mixed-recognized base γ is determined by the normal form of its expression (the largest subterm whose operation is at least the step's, as in Codex's `chooseBase`); not formalized.
- Words with index-letter atoms (`jump_expr_close` in general): `increment_named` gives the name's existence; no literal letter for a sum, no clause.
- A program clause for words in the epsilon step: `eps_words_named` and `inner_named` are naming theorems over `pb epsStep n` only, not `LimitCode` clauses, and not over other bases.
- Reading segments, steps of two different functions, general interior pointers, tapes not starting with `stem`, ω-pointer tapes failing a side condition: untouched (not in this lane's brief).
- The programs were not executed to a name (`transFirst` is a certified search with no practical bound). The evidence is the theorems.

## Does the full limit law now look reachable

The obstruction the limit lane stopped at is gone: for the one-function grammar a rank law does become a program clause, as `exprG` and `indexG` show, and the increment is not bounded by ω^ω. What remains is not this operation. It is (i) the index of an arbitrary base relative to the step's function (needed outside the finite window), (ii) rank laws for the shapes the limit lane left without one, and (iii) limit tapes not of the form `stem ++ closeAt U S`. For (i) over Mixed-recognized bases the natural route is to build the answer as a normalized expression and hand it to Codex's compiler (`record`, `run_move`), which already handles arbitrary index amounts; that needs the block of a translated tape, not only its name. I did not start it. My judgment: reachable for closing rows over Mixed-recognized bases with one-function words; no evidence either way for (ii) and (iii).

## Tried and dropped

- Identifying the block that `carries` supplies with `omegaLetter h` by uniqueness of ranks in a cone. Ranks are not unique in a cone (transient calls keep the rank), and `initial_unique` needs both initial rows already in place, so the argument is circular. Replaced by the direct construction `finitePowerBlocks_place`.
- No cone search was run. One Python evaluation of single calls (`e1.py`, prefixes of `stem ++ pb epsStep 0`, under `ulimit -v 2000000`, well under a second) showed the feedback row; no bounded search and no control were needed.

## Checks

- `lake build LogicUnity.CrossRepo.RoadCrossRootInc`: Build completed successfully (6139 jobs). `…IncStep`: completed (6140 jobs). `…IncIndex`: completed (6140 jobs). No error and no warning in the three modules. Trimmed logs `build-inc.log`, `build-incstep.log`, `build-incindex.log`; full logs in `archive/`.
- `#print axioms` on 14 + 14 + 6 theorems: `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, no `native_decide`, no new axiom.
- One Lean or lake process at a time. Scratch in `archive/scratch/`. The claim file was not touched; no commit; no existing file edited.

---

# Round 2 (22 December 2026, 01:58–02:28 CST): bases outside the window, words with letters, epsilon-step clauses, an execution check

Six new modules, each built alone with `lake build`: `RoadCrossRootIncSum`, `RoadCrossRootIncSame`, `RoadCrossRootIncWord`, `RoadCrossRootIncEps`, `RoadCrossRootIncFixed`, `RoadCrossRootIncReader`. No `sorry`, no `native_decide`; 48 `#print axioms` lines, all `propext`, `Classical.choice`, `Quot.sound`. Nothing existing was edited (round 1's modules included).

**Result.** For closing rows over one-function words, the window on the rank of the base is gone on two decidable classes of Mixed-recognized bases (same head as the step; head above the step). The answer is compiled from the description of the base by Codex's compiler, extended by one kind of digit. Words with index letters are a clause. Words in the epsilon step and the smallest interior pointer are clauses over every Mixed-recognized base and over the chain's reading bases. One case of the index of a base is not done (head below the step), with the missing statement given. No clause can be executed to a name; the reason is measured.

## (1) The index of a base

**What the route needs.** For the level functions the description of the base (`describe`, an `Expr`) is enough; the block of the translated tape is not needed. But the answer is NOT the rank of a Mixed tape, so "write a source and call `qiName`" cannot work:

- [Lean] **`snoc_not_mixed`**: for a base described by `move 0 u v s` and any `f`, the value of `move 0 u v (s ++ [ω^f])` is the rank of no legal Mixed term. (Every digit of a Mixed index word is at least the seed; Codex's `writeSum` fails on a digit `(none, f)` for the same reason.)
- [Lean, `RoadCrossRootIncSum`] The extension that is needed: `History.small`, `Written.small`, `writeSmall`, `writeSmall_spec`, and **`nameHead_hits`**: for clean printable `u`, `v` and a sorted sum `s` whose digits are `ω^(w + f)` (w clean printable) or `ω^f` with `f > 0`, with `move i u v s` proper, the trial `nameHead T i u v s n` halts on a code `c` with `denotes T (n,c) (headVal F i u v s)`, at any root `n` above the stages. `record_hits` and `run_move` are used unchanged.

**Case A, same head** [Lean, `RoadCrossRootIncSame`].
- `offset_point : offset G (G c) = c + 1`. **`same_rank`**: if `describe (epsStep 5) (stem ++ U) = some (move 0 u v s)` and `u`, `v` have the ranks of the sources `p`, `q`, then `stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))` has rank `headVal ε 0 u v (s ++ [ω^(ht e + 1)])`. No condition on the rank of `U`.
- `snoc_named`; program **`sameG`** (parse the base with `describe`, compare position and coefficient with `cmpExpr`, compile the extended head); **`sameG_law : LimitLawOn SameG sameG`**; `sameG_names`.
- Class `SameG`: `P = stem ++ closeAt U (e.den (fun _ => gStep p q) (slot U))`, `lv4` defined on `p`, `q`, `describe (epsStep 5) (stem ++ U) = some (move 0 u v s)`, `cmpExpr u (form p.term) = .eq`, `cmpExpr v (form q.term) = .eq`. A decidable condition on the tape; no rank hypothesis, no comparison of names, no chain twin.
- Membership: `sameG_mixed` (the row part of any legal Mixed tape whose normal form is `move 0 (form p.term) (form q.term) s`); **`same_letter`** (the base `move seed seed` with one child and word `[0]`, rank the C-th point — outside every finite window); `same_first`.

**Case B, head above the step** [Lean, `RoadCrossRootIncFixed`].
- `offset_absorb`, `fixed_index`, **`head_fixed`**: a head with a later stage, or stage zero and a larger position, or the same position and a larger coefficient, is a fixed point of `level a F b` (for `a`, `b` below it). Its index is itself.
- `fixedTest` (decidable, by `cmpExpr`), `fixedTest_spec`; **`fixed_rank`**: the rank of the closing row is `headVal ε 0 (form p.term) (form q.term) [z, ω^(ht e + 1)]`, the digit `z` being the description of the base; `fixed_named`; program `fixG`; **`fixG_law : LimitLawOn FixG fixG`**; `fixG_names`.
- Membership: **`fixed_raise`** — over the stage-one Mixed tape `raise (move seed seed)`, every word in the first inscribed step of stage zero; the rank is named at root 1.

**Not done: the head of the base is below the step** (stage zero and a smaller position, or the same position and a smaller coefficient), and bases at or below the position (including the seed). Missing statement, exactly [hand, not attempted in Lean]: for a clean `w = move 0 u' v' s'` with value above `a` and head below `(a, b)`, with `G = level a ε b`,

    offset G (w.val) = offset G (max (v'.val) (w₁.val))

where `w₁` is the expression of the leading digit of `s'` (only `v'.val` if `s'` is empty). Argument: every point of `G` that is at most `w.val` is at most the coefficient or is a fixed point of `level a' ε b'`, hence at most the index. With it the index is computed by recursion on the weight of the description, each step landing in Case A, Case B, or "below the position" (index 0).

## (2) Words with index letters — one clause, with membership

[Lean, `RoadCrossRootIncWord`.] Letters are images of sources (`LX`, every code is a letter, a source without a level stands for the seed). The increment is computed symbolically by Codex's exact arithmetic on sums:

- `mem_addOnto`, `Digs` (the digits of `cnfAdd`, `cnfMulPow` come from their arguments); `incCnf`, **`incCnf_spec`** (`cnfVal (incCnf e) = e.inc (advWeights Lr)`, sorted); `deltaCnf` (`inc e · ω`, one digit: `delta_form`), `ansSum s e = cnfAdd s (deltaCnf e)`, `ans_spec`.
- `digit_lt_eps`, **`proper_ans`**: the answer is a proper head (so the compiler applies and absorbs the digits of the base below the new digit).
- **`word_rank`**: over a base with the same head, the closing row over any word in the inscribed step, its index steps by source images, concatenations, repetitions and closings has rank `headVal ε 0 u v (ansSum s e)`. `word_named`.
- `wCode`, `wCode_spec`; program `wordG`; **`wordG_law : LimitLawOn WordG wordG`**; `wordG_names`; membership `wordG_mixed`, `word_letter`, `word_first`. The class is decidable, with no rank hypothesis.

Only over same-head bases. Over a base above the step the same construction works with the digit `z` in front; not written. Over window bases round 1's clauses cover letter-free words and one index step.

## (3) Words in the epsilon step and the smallest interior pointer — clauses

[Lean, `RoadCrossRootIncEps`.] The values `ε_ (α + δ)` are not values of Codex's expressions, so here the block IS needed:

- `record_spare` (Codex's `record_hits`, keeping the spare inscribed step that `run_move` returns); `feed_stage` (the base step with its feedback row begins every inscribed step of every stage); **`written_fed`**: for any described tape, `writeExpr` halts on a block of its rank containing the seed, with `Y ++ feed T (slot Y)` in place in the root of its stages. `atRoot_place`, **`fed_named`**.
- **`epsG_law : LimitLawOn EpsG epsG`**, class `EpsG`: `P = stem ++ closeAt U (e.den (fun _ => epsStep) (slot U))` with `stem ++ U` recognized as a Mixed tape (any stage). **`innerG_law : LimitLawOn InnerG innerG`**, class `InnerG`: the smallest interior pointer over the same bases (letter of rank `ω^ω` found by Codex's `pick`). Both classes are decidable; no rank hypothesis.
- Over the chain's reading bases: `feed_reader`, `reading_letter`, **`epsC_law`**, **`innerC_law`** (twin on the same base, which is in place below the next self-position base).
- Not done: bases that are source images `im4 s` (chain blocks; the spare after the image is available for position-led sources by `twinSeq`, not written).

## (4) The class, and the residue

`all_law11 : LimitLawOn Covered11 allCode11`, `limitLaw_of_rest11`. `Covered11` is the union of:

| class | shape | what remains semantic |
|---|---|---|
| `SameG`, `WordG` | word in one inscribed step (with index letters for `WordG`), base described by a head `move 0 u v s` with the step's position and coefficient | nothing |
| `FixG` | word in one inscribed step, base described by a head above the step and above both arguments | nothing |
| `EpsG`, `InnerG` | word in the epsilon step, or the smallest interior pointer, over any Mixed-recognized base | nothing |
| `EpsC`, `InnerC` | the same over a chain reading base `seqB (im4 p) m k`, `lv4 p ≤ m` | nothing |
| `ExprG`, `IndexG` (round 1), `ClosingG` (limit lane) | word / index step / single step over a tested composite base | the rank of the base between a chain reading base (or the position) and a finite point |
| `SelfClosing` | self-position closing over `pb m` | nothing |
| `IndexClosing`, `ReaderClosing`, `TwiceClosing`, `ExprClosing` (limit lane) | — | "the twin is a composite input" |

Also [Lean, `RoadCrossRootIncReader`] **`reader_chain`**, **`reader_composite`**: the reading closing row over a self-position base `pb epsStep n` (position a source image of level at most `n`) is itself in place below `pb epsStep (n+1)`, hence a composite input. Over these bases the limit lane's reader shape is not in the residue at all, and needs no twin at a raised position.

Residue, with my judgment of each part:

1. Closing rows over one-function words on a Mixed-recognized base whose head is below the step, or at or below the position. **Same means**; the statement above is what is missing.
2. Words with letters over bases other than same-head. **Same means** (not written).
3. Reading segments. Over self-position bases settled (`reader_composite`). Over other bases: the rank is a point at the raised position `π+1`, which is not a value of an expression (positions are expressions) — **same means only by a chain twin with a window** (the closing row over `pb n`, selected by comparison as in round 1); a window-free clause needs something new. Reading segments inside longer words: no rank law; **new**.
4. Two different step functions. `head_fixed` gives what the limit lane lacked for `two_jump`: points of the higher function above both arguments are fixed points of the lower, hence in its range. So the dominated case is **same means plus one lemma** (range inclusion from `head_fixed`, and the symmetric `dom_sup`). Words mixing two functions freely: **new** (no rank law).
5. General interior pointers. The name side is the same means: over a same-head base the digit is `ω^ω` or `w·ω^ω`, an admissible digit of `nameHead`. The rank law for a pointer into an arbitrary step is missing (the limit lane's `seq_cap` is for `epsStep` only): **one new rank lemma**, then same means.
6. Limit tapes not starting with the stem. Nobody has analysed them; whether they are Codex's sums is not known. **New**; no evidence.
7. ω-pointer tapes failing a `times` side condition. Not analysed. **New**; no evidence.
8. Bases that are not Mixed-recognized and not chain blocks. **New**.

## (5) Execution check — no clause can be run to a name; the reason

[measured, `run-check.log`; Python port, `ulimit -v 2000000`, under 10 s, one process.]

An address is `(root, path code)`, the path code being `number xs` for a walk `xs` (Mathlib's list encoding: each step squares). Every name-producing step in this line — `search`, `atRoot`, `literal`, hence `transFirst`, `qiName`, `nameHead` — is a linear scan of all codes up to the answer.

- Codes of walks: `[0]*8` has 23 decimal digits, `[0]*10` has 91, `[0]*12` has 363.
- Bounded breadth-first search from `family epsStep 0` (child index < 3, tapes of at most 400 rows, 60 000 tapes, every walk shorter than 38 expanded; control: it finds `stem ++ pb epsStep 1` by the one-call walk `[0]`): no walk names `stem ++ factorRows` or `stem ++ pb epsStep 0`.
- The all-zero walk from the root does not name either within 600 calls (tape past 3000 rows).

`stem ++ factorRows` is the image of the seed source; every attempt of `exprG`, `indexG`, `closeG` names it, and `sameG`/`wordG`/`fixG` name blocks that contain it. So within these bounds the smallest instance of any clause needs a path code of a walk of length at least 38, a number of more than 10^10 decimal digits, and a scan up to it. The blow-up is not in a sub-search of the clauses; it is the address format together with search by enumeration. The bounds are not a proof that no shorter naming walk exists (larger child indices or longer tapes are not covered). A runnable version needs addresses given as walks and a translator that constructs the walk instead of searching for its code; that is a change to Codex's `Address`, not attempted.

## Checks (round 2)

- `lake build` of `RoadCrossRootIncSum` (6142 jobs), `…IncSame` (6143), `…IncWord` (6144), `…IncEps` (6145), `…IncFixed` (6146), `…IncReader` (6147): each "Build completed successfully"; no error, no warning in the modules. Trimmed logs `build-incsum.log`, `build-incsame.log`, `build-incword.log`, `build-inceps.log`, `build-incfixed.log`, `build-increader.log`; full logs in `archive/`.
- 4 + 11 + 12 + 10 + 9 + 2 = 48 axiom lists: standard three only.
- One Lean or lake process at a time. Scratch in `archive/scratch2/`. No claim file touched, no commit, no existing file edited.

---

# Round 3 (22 December 2026, 02:28–03:01 CST, cut off by a usage limit; this section written 13:30 CST on resumption)

Four new modules, each built alone with `lake build` (6148, 6149, 6150, 6151 jobs, each "Build completed successfully"): `RoadCrossRootIncIdx`, `RoadCrossRootIncAll`, `RoadCrossRootIncJunk`, `RoadCrossRootIncInner`. No `sorry`, no `native_decide`; axiom lists `propext`, `Classical.choice`, `Quot.sound` only (one list, `jstar_shape`, is `propext`, `Quot.sound`). Nothing existing was edited.

**Result.** (1) is done: the program `allW` is a limit law on ALL closing rows over a one-function word (with or without index letters) in an inscribed step of two sources on a Mixed-recognized base — one syntactic class, no rank hypothesis (`allW_law`, `one_function_law`). The lemma stated in round 2 was wrong in one detail (the position of the base's head belongs in the maximum when the positions are equal; with the section instead of the level it drops out), and is replaced by the proved case analysis `idx_spec`. From (2): letters over all bases are inside `allW`; the general pointer at a closing row is a rank law and a clause (`inner_gen`, `innerW_law`). From (3): two concrete valid limit tapes of rank 0 that are not composite inputs (`jstar`, `kstar`), with a general criterion; the structural part of (3) was not finished in that sitting and is continued below (round 4).

## (1) The third head case and the recursion

[Lean, `RoadCrossRootIncIdx`] Semantics, for `G = level a F b`, `S = sectionAfter F a b` (the points of `G` above `a`), `F` normal with epsilon range:
- **`diag_pos_lt`**: `1 < g → Diag q F g = g → q < g` (a fixed point of the diagonal at a position lies strictly above the position). **`point_ge_pos`**: every point of `level a F b`, `b > 0`, is at or above `a`.
- `offset_split` (`a ≤ z`: `offset G z = offset G a + offset S z`), **`rank_via_section`**: for every `z` (also below the position) and every `δ ≥ ω`, `G (offset G z + δ) = S (offset S z + δ)`.
- `diag_index`: for `a < z` with `Diag a F z = z`: `offset S z = z + 1` if `b < z`, `= 1` if `b = z`, `= 0` if `z < b`.
- `point_le_head`, `le_sum_iff`, `spoint_same`, `spoint_lower`: a point of `S` is at or below a head of a lower function exactly when it is at or below its coefficient or the expression of its leading digit (same position, smaller coefficient: the leading digit only).

[Lean, `RoadCrossRootIncAll`] Syntax:
- `idxF up uq fuel w : Cnf`, by Codex's comparator `cmpExpr`: value at or below the position → `[]`; later stage or larger position → `[w]` if the coefficient is below `w`, else `[]`; same position and same coefficient → the sum of `w`; larger coefficient → `[w]`; smaller coefficient → the index of the leading digit; smaller position → the index of the larger of the coefficient and the leading digit.
- **`idx_spec`**: for a clean, well-formed, printable `w`, `idxF` returns a clean printable sorted sum `I` below the stages of `w` with `cnfVal I ≤ offset S (w.val) ≤ cnfVal I + 1`.
- `absorb_one`, `proper_gen`, **`all_rank`**: the closing row over a word `e` (step, index steps by source images, concatenation, repetition, closing) in the inscribed step of `p`, `q`, over ANY described base, has rank `headVal ε 0 (form p.term) (form q.term) (cnfAdd (idx) (inc e · ω))`. `all_named`.
- Program `allW`; class `AllW P`: `P = stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U))`, `lv4` defined on `p`, `q`, `recognized epsStep (stem ++ U) = true`. **`allW_law : LimitLawOn AllW allW`**, **`allW_names`** (every tape of the class is a target and is named from some fuel on).
- `liftW`, `den_lift`, **`one_function_law`**: the same for words without letters, stated for `e.den (fun _ => gStep p q)`.
- `allCode12`, `all_law12`, `limitLaw_of_rest12`.

`allW` subsumes round 2's `sameG`, `fixG`, `wordG` and round 1's `exprG` on Mixed-recognized bases (the window is no longer needed there); `exprG`/`indexG` remain the clauses for tested bases that are chain blocks but not Mixed-recognized.

## (2) Same means

- Words with index letters over bases above the step: inside `allW` (all Mixed-recognized bases).
- General interior pointers [Lean, `RoadCrossRootIncInner`]: `capN_len`, `seq_gen` (the children of `U ++ T' j ++ [nodeRow j k, nodeRow k (k+1)]` are `U ++ capN T' (n+1) j`, for any segment `T'`), **`inner_gen`** (rank `F' (α + ω^ω)` for a segment adding 1 to the index of a normal `F'`), `inner_jump` (jumping step over any epsilon base: `G (offset G z + ω^ω)`). Clause: `proper_tail`, `innerTapeG`, `innerW_rank`, **`innerW_law : LimitLawOn InnerW innerW`** (the inscribed step of two sources, closed, with a last row pointing at the closing row, over any Mixed-recognized base). `allCode13`, **`all_law13`**, `limitLaw_of_rest13`. Note: this is the pointer at the closing row over the step; the limit lane's `inner_close` tape for `epsStep` points at the step's own second row. Pointers at other rows inside a step: no rank law.
- NOT written: source-image bases `im4 s` for the epsilon-step clauses (the spare after a position-led image is available from `twinSeq`); the dominated two-function case. For the latter the limit lane's `two_jump` needs `range G' ⊆ range G`, and that inclusion is false at small points (points of `G'` at or below the other coefficient); `head_fixed` gives it only above both arguments. Missing statement: `two_jump`/`dom_sup` with the inclusion required only above the rank of the base.

## (3) First part: two concrete tapes [Lean, `RoadCrossRootIncJunk`]

- `junkRow j = ([0,j,j+1],1)`: its copy interval is empty. `junk_case` (a tape ending in such a row is a deletion case), `junk_rank` (a tape of such rows over `base` has rank 0), `junk_copies`.
- `shell_no_junk`, `covered_ne_of`, **`not_composite_of`**: a limit tape that is not pure, does not start with the stem, is not recognized, is not a root tape (some call reaches a deletion), is an isolated sum only trivially and is no ω-pointer tape over an isolated body, is not a composite input.
- **`jstar = base ++ [(0,3,4)/1, (0,4,5)/1, nodeRow 4 5]`** (5 rows): `jstar_valid`, `jstar_case` (limit), `jstar_shape` (does not start with the stem, pointer 4), `jstar_rank` (rank 0), `jstar_target`, **`jstar_outside : ¬ CompositeInput jstar`**. So the third shape of `limit_split` is not contained in Codex's sums.
- **`kstar = omegaPointer [(0,3,4)/1]`** (4 rows): `kstar_valid`, `kstar_case`, `kstar_body` (the body is not isolated; `base ++ D` has rank 0), `kstar_rank` (rank 0 = rank(base ++ D)·ω), `kstar_target`, **`kstar_outside : ¬ CompositeInput kstar`**. `omega_empty`: `omegaPointer []` is not valid, so the side condition `0 < D.length` of `times` cannot fail on a valid tape.

[computation, `shapes-check.log`, Python port, bounded as stated there]
- All six third rows other than the leaf row lead through transient calls to deletion cases.
- All 96 five-row tapes with a non-leaf third row and last row `nodeRow 4 5` are limit cases; 6 of them are isolated sums over a three-row left part (rank ω); most others have children of rank 0.
- Stability: no valid tape `base ++ D` with `D` isolated and at most 6 rows is unstable; with 7 rows there are 108 (e.g. `D = [leaf, nodeRow 0 4, nodeRow 0 5, (5,6,7)/1, (3,4,6,7,8)/2]`). Where the budgeted evaluator finished, `base ++ D` has a finite rank `a` and the children of `omegaPointer D` have ranks `2a, 4a, 8a` — except one tape with `a = 38` whose first child has rank 75. So the additive law for sums fails without stability, while the value `a·ω = ω` is unaffected at finite `a`. No unstable isolated body of infinite rank was evaluated.

## Tried and dropped (round 3)

- The round-2 statement of the lower-head lemma with the level `G`: replaced by the section `S`, where points at or below the position do not occur; `rank_via_section` carries the result back.
- Proving that `G` has no points below its position by induction on the position with a weak inequality: the successor step needs the strict form, which holds (`diag_pos_lt`) because the diagonal is strictly increasing in the coefficient.
- `rw [idxF]` with nested matches in the body produced equation lemmas with side conditions; `idxF` was rewritten with `if` and `Option.elim` only.

---

# Round 4 (22 December 2026, from 13:25 CST): the two unanalysed shapes, structurally

## (a) The third shape of `limit_split` is exactly "tapes that reach a deletion" — [Lean, `RoadCrossRootIncStem`]

- `third_row`, `three_tapes`: a valid three-row tape is `base ++ [r]` with `r` one of seven rows (the leaf row and six others).
- `six_facts` [kernel `decide`]: for the six others, `base ++ [r]` is not a successor and not a limit case, its transient child (if any) again has at least three rows and does not start with the stem, and it has no row suitable for completion.
- **`third_kept`**: a call of a valid tape with at least four rows that does not start with the stem keeps its first three rows (no completion can touch them; uses Codex's `protected_fold_prefix`, `copied_preserves`, `E_prefix`).
- **`stem_or_del`**: a valid ranked tape with at least three rows that does not start with the stem reaches a deletion case. `noDel_stem`: a valid ranked tape with no deletion in its cone starts with the stem. **`third_shape_junk`**: every target that does not start with the stem reaches a deletion and is not a root tape.

So there is NO junk-free tape in the third shape: the question "are the junk-free ones Codex's sums" has the answer "there are none". Everything in the third shape has a deletion in its cone; `jstar` is the smallest that is not a sum.

## (b) ω-pointer tapes — [Lean, `RoadCrossRootIncOmega`]; computations in `shapes2-check.log`

General, no hypothesis on the body beyond validity:
- **`omega_children`**: `0 < D.length → Valid (base ++ D) → E (omegaPointer D) (m+1) = some (base ++ copies 3 D (2^(m+1)))`. **`omega_sup`**: if the doubled bodies have ranks `f m`, then `HasRankRaw (omegaPointer D) (⨆ m, f m)`. `omega_body`: the body of a valid ω-pointer tape is valid and nonempty.
- **`omega_junk`**: a valid ranked ω-pointer tape whose body does not start with the leaf row reaches a deletion. (`kstar` is of this kind.)

So the whole question for an ω-pointer tape is the rank of `base ++ copies 3 D k` as a function of `k`. Codex's `times` settles it (`a·k`) when `base ++ D` is stable and `D` isolated. After removing junk, both side conditions can still fail:

- **Stable, deletion-free, not isolated: `mstar`.** `mrows = [leaf, (0,1,2,4,5)/2, (0,1,2,3,4,5,6)/3]`, `mbody = base ++ mrows`, `mstar = omegaPointer mrows` (7 rows). **`mbody_root : Root mbody ∧ ¬ Isolated mrows`** (valid, stable, no deletion in its cone, rank 3 — `mbody_rank`). `mstar_valid`, `mstar_case` (limit), **`mstar_times`** (`times` does not produce it; `omega_inj`). **`mstar_first`**: its first child `base ++ copies 3 mrows 2` has rank **9** and no deletion in its cone; **`mstar_second`**: the second child (4 copies) has rank **45**, no deletion. [computed] third child 765; fourth child more than 40 086 successor steps (step bound 400 000 reached). The values fit `f(2k) = f(k)·(2^k+1)`, `f(1) = 3`, all finite; if so the rank is `ω = 3·ω`. So **the sum law `a·k` is false for a deletion-free stable body with a row outside `Shell`, while `a·ω` is not contradicted** (it cannot be at finite `a`). `mstar` and its first two children are stable [evaluated `stableOK`].
- **Deletion-free, not stable, not isolated: `T1 = stem ++ [(0,1,3,4,5)/2]`** [computed]: valid, rank 4 through transient and successor calls only, no deletion, `stableOK = false`. The first child of the ω-pointer tape over it (6 rows) runs through more than 6011 transient calls, growing to 60 022 rows, with no successor, limit or deletion case (bounds: 150 s, 60 000 rows). Its rank is not determined. If that chain reaches a limit case, the ω-pointer tape has rank above `ω = 4·ω` and the law `rank·ω` is false for unstable bodies. This is the smallest undetermined instance.
- Kernel tool: `unaryRank`, **`unary_sound`** (`unaryRank n P = some k → HasRankRaw P k ∧` no deletion reachable from `P`): evaluates by `decide` any tape whose cone is one chain of successor and transient calls.

Census [computed, `u1.py`; bounds: child index < 2, 300 tapes of at most 80 rows per cone; controls passed]: of the 592 valid tapes `stem ++ R` with one or two rows `R`, 571 have a row outside `Shell`; 448 of these reach a deletion within the bound and 123 do not; of the 123, 8 have a finite rank through a chain without limit cases; 4 of the 8 are stable (`mbody` is one) and 4 are not (`T1` is one) [`stableOK` evaluated in Lean; the kernel-sound `unaryRank` returns the same eight ranks 8, 16, 4, 8, 5, 3, 4, 5 as the Python port]. The other 115 have limit cases in their cones and were not ranked.

## Normalization — not obtained

- What holds: rank is preserved by the deletion call itself (`HasRankRaw.del`, Codex's unary `back` clause already follows deletion, successor and transient calls). So a tape *ending* in junk reduces to a shorter tape by the existing program.
- What does not: a rank-preserving removal of junk rows from the *interior*, defined on all valid tapes. In `jstar` the last (limit) row points at a junk row and the rank is 0, the rank of `base`: the pointer row disappears with the junk. A removal must therefore also delete rows that refer to the removed ones, and re-index the rest; no such map was defined, and no rank theorem for one is in reach of the present lemmas (the only general fact is `third_kept`: the first three rows are frozen, so a tape with a junk third row is a tape "over a base of rank 0" with the same later rows — the comparison with the same rows over the stem was not made).
- A non-computable normal form exists (`spectrum`: every ordinal below the height is denoted by an address, i.e. is the rank of a walk endpoint), but computing it is CROSS-ROOT itself.
- Consequently no clause "normalize, then run the program" was added. The residue below is stated with junk as its own part.

## Closing statement of the lane

**The class.** `allCode13` is a limit law on `Covered13` (`all_law13`). Syntactically, `Covered13 P` holds when `P` is one of:
1. `stem ++ closeAt U (e.den … (slot U))` for a word `e` of the grammar step / index step by a source image / concatenation / repetition / closing, in the inscribed step `gStep p q` of two sources with `lv4` defined, over a base `U` with `recognized epsStep (stem ++ U) = true` (`AllW`; no rank hypothesis; this contains `SameG`, `WordG`, `FixG`);
2. the same step closed and followed by a row pointing at the closing row, over the same bases (`InnerW`);
3. words in the ε-step, and the smallest interior pointer `innerTape U`, over any base with `describe (epsStep 5) (stem ++ U)` defined, and over the reading bases `gBase p m k` of the chain (`EpsG`, `InnerG`, `EpsC`, `InnerC`);
4. the classes that go through a chain twin, whose side conditions are "the tested tapes are composite inputs" and are therefore not purely syntactic: `ExprG`, `IndexG` (round 1) and the limit lane's `ClosingG`, `SelfClosing`, `IndexClosing`, `ReaderClosing`, `TwiceClosing`, `ExprClosing`.
`limitLaw_of_rest13`: a limit law on targets outside `CompositeInput` and outside `Covered13` gives the full `LimitLaw`.

**The residue, by `limit_split`'s three shapes** (`nodel_limit_split`, `rest_split` [Lean, `RoadCrossRootIncSplit`]: a valid ranked limit tape reaches a deletion, or is deletion-free, starts with the stem and is `omegaPointer (leaf :: D)` or `stem ++ closeAt U S`):

- *Shape 3 (not starting with the stem, pointer ≥ 4).* Proved: every such target reaches a deletion and is no root tape (`third_shape_junk`); so the shape has no deletion-free member and is entirely junk; `jstar` shows it is not inside Codex's sums. Not proved: any rank law for it (ranks 0 and ω occur among five-row tapes).
- *Shape 1 (ω-pointer).* Proved: children and supremum formula for every valid body (`omega_children`, `omega_sup`); body not starting with the leaf row → junk (`omega_junk`); body stable and isolated → `a·ω` (Codex). Not proved: the rank of `base ++ copies 3 D k` for a deletion-free body that is not isolated (stable: `mstar`, sum law false, `a·ω` open) or not stable (`T1`, first child undetermined). Also not written: `times` on top of the new clauses (body named by `allCode13` rather than a composite input) — same means, needs Codex's `×ω` on names with the body's name supplied by the limit program.
- *Shape 2 (`stem ++ closeAt U S`).* Proved: the class above. Not proved, each with its missing statement: (i) words mixing two step functions — the dominated case needs `two_jump`/`dom_sup` with range inclusion only above the base's rank (`head_fixed` supplies it), the free case has no rank law; (ii) pointers at rows inside a step other than the closing row and the step's second row — no rank law; (iii) reading segments inside longer words — no rank law; (iv) ε-step clauses over source-image bases `im4 s` — same means, not written; (v) bases that are not Mixed-recognized, not described and not chain blocks — nothing; (vi) segments `S` that are not denotations of the word grammar at all — nothing, and no description of what they can be; (vii) deletion-carrying tapes of this shape — nothing.

**Judgment.** The full limit law is NOT yet a finite list of lemmas. Three parts of the residue are finite lists: shape 2 (i)–(iv) and `times` over the new clauses (five statements, each named above). Three parts are open-ended, because no description of the tapes is available, only examples: shape 2 (v)–(vi) (arbitrary bases and arbitrary segments over the stem — the classes proved are the ones a grammar was written for, and there is no theorem that a deletion-free stem tape is generated by any grammar); the deletion-free non-isolated ω-pointer bodies (`mstar`: a root tape whose doubling law is multiplicative, not additive); and junk (all of shape 3 and, by the census, most small stem tapes with a row outside `Shell`), for which there is neither a normalization nor a rank law. A statement that would turn the second and third into finite lists: "every deletion-free valid tape starting with the stem is the endpoint of a chain walk" (then root tapes are exactly the walk endpoints and the address question is the sibling lane's), together with a deletion calculus (the rank of a tape with a deletion in its cone in terms of a deletion-free tape). I did not search the repository for either and did not attempt them.

**Fraction of `limit_split` covered by a theorem with a syntactic class:** shape 3 — fully classified as junk, no rank law; shape 1 — the isolated stable bodies (Codex) plus classification of the rest; shape 2 — classes 1–3 above. No shape is closed.

## Hand-off: what a walk-based address needs (two lines; not worked on)

1. Addresses must be the walk itself (a list of child indices from a root) with `replay` as the only decoder, and every name-producing step (`atRoot`, `literal`, `transFirst`, `qiName`, `nameHead`, `nameChild`) must *construct* the walk of its answer from the walks of its inputs (the constructions are inside the proofs of `carries`, `run_move`, `spend_total`, `record_hits`, which produce reachability, not a searched code), instead of scanning path codes; `number xs` squares at every step, so no code-indexed search terminates in practice.
2. The comparison and arithmetic layer (`cmpExpr`, `cnfAdd`, `cnfMulPow`, `idxF`, `nameHead`'s digit tests) is already on expressions and needs no change; what needs a walk-valued version is the existence statements that the clauses consume (`named_ready`, `window_exists`, `digits_exist`, `Fits.emit`, and this lane's `fed_named`, `all_named`, `innerW_named`), and `mbody` shows that root tapes include tapes with rows outside `Shell`, so a walk class cannot be described by `Isolated` alone.

## Checks (rounds 3–4)

- `lake build`, one module at a time: `RoadCrossRootIncIdx` (6148 jobs), `…IncAll` (6149), `…IncJunk` (6150), `…IncInner` (6151), `…IncStem` (6152), `…IncOmega` (6153), `…IncSplit` (6154): each "Build completed successfully"; no error, no warning in the modules; no `sorry`, `native_decide` or `axiom` in the sources.
- Axiom lists: `propext`, `Classical.choice`, `Quot.sound` only (`jstar_shape` and `mstar_times`: `propext`, `Quot.sound`).
- Python (`shapes-check.log`, `shapes2-check.log`): `ulimit -v 2000000`, one process, bounds and controls as stated in the logs.
- No existing file edited, no commit, no deletion; scratch in `archive/scratch3`, `archive/scratch4`.

## Tried and dropped (round 4)

- Proving the junk dichotomy by tracking which rows a completion can touch in general: replaced by the observation that only the first three rows matter and a non-leaf third row is never suitable (`six_facts`, kernel `decide` over the seven rows).
- Evaluating the third child of `mstar` in the kernel: not attempted (3582 calls on tapes of up to 110 rows); the first two took 9 s together.
- A census-style comparison of `base ++ [r] ++ D` with `stem ++ D` to guess a normalization: not run; it would have given a guess, not a theorem.
