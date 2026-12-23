## (c) The definitions behind the strongest claims

`Sat4.lean` is `scratch/Sat4.lean`; it compiles against the official build, with the three allowed axioms.

**`ordZ_ranks`** (OpsTape). `Ix` is a description `D` with `D.Ok`. A term of `Te Ix` is a sum of ω^e and `D.rank`; `Nz` is the normal form (exponents do not increase), `vl` the value.
`Dig x`: `x < powerLimit` (= ε_(ω^ω)), or `x = D.rank + n` with `D.Ok`, `Att D`, `n` a natural number. `InZ t`: every exponent has `Dig`; for a letter `D` this is `Att D` (`dig_rank`).
- Not circular: `InZ` and `Dig` do not mention tapes or `OrdZ`. `Att` is a condition on the description itself (UniqTree:56: `f < ω^ω` or `f` a limit for `.low f`, a condition on the word for `.idx`), and `inzB` computes it.
- Not trivial: some ranks of valid tapes are in the set and some are not (`ranks_both` in Sat4, from `square_leaves`).
- The LOG sentence is right. "Every exponent" includes the exponent `D.rank` of a letter `D`, since ω^(D.rank) = D.rank.

**`canonZ_iff`** (OpsCanon). `canonZ P p` does **not** depend on the proof: `canonZ P p = canonZ P p'` holds by `rfl` (`canon_proof` in Sat4), because `OrdZ P` is a proposition. The proof is used only to show that the search
`readF` ends. So `canonZ` is a function on the tapes of the class, and "exactly if the ranks are equal" is about tapes. The dependence on `P` is only through the rank, by `canonZ_iff` itself.

**`mulZ_iff`, `square_out`** (OpsArith). `RankIn z` is `∃ R, OrdZ R ∧ HasRankRaw R z`. The direction "product tape in `OrdZ`, so the rank occurs" is immediate from `mulZ_rank`; the other one has content: if any tape of `OrdZ` has the rank,
the written one lies in `OrdZ`. The second part (`inzB` of the product term) makes it decidable.
- Both sides occur: `mul_rank_low` gives products inside; `square_out` says that for a rank `x ≥ powerLimit` of `OrdZ` the rank x·x does not occur. This is about the rank, so no tape at all of `OrdZ` has it, not only not the written one.
  `square_leaves` has an instance: the tape is valid, has the rank x·x, and is not in `OrdZ`.

**`half_nat`, `short_outside`** (UniqHalf).
- The shorter tape: `half_nat` gives, for `m > 0`, a `P` with `Valid P`, `Stable P`, `HasRankRaw P (ε_(2m))`, `stem` as a prefix and `P.length = 2m+7`. All four are in the statement. The second part is an equation for the length of
  `stem ++ tapeS (.low 2m)`, `4m+6`. For `m = 1` this is 9 against 10.
- "Outside": `short_outside` proves `¬ Reaches (family T n) P` for every `T` with `Jumps T F` and every `n`, that is, **outside every chain cone only**. No theorem of the two modules says `¬ TreeIn P`.
- It is true and short: `short_not_class` in Sat4 (`canonS_shortest`, applied to `stem ++ tapeS (.low f)`, which is its own value of `canonS`), with `half_not_class` for the tapes of `half_nat` and `seed_not_class` for the seed. See A6.
- Whether these tapes lie in `OrdZ` or `OrdK` is not stated, and I did not check it.
- `family_least`, `family_eps` are lower bounds; `least_reached` in Sat4 shows that the bound of `family_least` is reached in the cone (A5).

**`treeOf_calls`** (WqoMkt). The number is the second part of `tabOf smM0 lfM0 U`, the table that `treeOf U` uses (`treeQt`). `fill` raises it by one when a tape is not yet in the table.
- Counted: levels, that is, tapes read. By the definition of `lev` each has one call of `lfM0` [hand].
- Not counted: look-ups that find an answer; the small-block test `smM0`, in `asks` and inside a level; the computation of `nfT`, `asks`, `rowN`; `srcG`; the work inside `lfM0`; the whole second stage, which builds the tree and calls the literal
  test again in each node. `treeOf_cnt` bounds the nodes of the result, without marked letters and steps of closing rows; that the builder makes one call for each counted node is [hand].

**`totalE_calls`** (FastAll). `totalE U = tk + Σ leafCost`, the sum over the entries of the table of tapes and of the table of blocks after the run of `readD' U` (`runE`). `leafCost X` is the counter of `expoP X` plus 1.
- Counted: the questions to the five tables, as in `readD_calls`; in a leaf the calls of `expo` with its table, and those inside a path leaf (`pathF`) for the second `expo` on digit blocks.
- It is computed after the run, not by it. That the run reads a leaf once for each entry is [hand]; I read `memo`, `smM`, `readM` and agree. It can count too much: `leafE` does not call `expo` where `describe` answers.
- Not counted: `describe`, `srcG`, `pureAlt`; the steps of `navQ` and `dloop`, for which only an exponential bound is known; `rootG`, `famF`; all loops over rows, slots, letters and cuts; comparing keys. The LOG says that polynomial time is not proved.

## (d) The corrections of the third audit

| # | where now | state |
|---|---|---|
| A1 | LOG 01:54 (25 theorems and two statements); Main states the searches (`ordZ_search_ends`, `_yes`, `_no`, `ordK_search_ends`, `_right`); header "every proof only applies the theorems named in it, in most cases one"; README | in place, right |
| A2 | `ToolMain`: `valid` is a request to `Tool.answer` | in place, right |
| A3 | tool README and `usage`; a covering question without an answer now gives 3 | the reported case is repaired; a second case remains (A1 above) |
| A4 | NOTE of fast-reader (`a185a21`): factors 1.9, 2.6 and 3.6 | in place, right |
| A5 | Main, heading of section 3; docstring of `nameP_compared` | in place, right |
| A6 | Main, header; `cross-root/README.md`, section "The joint class" | in place, right (compared with the constructors of `OrdZ`, TreeOrd:139) |
| A7 | LOG 02:39: "canonical word `C` with `C.Ok j`" | in place, right |
| A8 | `deepen` in `ToolMain`: "at every larger depth" | in place, right |
| A9 | tool README: section "The classes"; `¬ OrdZ P` | in place, right |
| A10 | `covering` in `ToolMain` | in place, right |
| A11 | tool README and `cases.txt` name `sum_is`, `sum_between` as sources of the expected answer only | in place, right |
| S1 to S3, S5 to S7 | LOG 01:49, 01:50, 02:35; NOTE of shortest-tape; README rows and table of names | in place, right |
| S4 | the time without a common import (`f7229bb` to `187459a`) is not mentioned in LOG 01:54 | the sentence is true again; nothing needed |

## (e) The tape tool

- Every answer printed after a request is a case of `Reply.Means` (table in section g). The lines `tape:`, "not decided", "answered for two tapes …" say nothing about the rank and are right for the code.
- `name` answers only for tapes of `OrdK` in `Reply.Means`; the front end asks it only after a term was found or `OrdK` was answered yes, so `Named` holds.
- `scratch/Reach.log` of the tool follows the values of definitions, but the bodies of `partial` definitions (`deepen`, `termS`, `exprS`, `readTape`, `readRow`, `opts`) are kept elsewhere and were missed. `scratch/Reach4.lean` follows them too:
  3866 constants in place of 3515, and the same answer: `descT`, `treeT`, `treeF`, `canonF`, `canonS`, `cov`, `askF`, `leafK` are not reached.
- The functions that write tapes and ordinals are those of `61623da`, which I compared by hand in the third audit; the only new one is `nameS` (number of the chain, then the calls and cuts). Not proved, as the README says. The phrase "every printed answer has a theorem" in
  `cross-root/README.md` is meant without the text of ordinals.
- The run table of the README agrees with `tests.log` in all 32 cases, and its last column with the log of `61623da`. I ran the tool once (A1).

## (f) Axioms, sources, names

- `scratch/Axioms4.lean` (written by `names4.py`, run with `checklib.sh` on the official build) imports the 16 new or changed modules, UniqMix, FastUse and six older ones with cited definitions together. All their @DECL declarations were followed through all constants they
  use (@REACH constants): the only axioms reached are `propext`, `Classical.choice`, `Quot.sound`. No module declares an axiom. `#print axioms` for @NAMES names: nothing else. `Sat4.lean`: the same three.
- `sorry`, `native_decide`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern` do not occur in the 18 sources (`scratch/sources.log`; the hits there are the words "partial order" in a docstring of Main and six `partial def` in ToolMain, which has no
  theorems). The sources in the working tree are those of the commits, and all `.olean` files are newer.
- `187459a`: `scratch/renames4.py` applies `LowR` to `ScrLow` in UniqMix and `cmpR`, `cmpR_eq` to `cmpFast`, `cmpFast_eq` in FastUse, word by word, to the old text and gets the committed text exactly, white space included.
- `scratch/cited4.py`: every Lean name in back quotes in the new paragraphs, the README, the six texts and the three modules is declared in the committed sources, except the names that the texts themselves call old (`cmpR_eq`, `ordZ_decided`, `ordK_decided`), `coreBound`,
  which is declared in its own library, and words that are no names.

