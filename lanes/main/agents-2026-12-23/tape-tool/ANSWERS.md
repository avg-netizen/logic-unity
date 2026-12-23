# What each answer of `tape.sh` means, and the theorem behind it

The function `Tool.More.answer : Request → Reply` (`RoadCrossRootToolMore`) gives every answer, and `Reply.Means` is the statement behind a reply. **`Tool.More.answer_means : ∀ q, (answer q).Means q`.** The first questions are those of
`Tool.answer`, `Tool.answer_means` in `RoadCrossRootTool`. Names are in `…RoadCrossRoot.Calc.Gen.Tool` or, for `OrdW` and `OrdA`, in `….Wide.Ask`. The ranks printed after `rank of call`, `rank of member` come from the same class questions, asked for that tape.

| printed | statement | theorem | rests on |
|---|---|---|---|
| `valid: yes` / `no` | `Valid P` / `¬ Valid P` | `answer_means`, `look_invalid` | `valid_iff_syntax` |
| `recursive class: yes` | `TreeIn P` | `look_base` | `descT_iff`, `descT_class` |
| `recursive class: no` | `¬ TreeIn P` | `look_small`, `look_outside` | `noteFor_sound`, `descT_class` |
| `rank: …` in the class | `HasRankRaw P D.rank`, `D` the description | `look_base` | `descT_sound` |
| `rank: …   (below e_0)` | `HasRankRaw P n.repr`, `n.repr < ε₀` | `look_small` | `noteFor_sound` |
| `shortest tape: …` | `canonS P = some S`; `S` is valid, in the class, has the same rank, and no tape **of the class** of this rank has fewer rows | `look_short` | `canonS_sound`, `canonS_shortest` |
| `class OrdZ: yes`, `rank: …` | `OrdZ P` and `HasRankRaw P t.val` | `wide_yes` | `askF_in`, `askF_sound`, `ordL_iff` |
| `class OrdZ: no` | `¬ OrdZ P` | `wide_no` | `askF_ordL`, `OrdZ.toL` |
| `class OrdK: yes` / `no` | `OrdK P` / `¬ OrdK P` | `inK_yes`, `inK_no` | `askB_in`, `askB_cls`, `cls_iff` |
| `class OrdP: yes`, `rank: …` | `OrdP P` and `HasRankRaw P s.val` | `inP_yes` | `clsP_iff`, `valP_sound` |
| `class OrdP: no` | `¬ OrdP P` | `inP_no` | `askB_cls`, `clsP_iff` |
| `canonical tape: …` | for a tape with a term: valid, in `OrdP`, the same rank; it is `canonP`, and `canonZ` if the tape is in `OrdZ` | `canon_spec`; in the recursive class it is the value of `canonF`: `canon_base` | `tapeZ_rank`, `canonZ_iff`, `canonP_iff` |
| `name of the rank: …` | the rank `x` exists and `denotesE epsStep i x`; asked only for tapes of `OrdK` | `name_sound`, `Named.sound` | `nameJ_sound`, `OrdK.low`; the search ends on `OrdK`: `name_halts` |
| `comparison: less / equal / greater` | both ranks exist, and `x < y` / `x = y` / `y < x` | from terms `order_lt`, `order_eq`, `order_gt`; from names `names_lt`, `names_eq`, `names_gt` | `Te.cmp_spec`; `cmpE_spec` |
| `rank of the sum`, `tape of the sum`; product, power | for two tapes with a term and ranks `x`, `y`: the tape is valid and has the rank `x + y`, `x * y`, `x ^ y` | `Op.spec` | `Te.add_spec`, `Te.mulT_spec`, `Te.opowT_spec`, `tapeZ_rank` |
| `rank of the term`, `tape of the term` | the tape is valid and its rank is the value of the term `read as` | `write_spec` | `tapeZ_rank` |
| `in OrdZ: yes` / `no; …`, `in OrdP: …` | the written tape is in the class / no tape of the class has this rank | part `Made` of the two theorems above | `tape_rankIn`; `tapeZ_iffP`, `all_iff` |
| `first covered by second: yes / no` | the value of `cov` on the rows after the stem | `answer_means`, cases `look` (the descriptions are the values of `descT`) and `cover` | `cov_eq`; `cov_rank`: yes gives `≤` |
| `class OrdW: yes`, `rank: …` | `OrdW P` and `HasRankRaw P s.val` | `Wide.Ask.inW_yes` | `valWF_eq`, `valW_sound`, `valW_in` |
| `class OrdW: no` | `¬ OrdW P` | `inW_no` | `askB_cls`, `clsW_iff` |
| `canonical tape: …` after `class OrdW: yes` | valid, in `OrdW`, the same rank; it is `canonW` | `canonW_made`, `WT.made` | `tapeT_rank`, `tapeT_in` |
| `class OrdA: yes` / `no` | `OrdA P`, and `P` has a rank below the height / `¬ OrdA P` | `inA_yes`, `inA_no` | `clsA_iff`, `OrdA.low` |
| `comparison: …` for two tapes with a term, one of them in `OrdW` only | as above | `orderW_spec` | `Te.cmp_spec` |
| `comparison: …` with `--further` | as above; from names of the two tapes or of their canonical tapes, which have the same ranks, or from `cmpJ` with the table `tabS` | `names_spec`, with `canon_spec` and `canonW_made`; `cmpJ_spec` | |
| `in OrdW: yes`, with a tape | the tape is valid, in `OrdW`, and has the rank `x + y`, `x * y`, `x ^ y`, or the value of the term `read as` | `opW_made`; `WT.made` with `Ty.nt_val` | `allq_add`, `allq_mulT`, `allq_opowT` |
| `in OrdW: no`, `tape of the term: none` | no tape of `OrdW` has this rank | `WT.made` | `att_iff` |
| `rule: 1` … `5`, `call n: …` | the clause `Raw.case P`, and `rawStep P n = some Q` | `answer_means`, case `call` | by definition |
| the texts after `rule:` about the rank | **if the tape has a rank**: every call has one; it is the same (rules 2, 5), one less (3), at most that of the tape (4); under rule 4 the rank is the supremum of the ranks of the calls, under rule 1 it is 0 | `call_rank`, `calls_of_rank` | the definition of the rank |
| `note: it was not shown that the tape has a rank; …` | no statement. Printed for `--calls` and `--sequence` when no class gives a rank: it is open whether every valid tape has one, and the lines about the rank assume it | | |
| `in the cone of a chain root: yes` / `no` | `∃ n, Reaches (family epsStep n) P`, or not | `inChain_iff` | `endpointE_iff` |
| `member n: …` | `seqT P n` for every proof that `P` has a rank; at a limit, for a `Root P`, its rank is `coneSeq P x n`; for a tape of a chain cone with the rank `u ≠ 0` it is `fs u n` | `memberF_spec` | `seqT_limit`, `seqT_fs` |
| `sequence: none; …` | if the tape has a rank: it is a successor (the tape printed has the predecessor), or 0 | `memberF_spec` | `stopT_spec` |
| `run from the counter k: j steps` | the run stops after exactly `j` steps and the counter ends at `k + j`, on every tape; for a ranked tape `j = stepsK 1 1 P k` | `runL_some`, `Stops.counter`, `runL_steps` | `run_full` |
| `run …: more than L steps` | the run has not stopped after `L` steps | `runL_none`, `runL_more` | `run_len` |
| `not decided within …` | nothing about the tape | | |

`S_n(p, q, c)` is `sectionAfter (stage F n) p q c` with `F a = ε_a`: the value of `.move n p q c` in the terms of `OrdZ` and `OrdP`, and of `.mv n p q c` in those of `OrdW`.

**Not proved in Lean:** which reply is printed with which words, reading the input text, writing tapes, ordinals and names as text, the clock, the memory limit and the exit codes (`RoadCrossRootToolMain`, `tape.sh`, and `epsIx`, `moveIx` with the functions they use in `RoadCrossRootToolTerm`).
So the lines `tape:` and `read as:` show the input as it was read. For `--write-wide` the step from the text read to the normal term is proved (`Ty.nt_val`); for `--write` it is proved except for `e_x`, `C` and `S_n(…)`.

**When the searches end.** On valid tapes with a rank the searches for the classes end (`wide_halts`, `inK_halts`, `inP_halts`, `inW_halts`, `inA_halts`), the search for a name ends on `OrdK` (`name_halts`), and that for a member on every ranked tape (`memberF_halts`). No bound on the time is computed.
