## (c) The three strongest claims, down to the definitions

**`canonS_shortest`** (UniqSrc). `TreeIn P'` is `∃ U, P' = stem ++ U ∧ ∃ s : Tr, s.rows = U ∧ s.desc.isSome` . So `P'` is any tape that has some described tree, not only a canonical one. Its
literal leaves are all blocks that `leafG n` reads at some budget `n` (blocks read by `describe`, and epsilon blocks read by the parser), so the class is wider than the written forms.
`length` is the number of rows, on both sides with the three rows of the stem; the number of entries is not measured.
- Not empty: `canonS P` answers exactly if `TreeIn P` (`canonS_class`), and `Q` is itself in the class with the rank of `P` (`canonS_sound`). So the minimum is attained.
- Not trivial: the class has tapes of one rank with different lengths. `shortest_sat` in `scratch/Sat.lean` gives, from `start_not_least`, `P`, `P'`, `Q` with all hypotheses and
  `Q.length < P'.length` (20 or fewer against 38 rows after the stem).
- Limit: only tapes of the class are compared, as the LOG says.

**`readD_calls`** (FastRead). `callsD U = (runT U).2.tk` and `readD U = (runT U).1`: value and counter come from the same run, so the bound is about the very program of `readD_eq`. `tk` is raised only in
`memo`, by one for each question to one of the five tables, answered from the table or not.
- Counted: questions for a tape (`readM`), a small block (`smM`), a word (`wordM`), a word with a cut (`raM`), a word with rows to a cut (`rtM`).
- Not counted: words refused before the table is asked (first row is not `stub j`); all loops over rows, stages, steps, splittings and letters; the search for steps
  (`candM`, `stepAt`, `stpF`); comparing keys, which are whole lists of rows; the look-up itself (a tree of depth 12, then a list); the literal readers `leafQ`, `smallQ` and `srcG`. The NOTE names
  the loops and `leafQ`, `smallQ`; `srcG` should be added to its list.
- Not trivial: the counter is not constant (`calls_sat`: more than 0 on the empty tape; 186 to 143906 in the logs), and the bound is for every tape. It is very crude: about 4·10^19 at 12 rows,
  where 186 and 194 calls were measured. It says "polynomial", not "small".

**`amount_iff`** (WqoAns). The hypotheses hold together with a nonempty amount: `amount_sat` in `Sat.lean`, with `g = ⟨smT, clT⟩`, the base `sd`, the step `ins1`, slot 5 and a canonical word for `cap ins1 (one ins1)`; both
sides are true there. Both sides can also be false (`step_no_eps`). `ExaR g` fixes both tests as functions: an exact `g` equals `⟨smT, descT⟩` in all values, so the freedom is only in the program.
The amount `[]` (absorbed) is covered by `amount_iff` and excluded in `marker_forced`, as the LOG says ("nonempty").

**`cl_iff`, `class_iff`** (WqoClass). The hypotheses are met by `smT`, `lfT` (`smT_iff`, `lfT_iff`), and again only by functions with these values; so `cl S B` is always `clT`, and `clT` equals `descT` in all values.
- Not circular: `cl` calls `S`, `B`, `srcG`, `rowN` and itself on shorter tapes (`Agree U.length`, `lev_agree`), not `descT`; `descT` occurs in the proof only (`clF_eq`).
- Both answers occur: `finds` for three tapes; tapes outside the class exist (`epsT_outside`, LeafOut:367: not in `OrdZ`, hence not in the class). `rejects` uses `clQ 60` and is no proof of "outside", as the module says.
- What remains hard sits in `B`: `lfT` is a literal test at the budget `rowsFuel`. The LOG says so.

## (d) The tape tool

- Every answer printed after a request is a case of `Reply.Means` (table in section g). `valid` is printed from `patternSyntax` (A2). Texts about time, depth and "not tried" say nothing about the tape and are right for the code.
- "canonical tape" is the one of `canonF`. It is not the shortest one; since `f7229bb` the README should say so and name `canonS` for that.
- **Ordinals as text, compared by hand with the definitions, not proved:** `S_n(p, q, c)` is `Expr.val` of `.move n p q c`, that is `sectionAfter (stage F n) p q (cnfVal F c)` with F a = ε_a. A digit `(some u, e)` is
  ω^(u+e); for e = 0 the tool writes `u`, right since u is an epsilon number (`expr_fixed`). `e_(…)` is `Desc.rank`. A single expression is written without `e_` (`asExpr_some`, `pureD_rank`). Terms follow `Ot.val`.
  `x*3` stands for three equal neighbours. I found no error.
- `forced` is right: `rowSyntax` allows one step for odd length and for 4 entries, two for 6, 8, … entries.
- For two tapes the first line of the output is `first`, not the tape (README: "The first line of the output is the tape as it was read").

## (e) Renamings of `eede9dd`

`scratch/renames.py`: for the 13 changed Lean files the ten renamings, applied word by word to the text before the commit, give the committed text exactly, white space included. The only new module is Main. `Ends` in LeafAsk is
unchanged, as the README says. No old name is left in a renamed module. The table in the README agrees with this.

## (f) Axioms and sources

- `scratch/Axioms3.lean` (written by `names3.py`, run with `checklib.sh` on the official build) imports the 41 modules in scope together, Main and Tool included, and 12 older ones that hold cited definitions. All their @DECL declarations were followed through all constants
  they use (@REACH constants): the only axioms reached are `propext`, `Classical.choice`, `Quot.sound`. No module declares an axiom.
- `#print axioms` for @NAMES names: nothing else either. `Sat.lean`: the same three.
- `sorry`, `native_decide`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern` do not occur in the 41 sources. All `.olean` files are newer than their sources. UniqMix and FastUse are compiled after `187459a`.
- `scratch/cited.py`: every Lean name in back quotes in the later paragraphs of the LOG, the README and the six notes is declared in the committed sources (`coreBound` in its own library; test names and notation left aside).
