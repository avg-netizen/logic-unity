"""The corrections of the fifth audit: exact replacements, each text exactly once; LOG.md under the lock of roadmap.py."""
import fcntl
L='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/'
A=L+'agents-2026-12-23/'
def fix(f,l):
    with open('/home/other/.cache/logic-unity-commit.lock','w') as k:
        fcntl.flock(k,fcntl.LOCK_EX)
        s=open(f).read()
        for a,b in l:
            assert s.count(a)==1,(f,s.count(a),a)
        for a,b in l: s=s.replace(a,b)
        open(f,'w').write(s)
    print(f[len(L):],len(l))
fix(L+'cross-root/LOG.md',[
# U1
('closed under sum and power (`rankP_least`). Comparison `cmpP_spec`;','closed under sum and power (`rankP_is_least` in `RoadCrossRootOpsFacts`, from `rankP_least`, `RankP.add`, `RankP.pow`, `rankP_eps`). Comparison `cmpP_spec`;'),
# U2 and overtaken
('Not known: whether `OrdP` has a rank that `OrdK` has not (the separating tape has the rank of the seed [computation]); whether `JointInput WideZ` contains `OrdP`.',
 'The separating tape in `OrdP` has the rank C = `coreBound`, like `stem ++ factorRows` (`mixP_rank` in `RoadCrossRootOpsFacts`). Not known at that time: whether `OrdP` has a rank that `OrdK` has not (it has none: `ordK_ranks`, `RoadCrossRootOpsCone`). Not known: whether `JointInput WideZ` contains `OrdP`.'),
# U3
('and with the calls inside these tests at most `216*(rows+3)^10` (`litAll_calls`);','and with the calls inside these tests at most `216*(rows+3)^10` (`litAll_calls`: a sum over the entries of the two final tables; that each entry is computed once is read off the program);'),
# U5
('and the amount program visits every part of a word once for each base (`Co.ev_eq`), with equal results for all tests.','and the amount program builds one record for every part of a word and each base (read off the program), with equal results for all tests (`Co.ev_eq`).'),
# overtaken
('loops and look-ups are not counted, and two walks inside a literal test have no known polynomial bound.','loops and look-ups are not counted, and two walks inside a literal test had no known polynomial bound at that time (since then `navC_steps`, `dloopC_steps`, `RoadCrossRootFastWalk`).'),
# U4
('with at most `600*(rows+3)^13` calls, those inside the leaf readings included (`expY_calls`; calls, not time).','its own calls together with the calls of the literal tests in one leaf reading for each entry of the final table are at most `600*(rows+3)^13` (`expY_calls`; calls, not time).'),
# W4
('each time with the answer whether the written tape lies in `OrdZ` or `OrdP`.','the last two with the answer whether the written tape lies in `OrdZ`, and if not, whether it lies in `OrdP`.'),
# overtaken
('Open: `rowE` is declared in `WqoEv` and in `SameRank`, so Main and `SameRank`/`SameLex` cannot be imported together.','Open at that time: `rowE` was declared in `WqoEv` and in `SameRank`, so Main and `SameRank`, `SameLex`, `SameTwo`, `SameShort` could not be imported together (since then renamed to `rowOrd` in these four).'),
('Not covered: whether the short tapes lie in `OrdZ` or `OrdK`; least length among all valid tapes.','Not covered: least length among all valid tapes. Whether such tapes lie in `OrdZ` was open at that time; `RoadCrossRootUniqBack` gives tapes of rank `ε_n` in `OrdZ`, shorter than every tape of the class (`eps_joint`), and `RankWidth.seed` is in `OrdZ` (`seed_joint`).'),
# my own paragraph
('for the covering it needs `look_base` too. New small facts [Lean, `audit-5/scratch/Facts5.lean`, not in the library]:','for the covering it needed `look_base` too. New small facts [Lean, now in `RoadCrossRootOpsFacts`]:'),
('The corrections are listed in the note and not yet made.','The corrections are listed in the note; they are made (paragraph on the corrections below).'),
])
fix(L+'cross-root/README.md',[
("not the tool, `OpsEx`, and `Ops{Block,Class,Closed,Place}` (`OrdP`).","not the tool, `UniqBack`, `Fast{Shape,Shift,Tape,Move,Cone,Walk}`, `OpsEx`, and the modules on `OrdP` and `OrdC`, `Ops{Block,Class,Closed,Place,Tab,Facts,Cone,Unique,Names,Meet,New}`."),
("not inside the cones of the chains, for ranks `ε_f`, `f < ω^ω`. | `shorter_outside` |","not inside the cones of the chains, for ranks `ε_f`, `f < ω^ω`. `UniqBack` (`eps_joint`, `joint_gap`): `OrdZ` has shorter tapes for every rank `ε_n`, `n ≥ 1`, and for `ε₀` (`seed_joint`), and the difference has no bound. | `shorter_outside` |"),
("the quickest so far, with bounds on its literal tests (`tbsOf_calls`, `litAll_calls`).","the quickest so far [computation: on the tapes of `agents-2026-12-23/tool-3/scratch/probe1.log`, `probe2.log`], with bounds on its literal tests (`tbsOf_calls`, `litAll_calls`)."),
("All bounds are on calls, not on time. | `reader_same`","`FastWalk` (`readW`, `totalW_calls`) also counts the steps of the two walks inside a literal test, over `FastShape`, `FastShift`, `FastTape`, `FastMove`, `FastCone`. All bounds are on calls and steps, not on time. | `reader_same`"),
("Neither of `OrdP`, `OrdK` contains the other: `OpsPlace` (`ordP_ordK`). | |","Neither of `OrdP`, `OrdK` contains the other: `OpsPlace` (`ordP_ordK`). Its ranks: `ordP_ranks`, and as a least set `rankP_is_least` in `OpsFacts`. The block reader with a table: `OpsTab` (`expY_eq`, `expY_calls`). | |\n| Is there one class for `OrdP` and `OrdK`? | `OrdC` in `OpsCone`; decided on valid ranked tapes (`decOrdC`). Its ranks, and those of `OrdK`, are the ordinals below the height (`ordC_ranks`, `ordK_ranks`). It is larger than the union: `OpsNew` (`newT_spec`). Names relative to a table of epsilon numbers: `OpsNames` (`nameCl_sound`); a comparison with its exact domain: `OpsMeet` (`cmpC_iff`). | |\n| Is there one canonical name for each ordinal below the height, and one canonical tape for each rank of `OrdK`? | `OpsUnique` (`canon_all`, `canonK_iff`) | |"),
])
fix(A+'product-class/NOTE.md',[
("**`rankP_least`**: the ranks are the least set with 0, ω and the attained epsilon numbers closed under sum and power.","**`rankP_least`**: every set with 0, ω and the attained epsilon numbers that is closed under sum and power contains the ranks. That the ranks are\n  such a set, so the least one: `rankP_is_least` in `RoadCrossRootOpsFacts` (added after the fifth audit)."),
("the seed [computation, `scratch/R8.lean`], which `OrdZ` and `OrdK` have too. **Not known**: whether `OrdP` has a rank that `OrdK` has not.","the block `factorRows`, C = `coreBound` (`mixP_rank` in `RoadCrossRootOpsFacts`; first seen in `scratch/R8.lean`), which `OrdZ` and `OrdK` have too. Whether `OrdP` has a rank that `OrdK` has\n  not was open here; it has none (`ordK_ranks` in `RoadCrossRootOpsCone`)."),
("A class containing both `OrdP` and `OrdK`.","A class containing both `OrdP` and `OrdK` (since then `OrdC`, `RoadCrossRootOpsCone`)."),
])
fix(A+'product-table/NOTE.md',[
("9 ms on 20 rows of (seed^2)^(seed^2).","9 ms on 20 rows of (seed^2)^(seed^seed) (`M3.lean` has a wrong label for it)."),
("calls of the reader and calls inside all leaf readings\n","calls of the reader, and the calls of the literal tests in one leaf reading for each entry of the final table\n"),
])
fix(A+'tree-bound/NOTE.md',[
("the readings of letters and closings with one such table for each letter.","the readings of letters and closings, with one such table in each reading."),
("one visit of every part of `C`. **`Co.ev_eq`**","one record for every part of `C` (read off the program; the functions in a record can be applied more than once). **`Co.ev_eq`**"),
("two walks there have no polynomial bound known).","two walks there had no polynomial bound known at that time; since then `navC_steps`, `dloopC_steps` in `RoadCrossRootFastWalk`)."),
])
fix(A+'exposition/NOTE.md',[
("No Lean statement for the new observation.","No Lean statement here for the new observation (since then `seed_joint`, `eps_joint` in `RoadCrossRootUniqBack`)."),
])
fix(A+'tool-3/NOTE.md',[
("The tapes that are only in `OrdP` have no name, so they are not compared with those only in `OrdK`.","The tool computes no name for a tape that is only in `OrdP`, so it is not compared with one only in `OrdK`."),
("A6, A11 in Main.","A6 in Main. A11 (docstring at OpsArith:277) was corrected after the fifth audit."),
("Main has `WqoEv`, so `SameRank` and `SameLex` cannot be imported together with it (tried: \"environment already contains\") until one `rowE` is renamed. Both modules\n  belong to other agents, so nothing was changed.","Main has `WqoEv`, so `SameRank`, `SameLex`, `SameTwo`, `SameShort` could not be imported together with it (tried: \"environment already contains\").\n  Since 6dccdb5 the name in these four is `rowOrd`."),
])
fix(A+'tape-tool/README.md',[
("""- 0: a rank, a name, a comparison or a written tape was printed. A class question before it can still be undecided; its line says so.
- 1: a tape is not valid, or the input is not readable.
""","""- 0: the question has its answer: a rank or a name for one tape, a comparison or a written tape for two, a written tape for `--write`. A class question before it can still be
  undecided; its line says so.
- 1: a tape is not valid, whatever is asked, or the input is not readable.
"""),
("- 3: something was not decided within the limits and no rank, name, comparison or written tape was printed, or a covering question was not decided,","- 3: something was not decided within the limits and that answer is missing (for two tapes the rank of one of them can be there), or a covering question was not decided,"),
("Without `--limit` a question runs until it is answered or you stop the program with Ctrl-C.","Without `--limit` a question runs until it is answered, passes the memory (6 GB if `--memory` is not given), or you stop the program with Ctrl-C."),
("| the value of `cov` on the rows after the stem | `answer_means`, case `cover` |","| the value of `cov` on the rows after the stem | `answer_means`, cases `look` (the descriptions are the values of `descT`) and `cover` |"),
("| `nameJ_sound`, `OrdK.low` |","| `nameJ_sound`, `OrdK.low`; the search ends on `OrdK`: `name_halts` |"),
("A tape that is only in `OrdP` has no name, so it is not compared","The tool computes no name for a tape that is only in `OrdP` (its rank has one: `mixP_named` for `mixP`), so it is not compared"),
("`epsIx`, `moveIx`, `mkIx`, `cnfT` in `RoadCrossRootToolTerm`).","`epsIx`, `moveIx` with the functions they use, `noteT`, `nfNote`, `digT`, `cnfT`, `exprT`, in `RoadCrossRootToolTerm`)."),
("`e_x` and `S_n(…)` themselves are accepted only\nin the normal form in which the tool prints them; otherwise the answer is `cannot read the term`.","The arguments of `e_x` and\n`S_n(…)` are brought to normal form first: `e_(1 + w)` is read as `e_w`. Then `e_x` is accepted if `x` is below ε₀ or the index of a well-formed description (first summand at least `C`, no finite\nsummand), and `S_n(p, q, c)` if `p` and `q` are single expressions (`C` or `S_…`) and the whole is a well-formed expression; otherwise the answer is `cannot read the term`. The line `read as:` shows the term that was taken."),
("(`wide_halts`, `inK_halts`, `inP_halts`), without a computed bound.","(`wide_halts`, `inK_halts`, `inP_halts`), without a computed bound. The search for a name ends on every tape of `OrdK`\n  (`name_halts` in `RoadCrossRootOpsFacts`)."),
("recursive class, shortest tape, `OrdZ`,","recursive class (with the shortest tape), `OrdZ`,"),
("`RoadCrossRootToolMain` (front end, no theorems).","`RoadCrossRootToolMain` (front end, no theorems); `RoadCrossRootOpsFacts` has `name_halts`."),
])
