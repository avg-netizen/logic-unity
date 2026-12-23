def sub(f,pairs):
    s=open(f).read()
    for a,b in pairs:
        assert s.count(a)==1,(f,s.count(a),a[:80])
        s=s.replace(a,b)
    open(f,'w').write(s)
sub('tape-tool/ANSWERS.md',[
 ("| the texts after `rule:` about the rank | the call has the same rank (rules 2, 5), one less (3), at most that of the tape (4) | `call_rank` | the supremum under rule 4 is the definition of the rank |",
  "| the texts after `rule:` about the rank | **if the tape has a rank**: every call has one; it is the same (rules 2, 5), one less (3), at most that of the tape (4); under rule 4 the rank is the supremum of the ranks of the calls, under rule 1 it is 0 | `call_rank`, `calls_of_rank` | the definition of the rank |\n| `note: it was not shown that the tape has a rank; …` | no statement. Printed for `--calls` and `--sequence` when no class gives a rank: it is open whether every valid tape has one, and the lines about the rank assume it | | |"),
 ("| the rank is a successor (the tape printed has the predecessor), or 0 |","| if the tape has a rank: it is a successor (the tape printed has the predecessor), or 0 |"),
 ("| the run stops after exactly `j` steps, on every tape; for a ranked tape `j = stepsK 1 1 P k`, and the counter ends at `k + j` | `runL_some`, `runL_steps` | `run_full` |",
  "| the run stops after exactly `j` steps and the counter ends at `k + j`, on every tape; for a ranked tape `j = stepsK 1 1 P k` | `runL_some`, `Stops.counter`, `runL_steps` | `run_full` |"),
 ("| as above; from two names, or from `cmpJ` with the table `tabS` | `names_spec`; `cmpJ_spec` | |","| as above; from names of the two tapes or of their canonical tapes, which have the same ranks, or from `cmpJ` with the table `tabS` | `names_spec`, with `canon_spec` and `canonW_made`; `cmpJ_spec` | |"),
 ("**Not proved in Lean:** reading the input text,","**Not proved in Lean:** which reply is printed with which words, reading the input text,"),
])
sub('tape-tool/README.md',[
 ("Every printed answer has a theorem; the list is in [`ANSWERS.md`](ANSWERS.md).","Every answer comes from a function with a theorem; the list is in [`ANSWERS.md`](ANSWERS.md). The words around it are not proved."),
 ("needed only for rows with 6, 8, … entries. `@FILE` reads a tape from a file.","needed only for rows with 6, 8, … entries. `@FILE` reads a tape from a file. White space between two digits is an error."),
 ("the same tape has 2097170 steps from the counter 3.","the same tape has 2097170 steps from the counter 3 (theorem `run_tapWW`; the tool itself had no answer after 6 minutes)."),
 ("**Many questions**: `--batch FILE`, one in each line with its options.","**Many questions**: `--batch FILE`, one in each line with its options. In such a line a space ends a tape, so write each tape without spaces; `@FILE` needs the full path there."),
 ("- The tool never says that a tape has no rank. A `no` is about the class only; without a rank a search may never end.","- The tool never says that a tape has no rank. A `no` is about the class only; without a rank a search may never end. It is open whether every valid tape has a rank; if no class shows it, `--calls` and `--sequence` print a `note:` that the lines about the rank assume one.\n- `--cover` gives an answer only if both ranks have a term. An option that does not belong to the question, such as `--steps` without `--run`, is ignored."),
 ("| `OrdA` | all of the above, and products and powers of all their blocks |","| `OrdA` | all of the above, and products, powers and `ready` of all their blocks |"),
 ("Last runs: `../tool-4/scratch/tests.log`, `roundtrip.log`;","Last runs: `../audit-11/scratch/tests.log`, `roundtrip.log`;"),
])
sub('tape-tool/tests/cases.txt',[
 ("one-question | - |","calls-N4 | 3 | --calls 1 @N4 | ^rank: not read;;^note: it was not shown that the tape has a rank;;^rule: 4;;^call 0: ;;^exit code: 0 | n4_out; no class shows a rank, so the lines about it are conditional\nseq-N4 | 3 | --sequence 1 @N4 | ^note: it was not shown;;^in the cone of a chain root: no;;^member 0: ;;^exit code: 0 | as calls-N4\nrun-N4 | 3 | --steps 50 --run 1 @N4 | : more than 50 steps;;!^note;;^exit code: 3 | runL_none holds on every tape\ncalls-known | - | --calls 1 @newA | ^rank: not read; the tape is in OrdA only;;!^note | OrdA.low: a rank exists\nglued | - | --write-wide e_0 + 1 2 | ^cannot read the term: white space;;^exit code: 1 | 1 2 is not 12\none-question | - |"),
])
