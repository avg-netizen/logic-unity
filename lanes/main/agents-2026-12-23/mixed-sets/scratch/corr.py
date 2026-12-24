"""Suggested texts of mixed-sets; prints how often each old text occurs in the committed file. Changes nothing."""
import subprocess
C=[
("ROADMAP.md",
"its representation theorem is open, and whether its reason meets decision 7 is for the user to judge (N:mixed-closed, second reader N:audit-closed, section 5 there in plain words);",
"its representation theorem is open, and whether its reason meets decision 7 is for the user to judge (N:mixed-closed, second reader N:audit-closed, section 5 there in plain words); for Mixed we have no such definition: a chart does not show its tape, not even its rank (N:mixed-sets, no second reader);"),
("ROADMAP-DETAILS.md",
"(`dia_types`, `dia_few`, `dia_not_least`) [Lean, no hypothesis on F except where named; N:mixed-closed, second reader N:audit-closed].",
"(`dia_types`, `dia_few`, `dia_not_least`) [Lean, no hypothesis on F except where named; N:mixed-closed, second reader N:audit-closed]. Which closed sets are charts of Mixed tapes depends only on the rows that hold (`mixedSet_same`), and a program decides it by trying all tables (`mixedSetB_iff`); a description on points with a reason of its own is not known. A chart does not show its tape: each chart of a Mixed tape is a chart of a valid tape that is not Mixed (`outside`), and there are two Mixed tapes with 47 rows and different ranks such that each chart of the first is a chart of the second (`fit_sub`, `fit_rank`). Under total F such charts exist (`fit_chart`), and no property of the beginnings of a list describes the charts of Mixed tapes (`no_local`), as one does for the closed sets (`clo_local`) [Lean, no hypothesis on F except where named, no second reader; N:mixed-sets]."),
("lanes/main/mixed/EXPOSITION.md",
"For the second way there is a proposal which sets count as closed, for all valid tapes and not yet for Mixed [`Clo`, `closed_iff`], and no representation theorem.",
"For the second way there is a proposal which sets count as closed, for all valid tapes and not yet for Mixed [`Clo`, `closed_iff`], and no representation theorem. For Mixed a description of the charts on points, with a reason of its own, is not known (section 4, last item)."),
("lanes/main/mixed/EXPOSITION.md",
"That tape is not Mixed [`counter_not_mixed`].",
"That tape is not Mixed [`counter_not_mixed`].\n- **A chart does not show its tape.** Each chart of a Mixed tape is also a chart of a valid tape that is not Mixed: the fifth row `(3,4,5,6)` can be replaced by `(0,1,2,4,5,6)/3` [`outside`]. The terms *move s s (s) 012* and *move s s (s) 011*, with s the seed, have tapes with 47 rows that differ in the last row only, `(0,1,2,46,47,48)/3` and `(0,1,2,25,47,48)/3`. The first has the larger rank, and each of its charts is a chart of the second [`fit_rank`, `fit_sub`]. The reason: a row (0,1,2,e,n,n+1)/3 that names an earlier row (0,1,2,c,e,e+1)/3 may as well name c [`link_tape`]. If T holds, such charts exist [`fit_chart`]. *(Lean: `agents-2026-12-23/mixed-sets`; no second reader.)*"),
]
if __name__=="__main__":
    for f,a,b in C:
        t=subprocess.run(["git","show","HEAD:"+f],capture_output=True,text=True,check=True).stdout
        print(f,t.count(a),"in new:",t.count(b)); print("OLD:",a); print("NEW:",b); print()
