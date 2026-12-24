import subprocess
C=[
("ROADMAP.md",
"a definition of closed sets is fixed, its representation theorem is open (N:mixed-closed, section 5 in plain words; no second reader);",
"a definition of closed sets is proposed, for all valid tapes and not yet for Mixed; its representation theorem is open, and whether its reason meets decision 7 is for the user to judge (N:mixed-closed, second reader N:audit-closed, section 5 there in plain words);"),
("ROADMAP-DETAILS.md",
"A definition of closed sets is fixed: the charts of valid tapes, with all rows that hold and all that fail as pattern (`Clo`, `closed_iff`, `cld`); whether these patterns have least copies is open (`CldLeast`; row 11 for Mixed).",
"Under total F the level of all valid tapes also fails least copies (`valid_not_least`). A definition of closed sets is proposed, for all valid tapes and not yet for Mixed: the charts of valid tapes; the pattern says of every row with at least three points and an allowed step whether it holds (`Clo`, `closed_iff`, `cld`). Other movements are not recorded: two sets can have the same pattern and differ in them. There is no least closed set around a given set. Whether these patterns have least copies is open (`CldLeast`; row 11 for Mixed)."),
("ROADMAP-DETAILS.md",
"(`dia_types`, `dia_few`, `dia_not_least`) [Lean, no hypothesis on F, no second reader; N:mixed-closed].",
"(`dia_types`, `dia_few`, `dia_not_least`) [Lean, no hypothesis on F except where named; N:mixed-closed, second reader N:audit-closed]."),
("lanes/main/mixed/EXPOSITION.md",
"6. **Few patterns of each size that describe all finite sets of points, or a representation theorem:** not examined for charts, and no theorem.",
"6. **Few patterns of each size that describe all finite sets of points, or a representation theorem:** the first way fails for charts: there are finitely many tapes of each length [`charts_few`], but no chart contains the names 0, 2 and 3 [`apart`]. For the second way there is a proposal which sets count as closed, for all valid tapes and not yet for Mixed [`Clo`, `closed_iff`], and no representation theorem."),
]
if __name__=="__main__":
    for f,a,b in C:
        t=subprocess.run(["git","show","HEAD:"+f],capture_output=True,text=True,check=True).stdout
        print(f,t.count(a),"in new:",t.count(b)); print("OLD:",a); print("NEW:",b); print()
