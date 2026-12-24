# suggested replacement in ROADMAP.md, "Open questions to the user": from START up to and including the row that begins with END
import sys
t=open("ROADMAP.md").read()
START="**Still to be asked.** The full questions"; END="| 9. Does the β-calculus on canonical Mixed tapes (A-R2313) meet requirement 5"
NEW="""**Still to be asked.** On one page, in plain words, with what follows from each answer and what waits for it: `lanes/main/agents-2026-12-23/questions-page/QUESTIONS.md`. New numbers, ordered by what waits; the old number is in brackets.

| Question | Recommended |
|---|---|
| 1 (4). Shall Astra read the paper proof of FINITE PROOF? | yes; nothing sent yet |
| 2 (3). Which blocked row goes to another model first? | 12 |
| 3 (new). Is comparison under iteration met for Mixed by the theorem on critical names (N:mixed-iteration)? | no |
| 4 (9). Does the β-calculus on Mixed tapes meet requirement 5? | no; it counts for component 10 |
| 5 (8). Does the closure of `rep S` meet decision 7? | no, not now |
| 6 (7). Does `mmp` count as a level with moving maps? | no; the condition `Own` is no longer proposed |
| 7 (1, 2). Does the side line on one measure end: no new levels, ONE MEASURE (a) closed? | yes |
| 8 (6). Does work on two measures start? | no, not now |

Dropped: 5 (a separate Lean project), because its purpose has been reached without it (`kt_cod_prv`)."""
assert t.count(START)==1 and t.count(END)==1
i=t.index(START); k=t.index(END); k=t.index("\n",k)
print("OLD",len(t[i:k]),"characters; NEW",len(NEW))
if sys.argv[1:]==["w"]: open("ROADMAP.md","w").write(t[:i]+NEW+t[k:])
