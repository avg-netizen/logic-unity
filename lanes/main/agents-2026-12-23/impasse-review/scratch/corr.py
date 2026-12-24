R='/home/other/storage/projects/palace2/projects/logic-unity/'
C=[
("ROADMAP.md","State of 23 December 2026, 23:30 CST. This file","State of 24 December 2026, 01:45 CST. This file"),
("ROADMAP.md","**No level is finished.** With the copies","**No level is finished** (stage 0 is a control case without moving maps and is not counted). With the copies"),
("ROADMAP.md","a translator that runs; structural WQO;","a translator that runs; a ranked β-calculus on the canonical tapes (A-R2313; not tested against requirement 5); structural WQO;"),
("ROADMAP.md","(`lanes/main/stage-3/EXPOSITION.md`, section 3)","(`lanes/main/stage-3/EXPOSITION.md`, sections 4 and 5)"),
("ROADMAP.md","[Lean, uncommitted, definitions not audited, A-R2442–2444]","[Lean, commit `4424105`, definitions not audited, A-R2442–2444]"),
("ROADMAP.md","Blocked parts: rows 1, 7, 9, 10, 13–19.","Blocked parts: rows 1, 7, 9, 10, 13–19; for row 10 and one part of row 9 another model reports a proof, not checked by us."),
("ROADMAP.md","Chosen next step: ordinals with the points κ_i and a fixed list of sets, each with a computable rule for names. Rows 21, 22 are blocked.","No unblocked next step is known. The earlier choice, the points κ_i with a fixed list of sets, gives no relation on the points beyond order (`same_truth`, `param_iff`). Other elements of the iterates: blocked row 22; sums with moving maps: blocked row 21."),
("ROADMAP.md","Candidate A keeps its priority while it advances the programme.","Candidate A (Qi's tapes and what is built on them, `I1-PROGRAMME.md`, section 2; not stage 3) keeps its priority while it advances the programme."),
("ROADMAP.md","**Still to be asked:** whether work on two measures starts:","**Still to be asked** (as questions with one-word answers: `lanes/main/agents-2026-12-23/impasse-review/REVIEW.md`, section 5): whether ONE MEASURE (a) is closed; whether the search for new levels on one measure ends; which blocked row another model takes first; whether the closure of `rep S` meets decision 7; whether work on two measures starts:"),
("ROADMAP.md","so the wording of decision 7 calls it finished;","so it meets requirement 6; requirements 4 and 5 are separate, and nothing is claimed about them for `blk`;"),
("ROADMAP.md","(`lanes/main/agents-2026-12-23/weak-base/NOTE.md`); whether Astra","(`lanes/main/agents-2026-12-23/weak-base/NOTE.md`; less urgent since N:finite-models builds the base without it); whether Astra"),
("ROADMAP-DETAILS.md","Through A-R2439 the notes are committed; A-R2440–2458 (WITNESSES, CLOSURE on E) are uncommitted, not audited, and quoted as such.","Through A-R2459 the notes are committed; A-R2440–2459 (WITNESSES, CLOSURE on E; commits `4424105`, `f3712a3`) are not audited, and quoted as such."),
("ROADMAP-DETAILS.md","[Lean, uncommitted work of the Codex main thread, A-R2442–2444;","[Lean, work of the Codex main thread, commit `4424105`, A-R2442–2444;"),
("ROADMAP-DETAILS.md","A-R2440–2457 uncommitted, not audited;","A-R2440–2457 committed in `4424105`, not audited;"),
("ROADMAP-DETAILS.md","Uncommitted, 23 December: A-R2458 and","Committed 23 December (`f3712a3`): A-R2458, A-R2459 and"),
("ROADMAP-DETAILS.md","Chosen next step, not forced by these theorems: ordinals","Earlier choice of a next step, not forced by these theorems, and without effect on the points alone (`same_truth`, `param_iff`): ordinals"),
("ROADMAP-DETAILS.md","`lanes/main/stage-3/EXPOSITION.md`, section 9","`lanes/main/stage-3/EXPOSITION.md`, sections 4 and 5"),
("I1-PROGRAMME.md","no formalism built here yet.","no formalism built here yet. For one normal measure (23–24 December): calculi on the points of its iterates; they do not see the measure (`ROADMAP.md`, stage 3)."),
]
if __name__=="__main__":
    for f,o,n in C: print(f, open(R+f).read().count(o), n.count('|')-o.count('|'))
