#!/usr/bin/env python3
"""Old and new page texts of integrate-gemini-5.
texts.py          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --apply  : writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
ST, EX = 'lanes/main/cross-root/STATE.md', 'lanes/main/cross-root/EXPOSITION.md'
PG, BL, S3 = 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md', 'lanes/main/stage-3/EXPOSITION.md'
N = 'N:integrate-gemini-5'
T = {}
DONE = []  # entered by the main thread
T['21'] = [
(PG, "The Lean file, filed, has single steps, not the theorem |",
     f"The Lean file, filed, has single steps, not the theorem |\n| 21, 29 | `GeminiMeasSmallClassLean` | patterns with sums and at most one moving map, along ω: every copy shrinks to a copy below it with seeds under a bound computed from the pattern (`oneMover_shrink_bounded_seeds`), and every minimal copy has such seeds. **Checked 24 December, {N}: holds as stated, without further hypotheses, filed.** It is steps 1 to 3 of our N:measure-small-class. That a program decides and lists the copies (step 4) is still by hand and quotes Presburger's theorem; exponents and multiplicities are not bounded in Lean. Two general moving maps and longer orders are not treated |"),
(PG, "\n## 3. Drafted texts that wait\n",
     f"\n**Unfinished drafts of Gemini, 24 December** (claims still CLAIMED at 17:05 and no memo; not read, not filed, listed by title and status so that somebody can take them up; {N}). All in `_Inbox/gemini/logic-unity/`:\n\n| Row | File | Aim, by its claim | State |\n|---|---|---|---|\n| 17 | `GeminiCrossRootCmpCMixed.lean` | name against term for `cmpC` (claim `1448-gemini-cross-root-cmpc-mixed`) | 146 lines, does not compile (8 errors) |\n| 19 | `GeminiCrossRootLiftOrdV4.lean` | `LiftOrd` without conditions, through `Red5` (claim `1431-gemini-cross-root-lift-ord-4`) | 2301 lines, does not compile: one error, an unsolved goal in line 2289 near the end |\n| 21 | `GeminiMeasTwoMovers.lean` | two moving maps with sums: no program decides which patterns occur (claim `1522-gemini-meas-two-movers`) | 3982 lines, does not compile: two timeouts, lines 3561 and 3882, with the usual limit |\n| 22 | `GeminiMeasFinFnCalculusComplete.lean` | one theorem for the calculi with a finite list of functions (claim `1518-gemini-stage3-finite-fn-calculus-complete`; the attempt before it, `1425`, is abandoned, with a memo) | 5267 lines, does not compile (70 errors) |\n| 12 | `GeminiRecoverStageSix.lean` | RECOVER for unrelated movers, n = 6 (claim `1515-gemini-recover-stage-six`) | 3216 lines, does not compile (103 errors) |\n\n## 3. Drafted texts that wait\n"),
(BL, "one mover along ω: decidable, by hand (N:measure-small-class, row 29). Open: two movers;",
     f"one mover along ω: decidable, by hand (N:measure-small-class, row 29), its steps 1 to 3 now in Lean by Gemini (`GeminiMeasSmallClassLean`, checked and filed, {N}). Open: two movers (a draft by Gemini lies in the inbox, not read);"),
(BL, "| no stop; with one mover, occurrence and minimal copies along ω are decidable [hand, no second reader yet]; two movers, longer orders and Lean open |",
     f"| no stop; with one mover, occurrence and minimal copies along ω are decidable [hand, second reading by Gemini; steps 1 to 3 in Lean by Gemini, {N}]; two movers open |"),
(OT, "along ω a program decides which occur, and lists the minimal copies: by hand, Presburger's theorem quoted (N:measure-small-class, our own, second reading by Gemini, compared in N:integrate-gemini-2).",
     f"along ω a program decides which occur, and lists the minimal copies: by hand, Presburger's theorem quoted (N:measure-small-class, our own, second reading by Gemini, compared in N:integrate-gemini-2); the bound for the seeds of small copies is in Lean (`oneMover_shrink_bounded_seeds`, Gemini, checked {N})."),
(RD, "with one it is decidable along ω (by hand, N:measure-small-class, second reading by Gemini)",
     f"with one it is decidable along ω (by hand, N:measure-small-class, second reading by Gemini; that every copy lies above one with seeds under a computed bound is in Lean, `oneMover_shrink_bounded_seeds`, by Gemini, second reader {N})"),
(S3, "*(by hand, Presburger's theorem quoted, N:measure-small-class; second reading by Gemini)*",
     f"*(by hand, Presburger's theorem quoted, N:measure-small-class; second reading by Gemini)*; the main part, that every copy lies above one with seeds under a computed bound, is in Lean [`oneMover_shrink_bounded_seeds`, by Gemini, second reader {N}]"),
]
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; ks = [x for x in a if x != '--apply'] or [k for k in T if k not in DONE]
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
