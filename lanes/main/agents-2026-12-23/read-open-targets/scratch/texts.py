# old/new texts for OPEN-TARGETS.md: each old text must occur exactly once; prints the table and the net change in length. Writes nothing to the page.
P='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/OPEN-TARGETS.md'
T=[
("Line 81, CLOSURE on I, part 3",
"in one subcase the first failure is through a negated fact only",
"in the subcase that the next positive stage of every z < S is below S, the first failure is through a negated fact only"),
("Line 75, before the table of CLOSURE on I",
"not always their negations, and fixes the points of F below S.",
"not always their negations, and fixes the points of F below S. The *next positive stage* of z is the least d ≥ z such that every F has such a map into the points below d that fixes the points of F below z."),
("Line 79",
"and S reached in finitely many positive stages",
"and S reached from some point below it in finitely many positive stages"),
("Line 83",
"S = K needs a failure excluded in all three. No failure is known to occur.",
"S = K needs a failure excluded in all three; part 2 must not occur at all. No failure is known to occur. None of the three comes first."),
("Line 103, CLOSURE on E: the logic of the last sentence",
"S_E = C_E needs all three excluded.",
"To prove S_E = C_E it is enough to exclude all three in the setting of `left_three`; case 1 taken alone does occur, under a normal measure (`strict_pin_occurs`, N:check-closure-e)."),
("Line 103, walls",
"*walls*, points past which certain rows can be moved freely, come",
"*walls*, points p such that no row with a roof above p moves an entry at or below p (and one more condition), come"),
("Line 95, CLOSURE on E",
"there is a certain cut u, everything before it is dealt with,",
"there is a certain point u, everything from an earlier point up to it is dealt with,"),
("Line 160, RECOVER",
"the patterns can differ already at one point (`separation`)",
"the patterns can differ already at one point, under total F (`separation`)"),
("Line 156",
"| one arbitrary point | the same",
"| one arbitrary point, which may be another one for each mover | the same"),
("Line 48, WITNESSES",
"If the old chart is minimal, is the new one? For every valid tape and every suitable row with a request. Lean: `DyadicTests.Universal H`, where H is total F.",
"If F is total and the old chart is minimal, is the new one, for every valid tape and every suitable row (one to which the completion applies) with a request? Lean: `DyadicTests.Universal H`."),
("Line 50",
"For *least* charts this cannot happen (",
"For *least* charts this cannot happen, also under total F ("),
("Line 52",
"has parameters q, d (powers of two) and n. A",
"has parameters q, d (powers of two) and n, with 2d ≤ n and n + 1 < q; all rows on it assume total F. A"),
("Line 52, end",
"\"Comparison\": every bad reply is beaten by a good one.",
"\"Comparison\": certain numbers have a *height* and are good or bad; for every bad one there is a good one that is higher, up to a fixed bound, or smaller at the same height."),
("Line 56",
"| all other tapes | everything open |",
"| tapes outside the two families | everything open |"),
("Line 59",
"| raised, n = 4d, the triple exists | **first open case of this family**: the comparison at one height (",
"| raised, n = 4d, the triple exists (for d ≥ 4 no result found that decides whether it does) | **first open case of this family**: the comparison at one height ("),
("Line 13, letters",
"it is not proved here without it.",
"it is not proved here without it. Letters with a second use: (F) is the question of section 2; F in sections 3 and 4 is a finite set; H inside a Lean name is a proof of total F."),
("Line 6, names",
"the full ones are in `agents-2026-12-23/open-targets/scratch/Names.log`.",
"the full ones are in `agents-2026-12-23/open-targets/scratch/Names.log`, except `left_over`, `left_three` and `strict_pin_occurs`, which are in the scratch files of the notes named with them, not in the library."),
("Line 111, CROSS-ROOT",
"and of a larger class `OrdA` (`NamesA`):",
"and of a larger class `OrdA` (`NamesA`), both defined by closure under fixed operations on tapes:"),
("Line 193, Track A",
"where κ₄ ≥ 256",
"where κ₄ is the first number that u₄ moves; κ₄ ≥ 256"),
("Line 93",
"(N:closure-e-transfer).",
"(N:closure-e-transfer, no second reader yet)."),
("Line 38, RANK",
"open for every n; lower bounds only",
"open for every n; only lower bounds, unless one adds a hypothesis"),
]
def run():
    s=open(P).read(); a=len(s.split()); out=[]
    for w,o,n in T:
        assert s.count(o)==1,(w,s.count(o))
        out.append((w,o,n))
    for w,o,n in T:
        assert s.count(o)==1,(w,'after earlier edits'); s=s.replace(o,n)
    i=s.index('## Pages that say the same')
    print('words before',a,'after the texts',len(s.split()),'without the last section',len(s[:i].split()))
    return out
MUST=['Line 75','Line 103','Line 81','Line 83','Line 79','Line 160','Line 156','Line 48','Line 50','Line 52','Line 56']
def md():
    out=run()
    for head,sel in (('### A. Wrong, or without its hypothesis',True),('### B. For the reader',False)):
        print(head+'\n')
        k=0
        for w,o,n in out:
            if any(w.startswith(m) and (len(w)==len(m) or not w[len(m)].isdigit()) for m in MUST)==sel:
                k+=1; print(f'{k}. **{w}**\n   Old: {o}\n   New: {n}\n')
if __name__=='__main__': md()
