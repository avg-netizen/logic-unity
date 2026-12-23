"""Corrections of the sixth audit. Each old text occurs exactly once. `python3 fix6.py apply` edits; `python3 fix6.py list` prints the list for NOTE.md."""
import sys,fcntl,glob
R='/home/other/storage/projects/palace2/'; L=R+'projects/logic-unity/lanes/main/'; A=L+'agents-2026-12-23/'; C=R+'_Inbox/gemini/logic-unity/claims/'
LOG=L+'cross-root/LOG.md'; G=L+'cross-root/README.md'; WL=A+'wider-letters/NOTE.md'; CC=A+'common-class/NOTE.md'; NA=A+'name-arith/NOTE.md'; PR=A+'plain-rank/NOTE.md'
WC=glob.glob(C+'*-claude-opus56-wider-letters.md')[0]
F=[
('W1',LOG,"a described tree of rank `ρ` with `ε_ρ ≠ ρ` as a letter already gives the new `ε_(ω^(ρ+1))`, `letter_new`","a described tree with an attained description `idx c` of rank `ρ`, `ε_ρ ≠ ρ`, as a letter already gives the new `ε_(ω^(ρ+1))`, `letter_new`; trees with a description `low f` are no letters here"),
('W2',WL,"a tape of 9 rows. No letter","a block of 9 rows, so a tape of 12 with the stem. No letter"),
('W2',WL,"(18 and 23 rows) and of the 9-row tape","(blocks of 18 and 23 rows, without the stem) and of the block of 9 rows"),
('W3',WL,"that is larger than the base (`Ww.hit`)","that has epsilon rank and is not smaller than the base (`Ww.hit`)"),
('U1',LOG,"**Letters of any rank give new epsilon ranks; the wider class is described exactly,","**Blocks of `BlkM` as letters give epsilon ranks outside the recursive class and `OrdP`; the wider class is described exactly,"),
('U1',LOG,"(`not_closed`; infinitely many in `many_new`;","(`not_closed`; infinitely many in `many_new`; \"new\" here means only this: every rank of the wider class is below the height, so a rank of `OrdK` [Lean, `wide_ordK` in `audit-6/scratch/Wide6.lean`, not in the library];"),
('U1',WL,"**Result: the recursive class is not closed under letters from `BlkM`; the wider class has new epsilon ranks, and its ranks are described exactly.**","**Result: the recursive class is not closed under letters from `BlkM`; the wider class has epsilon ranks that neither the recursive class nor `OrdP` has, and its ranks are described exactly.**"),
('U1',WL,"and not `RankP` (`OrdP`).\n","and not `RankP` (`OrdP`). Not new against `OrdK`: every rank of the wider class is below the height, so a rank of `OrdK`\n(`wide_ordK` in `../audit-6/scratch/Wide6.lean`, not in the library).\n"),
('U1',WC,"(`not_closed`, `many_new`, `letter_new`, `low_new`);","(`not_closed`, `many_new`, `letter_new`; ranks not in the recursive class or `OrdP`, but in `OrdK`), and has another such rank below the seed (`low_new`, not caused by a letter);"),
('U2',LOG,"below the seed `ε_(ω^ω+1)`, `low_new`)","below the seed `ε_(ω^ω+1)`, `low_new`, where no letter is new but a bare ε-step follows a letter below `ε₀`)"),
('U3',LOG,"are exactly the normal terms that pass a test `attT` (`image_iff`, `wide_ranks`)","are exactly the normal terms that pass a test `attT` (`image_iff`, `wide_blocks`, `wide_ranks`; `attT` is a program, normality `Tm.Nf` is a condition on values and has no program here)"),
('U3',WL,"`attT`, `attA` are programs on terms.","`attT`, `attA` are programs on terms; normality (`Nf`) is a condition on the values, and no program for it is given."),
('U4',LOG,"are exactly the ordinals below the height (`ordC_ranks`, `ordK_ranks`)","are exactly the ordinals below the height H = `height εF` (`ordC_ranks`, `ordK_ranks`)"),
('U5',LOG,"which gives canonical tapes on all of `OrdK` (`canonK_iff`).","which gives canonical tapes on all of `OrdK` (`canonK_iff`; the program takes a proof of `OrdK P`). These are not the canonical tapes `canonZ` of `OrdZ`: at the rank C they have 8 and 13 rows [computation]."),
('U5',CC,"`canonK_iff`, `canonK_idem`.","`canonK_iff`, `canonK_idem`. The program takes a proof of `OrdK P`. This is another choice than `canonF`, `canonZ`, `canonP`: at the rank C `canonK` has 8 rows, `canonZ` 13\n  [computation, `../audit-6/scratch/Canon6.lean`]."),
('U5',NA,"`tapeC a`, `ofTape P p`: inverse to each other on canonical tapes.","\"Canonical\" means `canonK`, not `canonZ`. `tapeC a`, `ofTape P p`: inverse to each other on canonical tapes."),
('U6',LOG,"the standard table fails on [ε_(ε₀), C) (`gap_silent`)","with the standard table the rule is silent if one of the two ranks lies in [ε_(ε₀), C) (`gap_silent`)"),
('U7',CC,"It has ranks that `OrdP` lacks (`epsT_outP`).","It has ranks that `OrdP` lacks: `ε_(zr 1 + s)`, `s < zr 1` (`index_outP`), as that of `epsT`."),
('U7',CC,"while some names have no term (`epsT_outP`).","while some names have no term (`index_outP`)."),
('U8',LOG,"literal isolated sums and ω-pointers agree with them (`canonK_inflate`, `canonK_pointer`)","literal isolated sums and ω-pointers agree with them if the parts and the result are in `OrdK` and the left summand, or the body with the base, is stable (`canonK_inflate`, `canonK_pointer`)"),
('U8',NA,"literal isolated sums and ω-pointers in `OrdK` have the canonical tapes of these operations.","literal isolated sums and ω-pointers in `OrdK` have the canonical tapes of these operations, if the parts are in `OrdK` too and the left summand,\n  or the body with the base, is stable."),
('U9',G,"Its ranks exactly: `WqoWatt`, `WqoWwri` (`image_iff`, `wide_ranks`), as values of normal terms with a test.","Its ranks exactly: `WqoWatt`, `WqoWwri` (`image_iff`, `wide_blocks`), as ω^e for the normal terms e that pass a test."),
('U5',G,"| `OpsUnique` (`canon_all`, `canonK_iff`) | |","| `OpsUnique` (`canon_all`, `canonK_iff`). `canonK` takes a proof of `OrdK P`, and is another choice than `canonZ` | |"),
('O1',PR,"- The guide `cross-root/README.md` does not list the two modules yet: another agent has uncommitted changes in it.","- The guide `cross-root/README.md` did not list the two modules at that time; since 083ff69 it does."),
('O2',LOG,"Not changed: four docstrings in other modules with the same unclear words, listed in the note.","Four docstrings in other modules with the same unclear words were corrected later (083ff69)."),
('O2',A+'audit-5-fixes/NOTE.md',"## Not changed\n","## Not changed (the docstrings of the first point were corrected later, 083ff69)\n"),
]
def files():
    o={}
    for n,f,a,b in F: o.setdefault(f,[]).append((a,b))
    return o
if sys.argv[1]=='list':
    for n,f,a,b in F: print(f"- **{n}** {f[len(R):].replace('projects/logic-unity/lanes/main/','')}\n  - old: {a.strip()}\n  - new: {b.strip()}".replace('\n(',' ('))
else:
    with open('/home/other/.cache/logic-unity-commit.lock','w') as k:
        fcntl.flock(k,fcntl.LOCK_EX)
        T={}
        for f,l in files().items():
            s=open(f).read()
            for a,b in l: assert s.count(a)==1,(f,s.count(a),a)
            for a,b in l: s=s.replace(a,b)
            T[f]=s
        for f,s in T.items(): open(f,'w').write(s)
        print(len(F),'replacements in',len(T),'files')
