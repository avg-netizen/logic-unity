"""corr.py: suggested corrections (file, old, new); each old text must occur once. Run: python3 corr.py"""
R='/home/other/storage/projects/palace2/projects/logic-unity/'
C=[
("ROADMAP-DETAILS.md","`mixed_named` in `mixed-page/scratch/Extra.lean`, not audited)","`RoadMixedPage.mixed_named`, read only by its author)"),
("ROADMAP-DETAILS.md","and the canonical order is a strict linear order (`before_linear`).","and the canonical order is a strict linear order (`before_linear`); second reading of these statements, of what their proofs use and of the definitions against section 2 of the paper proof: `audit-mixed`, no error."),
]
if __name__=="__main__":
    for f,o,n in C: print(f, open(R+f).read().count(o), n.count('|')-o.count('|'))
