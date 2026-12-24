import sys
f="lanes/main/mixed/EXPOSITION.md"; t=open(f).read()
C=[("This holds for every tape, because being a copy depends only on the numbers of the names. If the embeddings of the first stage stay the witnesses, copies remain copies [`copy_keep`], but new ones appear:",
"This holds for every tape, because being a copy depends only on the numbers of the names. Nothing is assumed about j except the laws of application and composition; that there is such a j is known only from T or from a large cardinal. If the embeddings of the first stage stay the witnesses, a copy whose points are moved to names remains a copy [`copy_keep`] (if T holds, they always are [`copy_keep_F`]), but new copies appear:"),
("*(Lean, no second reader: `agents-2026-12-23/mixed-iteration`.)*",
"*(Lean: `agents-2026-12-23/mixed-iteration`; read by `audit-combined-31`, where the numbers of this example are a theorem of their own, `stem_numbers`.)*")]
for a,b in C:
    assert t.count(a)==1,a[:50]
    t=t.replace(a,b)
if sys.argv[1:]==["w"]: open(f,"w").write(t); print("written")
for g,a in [("ROADMAP.md","with the embeddings of the first stage as witnesses it fails for the stem (N:mixed-iteration, no second reader);"),("ROADMAP-DETAILS.md","with the embeddings of the first stage as witnesses copies are kept, but new ones appear, shown for `base` and the stem: `base_change`, `stem_change`) [Lean, `RoadMixedItc`, no second reader; N:mixed-iteration]")]:
    print(g,open(g).read().count(a))
