import sys
P="lanes/main/mixed/EXPOSITION.md"; t=open(P).read()
E=[
("The file `PageM.lean` in `lanes/main/agents-2026-12-23/mixed-page-2/scratch/` prints the statement and the axioms of every name on this page.",
 "Two files print the statement and the axioms of every name on this page: `PageM.lean` in `lanes/main/agents-2026-12-23/mixed-page-2/scratch/`, and for the names added later `PageN.lean` in `lanes/main/agents-2026-12-23/pages-read/scratch/`."),
("for the simplest base Lean proves that RCA₀ derives it, for every base it is proved on paper, and in Lean with one more condition (section 5).",
 "Lean proves that RCA₀ derives it, for the simplest base and also for every base that meets two simple conditions; all bases of the library meet them (section 5)."),
("and that change a rank z with ω^z = z into the next value of F above z. Lean calls",
 "and that change a rank z with ω^z = z into the next value of F above z. For j > 4 these are always the same rows, except that the numbers from j on move with j. Lean calls"),
("where G(ξ) = φ(1,0,0,ξ) [`type_low`].","where G(ξ) = φ(1,0,0,ξ) [`depthSegment`, `type_low`]."),
("it gives `none` exactly on the tables that are not Mixed tapes [`canonQi_eq`, `canonQi_cost`].)",
 "it gives `none` exactly on the tables that are not Mixed tapes [`canonQi_eq` with `tape_recognized`; `canonQi_cost`].)"),
("a larger relation can be read from the rows alone (section 5).",
 "a larger relation can be read from the rows alone (section 5); that it is larger is *(hand, `agents-2026-12-23/rows-cover/PROOF.md`, Lemma G, no second reader)*."),
("and an order on canonical tapes is well-founded if and only if this holds for ranks in that order [`beta_reversal`].",
 "and an order on the canonical tapes over the base ε is well-founded if and only if this holds for ranks in that order [`beta_reversal`]."),
("With a wrong parser it would still be true, but about other objects.",
 "Its proof that nothing descends uses of the parser only that it is a function of the model; with a wrong parser this part would still be true, but about other objects."),
("This is an upper bound, and probably a generous one. Nobody has shown that KT(Σ) follows from the well-ordering of the canonical tapes, nor what KT(Σ) is equivalent to.",
 "So this is an upper bound for KT(Σ). It is not shown here that KT(Σ) follows from the well-ordering of the canonical tapes, nor what KT(Σ) is equivalent to."),
("All this is for the base ε and the ordinary numbers; over RCA₀ it is *(hand, `rows-cover/PROOF.md`, no second reader)*. In every model",
 "All this is for the base ε and the ordinary numbers; over RCA₀ it is *(hand, `rows-cover/PROOF.md`, no second reader)*.\n\n*In every model of RCA₀.* In every model"),
("For tapes that are not canonical this fails, and not only for ⊑:",
 "\n\n*Tapes that are not canonical.* For them this fails, and not only for ⊑:"),
("Second reader: `audit-combined-18` (paper proof), `audit-combined-23` (modules), `audit-combined-24` (`Rcm.*`).",
 "Second reader: `audit-combined-18` (the paper proof for all Mixed tapes, `rows-recognized/NOTE.md`), `audit-combined-23` (its modules), `audit-combined-24` (`Rcm.*`)."),
]
for a,b in E:
    n=t.count(a)
    if n!=1: sys.exit(f"{n}x: {a[:70]}")
    t=t.replace(a,b)
t=t.replace("[`Rcm.rcv_good`]. \n\n","[`Rcm.rcv_good`].\n\n")
if "w" in sys.argv: open(P,"w").write(t)
print("ok")
