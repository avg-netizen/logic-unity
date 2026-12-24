import subprocess
N="`lanes/main/agents-2026-12-23/clos-list/NOTE.md`"
C=[
("ROADMAP-DETAILS.md",
"It has not been compared with a theorem on the ordinals; there `clos_names` treats one pattern at a time.",
"On the ordinals the theorem holds for every m and every set of types, with one finite list for all well-orders and all regular uncountable θ (`Cln.clos_list`; `Cln.closed_parts` is `closed_parts` of `rep S` word for word); on ℕ `ResC m` is this statement, and a list that serves along ω serves everywhere (`resC_iff`, `resC_exact`). It is not enough that the shifts keep and reflect the property: they fix every mark, a type does not (`shifts_no`) [Lean, `RoadWeakBaseCln*`, no second reader; N:clos-list]."),
("ROADMAP-DETAILS.md",
"and the minimal copies of arbitrary patterns are the chosen parts of least copies of finitely many closed sets (`clos_names`).",
"and the minimal copies of arbitrary patterns are the chosen parts of least copies of finitely many closed sets (`clos_names`); the same holds for the minimal tuples of every property of m points that is given by types, with one finite list for all worlds (`clos_list`) [Lean, no second reader; N:clos-list]."),
("lanes/main/weak-base/EXPOSITION.md",
"[Lean, `resC_zero` and `woc_zero` in `lanes/main/agents-2026-12-23/audit-combined-22/scratch/AudRet.lean`].",
"[Lean, `resC_zero` and `woc_zero` in `lanes/main/agents-2026-12-23/audit-combined-22/scratch/AudRet.lean`].\n\nFor the usual numbers the theorem of this table is the one on ordinals: for every m, 0 included, and every set of types there is one finite list for all well-orders, countable or not [`MainBench.Cln.clos_list`†], and `ResC m` is the same statement [`Cln.resC_iff`†, `Cln.resC_nat`†]. A list that serves along ω serves along every well-order [`MainBench.Cln.srv_all`†, `Cln.resC_exact`†]. The property has to be given by types. It is not enough that the maps between the well-orders keep and reflect it, because they fix every mark, while a type does not tell the mark number 1 from the mark number 2 [`MainBench.Cln.shifts_no`†]."),
("lanes/main/weak-base/EXPOSITION.md",
"at present these are the names marked so among `Cvb.*` (axioms: `cover-bases/NOTE.md`).",
"at present these are the names marked so among `Cvb.*` (axioms: `cover-bases/NOTE.md`) and the names `Cln.*` and `MainBench.Cln.*` in section 4 (axioms: `clos-list/scratch/AxCln.lean`)."),
]
if __name__=="__main__":
    for f,a,b in C:
        t=subprocess.run(["git","show","HEAD:"+f],capture_output=True,text=True,check=True).stdout
        print(f,t.count(a),"in new:",t.count(b)); print("OLD:",a); print("NEW:",b); print()
