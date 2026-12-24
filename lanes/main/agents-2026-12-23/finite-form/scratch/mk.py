import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/'
T=[('ROADMAP.md',"(6) a finite form of the covering principle with a fixed growth bound, from which RCA₀ derives that PAT has no contradiction (component 5);",
"(6) done: a finite form of the covering principle: for every k there is n such that among any n recognized tapes, the i-th with at most 2^(k^(i+1)) rows, an earlier one is covered by a later one; as a sentence without a set variable it is true on ℕ, and RCA₀ derives that it implies that PAT, and the usual Peano arithmetic, have no contradiction (`ffmArSent_nat`, `ffmAr_patAr_prv`, `ffmAr_paAr_prv` [Lean], N:finite-form, no second reader yet; the bound k + i in place of 2^(k^(i+1)) is there by hand; no bound for n) (component 5);"),
('ROADMAP-DETAILS.md',"Not covered: that PAT derives no more than the usual system;",
"`paSent` is equivalent over RCA₀ to a sentence without set variables (`pa_ar_prv`, `ar_pa`). *A finite form of covering:* for every k there is n such that for each sequence of n proper lists that are recognized as tapes, the i-th with at most 2^(k^(i+1)) rows, some earlier tape is covered by a later one (`Ffm`). As a sentence without set variables (`ffmArSent`, `ar_ffm`, `tru_ffmArSent`) it is true on ℕ, by compactness and without a bound for n (`ffmArSent_nat`), and RCA₀ derives that it implies `patArSent` and `paArSent` (`ffmAr_patAr_prv`, `ffmAr_paAr_prv`); without the bound on the rows it is false in every model of RCA₀ (`unbounded_not`). Modules `RoadWeakBaseFnf*`, `lanes/main/agents-2026-12-23/finite-form/NOTE.md`, no second reader yet. Not covered: that PAT derives no more than the usual system;")]
o='# finite-form: suggested texts\n\nFor the main thread. Each old text was counted: exactly 1.\n'
for f,a,b in T:
    n=open(R+f).read().count(a); print(f,n); assert n==1
    o+=f'\n## {f}\n\nOld:\n\n> {a}\n\nNew:\n\n> {b}\n'
open(R+'lanes/main/agents-2026-12-23/finite-form/TEXTS.md','w').write(o)
