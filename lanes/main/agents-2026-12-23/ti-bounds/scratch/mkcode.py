# RoadWeakBaseTibCode.lean from RoadWeakBaseFiniteSetsCode.lean (system S), for S + TI
import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseFiniteSetsCode.lean').read()
def R(a,b,n=1):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
i=s.index("theorem pw_two (P"); j=s.index("/-- The same with the values of closed terms. -/"); s=s[:i]+s[j:]
i=s.index("/-- The constant c₀. -/"); j=s.index("theorem lab_le"); s=s[:i]+s[j:]
i=s.index("/-- The number 32. -/"); j=s.index("section\nvariable {P M l"); s=s[:i]+s[j:]
i=s.index("/-!\n# WEAK"); j=s.index("universe u")
s=s[:i]+'''/-!
# WEAK BASE, the system S + TI: bounds for the values of terms, set terms and formulas, in every model of RCA₀

`RoadWeakBaseFiniteSetsCode` for the system S + TI of `RoadWeakBaseRamDrv`; new is the function symbol `Ch`, whose values are 0 and 1.
* **`ev_leS`**: the value of x under ρ is at most (mx ρ + c₀)^(32^x), with the constants of that file.
* `fr_le`, `fr_rep_le`, `fr_Sub`: the rank of a formula, of a formula after a substitution, and of a part.
-/

'''+s[j:]
R("import LogicUnity.CrossRepo.RoadWeakBaseGtsRed\nimport LogicUnity.CrossRepo.RoadWeakBaseFnfTree","import LogicUnity.CrossRepo.RoadWeakBaseRamRed\nimport LogicUnity.CrossRepo.RoadWeakBaseFiniteSetsTree")
R("namespace LogicUnity.CrossRepo.WeakBase.Gts.Fns\nopen LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts LogicUnity.CrossRepo.WeakBase.Fnf RCA0",
"namespace LogicUnity.CrossRepo.WeakBase.Ram.Tib\nopen LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Fnf RCA0\nopen LogicUnity.CrossRepo.WeakBase.Gts.Fns (bB pw_two cons_sq three_sq cons_P sq_ge ndN_P cz L_le)\nopen LogicUnity.CrossRepo.WeakBase.Gts (le_pd)")
R("end LogicUnity.CrossRepo.WeakBase.Gts.Fns","end LogicUnity.CrossRepo.WeakBase.Ram.Tib")
s=s.replace("Gtz.mk ","mk ").replace("Gtz.mk;","mk;").replace("Gtz.p1","p1")
R("unfold mk; split_ifs with h1 h2 h3\n","unfold mk; split_ifs with h1 h2 h3 h4\n")
R("  · exact q (mul_le _ _ _ _ (px h3.2.1 hx) (px h3.2.2 hy))\n","  · exact q (mul_le _ _ _ _ (px h3.2.1 hx) (px h3.2.2 hy))\n  · exact q (by unfold chi; split_ifs; exacts [o.trans s, zero_le])\n")
R("by_cases l : j < 6\n","by_cases l : j < 6 ∨ j = 19\n")
open(L+'RoadWeakBaseTibCode.lean','w').write(s)
