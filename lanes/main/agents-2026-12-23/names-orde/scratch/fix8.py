f='RoadCrossRootNamesOrdEJump.lean'
t=open(f).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
r("open BOGainMultiplication (stub)\n","open BOGainMultiplication (stub)\nopen LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab (zipTab zipTab_comp zipTab_ok zipTab_left zipTab_right)\n")
r("    dsimp only at e\n    cases w : !","    cases w : !")
r("""    simp [e1,e2]
""","""    have w : (!(ord3 (i,u) == 0) && ord3 (i,v) == 0) = true := by rw [beq_eq_false_iff_ne.mpr e1,beq_iff_eq.mpr e2]; rfl
    rw [w]; rfl
""")
open(f,'w').write(t)
