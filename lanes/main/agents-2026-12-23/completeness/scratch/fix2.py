s=open('DrvCmp.lean').read()
def r(o,n,c=1):
    global s
    assert s.count(o)==c,(o,s.count(o)); s=s.replace(o,n)
r("obtain ⟨-, -, h'⟩ := h.mono","obtain ⟨_, _, h'⟩ := h.mono")
r("    exact this\n  · refine ⟨c, ?_⟩","""    have e : (fun j : Fin n => Tm.sub (Fin.cons (nt (C := C) t σ i) Tm.var) (lft (fun j => vr (C.Q i).N (σ j)) j.succ)) = fun j => vr _ (σ j) := funext fun j => at_up _ _
    rw [e] at this
    exact this
  · refine ⟨c, ?_⟩""")
r("    rw [(den_eq t σ).mpr he.symm, den_eq]\n    refine ⟨fun h","    refine (iff_of_eq (congrArg (fun a : C.Nu => den s σ = a) ((den_eq t σ).mpr he.symm))).trans ((den_eq s σ).trans ?_)\n    refine ⟨fun h")
open('DrvCmp.lean','w').write(s)
