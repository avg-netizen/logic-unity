p='RoadWeakBaseNextEpsMap.lean'; s=open(p).read()
def r(a,b):
    global s
    assert a in s,a
    s=s.replace(a,b)
r("open Classical in\ntheorem ii_ex","""/-- The term of the code U in an atom ε_U. -/
@[irreducible] noncomputable def qU (a : 𝔐.N) : 𝔐.N := Qs (srcT (pd (tl a)))
theorem fn_qU : Fn fun v : Fin 1 → 𝔐.N => qU (v 0) := by unfold qU; exact fn_Qs.app1 (fn_srcT.app1 (.pd (.tl (.var 0))))
open Classical in
theorem ii_ex""")
r("  have q : Fn fun v : Fin 1 → 𝔐.N => Qs (srcT (pd (tl (v 0)))) := fn_Qs.app1 (fn_srcT.app1 (.pd (.tl (.var 0))))\n","")
r("hh cc (Qs (srcT (pd (tl a))))","hh cc (qU a)")
r("(by generalize (fun a : 𝔐.N => Qs (srcT (pd (tl a)))) = A at q; unfold hh ff cc; tdd [q.app1, ","(by unfold hh ff cc; tdd [fn_qU.app1, ")
r("exact succ_ne_zero _), tl_aA, pd_succ]","exact succ_ne_zero _), qU, tl_aA, pd_succ]")
r("Uni.sig_fou.ap1","Ksw.sig_fou.ap1")
open(p,'w').write(s)
