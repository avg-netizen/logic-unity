p='RoadWeakBaseNextEpsNot.lean'; s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)>=1,a
    s=s.replace(a,b)
r("/-- The atoms: ε_U for w = U + 1, and K for w = 0. -/","theorem o0 : ((1 : 𝔐.N) = 0) = False := eq_false one_ne.symm\n/-- The atoms: ε_U for w = U + 1, and K for w = 0. -/")
r("by simp [ee, succ_ne_zero, pd_succ]","by simp [ee, o0, pd_succ]")
r("by simp [rr, succ_ne_zero]","by simp [rr, o0]")
r("simp [succ_ne_zero, pd_succ]","simp [o0, pd_succ]")
r("simp [succ_ne_zero]","simp [o0]")
r("open Classical in\n/-- The order of the atoms","""/-- The value of the source of the code U, for w = U + 1. -/
@[irreducible] noncomputable def vA (w : 𝔐.N) : 𝔐.N := cp 0 (srcT (pd w))
theorem fn_vA : Fn fun v : Fin 1 → 𝔐.N => vA (v 0) := by unfold vA; exact fn_cp.app2 (.const 0) (fn_srcT.app1 (.pd (.var 0)))
open Classical in
/-- The order of the atoms""")
r("noncomputable def cAt (w w' : 𝔐.N) : Ordering := if w = 0 then (if w' = 0 then .eq else .gt) else if w' = 0 then .lt else cE (cp 0 (srcT (pd w))) (cp 0 (srcT (pd w')))","@[irreducible] noncomputable def cAt (w w' : 𝔐.N) : Ordering := if w = 0 then (if w' = 0 then .eq else .gt) else if w' = 0 then .lt else cE (vA w) (vA w')")
r("odd [ofn_cE.app2, fn_cp.app2, fn_srcT.app1]","odd [ofn_cE.app2, fn_vA.app1]")
r("if_neg (succ_ne_zero _), pd_succ, pd_succ, cLt_iff]; rfl","if_neg (succ_ne_zero _), vA, vA, pd_succ, pd_succ, cLt_iff]; rfl")
r("    rw [cW_at a0 b0 ha hb, cAt] at e\n","    rw [cW_at a0 b0 ha hb, cAt, vA, vA] at e\n")
r("""(tl a = 0 ∧ x""","") if 0 else None
i=s.index("theorem nk_ex")
old="""  · rw [h]; simp only [x0, k0, not_true_eq_false, ne_eq, false_and, or_false, false_or, true_and]
    split_ifs with k
    · exact iff_of_true rfl k
    · exact iff_of_false one_ne.symm k
"""
t=s[i:]; assert t.count(old)==1
s=s[:i]+t.replace(old,"  · rw [h]; by_cases k : tl x = 0 <;> simp [x0, k0, k, one_ne]\n")
open(p,'w').write(s)
