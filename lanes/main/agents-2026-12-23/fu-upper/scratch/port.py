import re
X='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadWeakBase'
def r(s,a,b,n=1):
    assert s.count(a)==n,(s.count(a),a[:80]); return s.replace(a,b)
# ---- Name
s=open(X+'SwapOrdName.lean').read()
i=s.index('/-!'); j=s.index('namespace')
s='''import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdVal
import LogicUnity.CrossRepo.RoadWeakBaseKtcSen

/-!
# WEAK BASE, the upper side for all terms over c, g, h, k, f, part 1: names for sets of terms

In every model of RCA₀, with the names, the membership `Q t W` and the quotient `qq t W` of `RoadWeakBaseWoBackName`; the proofs follow `RoadWeakBaseSwapOrdName`. New is the symbol k, a second one with two places.
* **`quo_mem5`**: if t and s are in S(W) and t is not embedded in s, then t ≠ c and s is in S(W/t), for all terms over c, g, h, k, f and the usual embedding.
* `top5` has the boxes g[free], h[free, free], k[free, free], f[free, free, free]; `mem_top5`: S(`top5`) contains all these terms.
-/

'''+s[j:]
s=r(s,'WeakBase.Swo\n','WeakBase.Wob.Ff\n',2)
s=r(s,'open RCA0 Ktc Kcn Ksw Wob\nopen Uni (Fou fo_iff sig_noK)','open RCA0 Ktc Kcn Ksw\nopen Swo (bh)\nopen Uni (fu_iff)')
a=s.index('theorem fou_cases'); b=s.index('theorem fou_ne')
s=s[:a]+'''theorem fu_cc : Fu (cc : 𝔐.N) := fu_iff.mpr (.inl rfl)
theorem fu_cases (h : Fu t) : t = cc ∨ ∃ j x y z, t = node j x y z ∧ Fu x ∧ Fu y ∧ Fu z := by
  rcases fu_iff.mp h with h | ⟨x, y, h, k1, k2⟩ | ⟨x, y, h, k1, k2⟩ | ⟨x, y, z, h, k⟩ | ⟨x, h, k⟩
  · exact .inl h
  · exact .inr ⟨_, _, _, _, h, k1, k2, fu_cc⟩
  · exact .inr ⟨_, _, _, _, h, k1, k2, fu_cc⟩
  · exact .inr ⟨_, _, _, _, h, k⟩
  · exact .inr ⟨_, _, _, _, h, fu_cc, fu_cc, k⟩
'''+s[b:]
s=s.replace('fou_','fu_').replace('sig_fou','sig_fu').replace('Fou ','Fu ').replace('sig_noK sig_all','sig_all sig_all').replace('quo_mem4','quo_mem5')
a=s.index('/-- The box h[free'); 
s=s[:a]+'''/-- The box k[free, free]; the place that k does not use holds the empty name. -/
def bk : 𝔐.N := node 1 0 0 1
def top5 : 𝔐.N := cons bg (cons bh (cons bk (cons bf 0)))
theorem mem_top5 (h : Fu t) : Q t top5 ≠ 0 := by
  revert h
  refine strong1 (R := fun t => Fu t → Q t top5 ≠ 0) (by rdd [sig_fu.ap1, fn_Q.app2]) (fun t ih h => ?_) t
  rcases fu_iff.mp h with rfl | ⟨x, y, rfl, k1, k2⟩ | ⟨x, y, rfl, k1, k2⟩ | ⟨x, y, z, rfl, k1, k2, k3⟩ | ⟨x, rfl, k⟩
  · rw [Q_cc]; exact one_ne
  · refine (Q_mem (node_ne _ _ _ _) node_cc).mpr ⟨bh, mb_cons.mpr (.inr (mb_cons.mpr (.inl rfl))), ?_⟩
    simp only [ht, bh, lb_node, t1_node, t2_node, t3_node, Q_cc, pl_zero]
    exact ⟨trivial, ih _ (lt_node _ _ _ _).1 k1, ih _ (lt_node _ _ _ _).2.1 k2, one_ne⟩
  · refine (Q_mem (node_ne _ _ _ _) node_cc).mpr ⟨bk, mb_cons.mpr (.inr (mb_cons.mpr (.inr (mb_cons.mpr (.inl rfl))))), ?_⟩
    simp only [ht, bk, lb_node, t1_node, t2_node, t3_node, Q_cc, pl_zero]
    exact ⟨trivial, ih _ (lt_node _ _ _ _).1 k1, ih _ (lt_node _ _ _ _).2.1 k2, one_ne⟩
  · refine (Q_mem (node_ne _ _ _ _) node_cc).mpr ⟨bf, mb_cons.mpr (.inr (mb_cons.mpr (.inr (mb_cons.mpr (.inr (mb_cons.mpr (.inl rfl))))))), ?_⟩
    simp only [ht, bf, lb_node, t1_node, t2_node, t3_node, pl_zero]
    exact ⟨trivial, ih _ (lt_node _ _ _ _).1 k1, ih _ (lt_node _ _ _ _).2.1 k2, ih _ (lt_node _ _ _ _).2.2 k3⟩
  · refine (Q_mem (node_ne _ _ _ _) node_cc).mpr ⟨bg, mb_cons.mpr (.inl rfl), ?_⟩
    simp only [ht, bg, lb_node, t1_node, t2_node, t3_node, Q_cc, pl_zero]
    exact ⟨trivial, one_ne, one_ne, ih _ (lt_node _ _ _ _).2.2 k⟩

end LogicUnity.CrossRepo.WeakBase.Wob.Ff
'''
open('RoadWeakBaseFuUpName.lean','w').write(s)
