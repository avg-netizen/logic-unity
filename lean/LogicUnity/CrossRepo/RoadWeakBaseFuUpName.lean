import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdVal
import LogicUnity.CrossRepo.RoadWeakBaseKtcSen

/-!
# WEAK BASE, the upper side for all terms over c, g, h, k, f, part 1: names for sets of terms

In every model of RCA₀, with the names, the membership `Q t W` and the quotient `qq t W` of `RoadWeakBaseWoBackName`; the proofs follow `RoadWeakBaseSwapOrdName`. New is the symbol k, a second one with two places.
* **`quo_mem5`**: if t and s are in S(W) and t is not embedded in s, then t ≠ c and s is in S(W/t), for all terms over c, g, h, k, f and the usual embedding.
* `top5` has the boxes g[free], h[free, free], k[free, free], f[free, free, free]; `mem_top5`: S(`top5`) contains all these terms.
-/

namespace LogicUnity.CrossRepo.WeakBase.Wob.Ff
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b p q r s t v w x y z j R W : 𝔐.N}
open RCA0 Ktc Kcn Ksw
open Swo (bh)
open Uni (fu_iff)

set_option autoImplicit false

theorem fu_cc : Fu (cc : 𝔐.N) := fu_iff.mpr (.inl rfl)
theorem fu_cases (h : Fu t) : t = cc ∨ ∃ j x y z, t = node j x y z ∧ Fu x ∧ Fu y ∧ Fu z := by
  rcases fu_iff.mp h with h | ⟨x, y, h, k1, k2⟩ | ⟨x, y, h, k1, k2⟩ | ⟨x, y, z, h, k⟩ | ⟨x, h, k⟩
  · exact .inl h
  · exact .inr ⟨_, _, _, _, h, k1, k2, fu_cc⟩
  · exact .inr ⟨_, _, _, _, h, k1, k2, fu_cc⟩
  · exact .inr ⟨_, _, _, _, h, k⟩
  · exact .inr ⟨_, _, _, _, h, fu_cc, fu_cc, k⟩
theorem fu_ne (h : Fu t) : t ≠ 0 := by rcases fu_cases h with rfl | ⟨_, _, _, _, rfl, -⟩ <;> exact cons_ne _ _

/-- **If t and s are in S(W) and t is not embedded in s, then t ≠ c and s is in S(W/t).** -/
theorem quo_mem5 (ht' : Fu t) (hs : Fu s) (m : Q t W ≠ 0) (n : Q s W ≠ 0) (e : ¬ Emb t s) : t ≠ cc ∧ Q s (qq t W) ≠ 0 := by
  revert ht' hs m n e
  refine strong3 (R := fun t W s => Fu t → Fu s → Q t W ≠ 0 → Q s W ≠ 0 → ¬ Emb t s → t ≠ cc ∧ Q s (qq t W) ≠ 0)
    (by unfold cc; tdd [sig_fu.ap1, fn_Q.app2, fn_qq.app2, sig_emb.ap2]) (fun t ih W s ht' hs m n e => ?_) t W s
  have tc : t ≠ cc := by rintro rfl; exact e (c_emb sig_all sig_all hs)
  refine ⟨tc, ?_⟩
  have t0 := fu_ne ht'
  obtain ⟨F, T⟩ := tail_ex t0 tc W
  revert hs n e
  refine strong1 (R := fun s => Fu s → Q s W ≠ 0 → ¬ Emb t s → Q s (qq t W) ≠ 0) (by rdd [sig_fu.ap1, fn_Q.app2, sig_emb.ap2]) (fun s is hs n e => ?_) s
  rcases fu_cases hs with rfl | ⟨j, x, y, z, rfl, hx, hy, hz⟩
  · rw [Q_cc]; exact one_ne
  have s0 := node_ne j x y z
  obtain ⟨l1, l2, l3⟩ := lt_node j x y z
  -- the parts of s in free places
  have S1 := is x l1 hx; have S2 := is y l2 hy; have S3 := is z l3 hz
  have E1 : ¬ Emb t x := fun k => e (emb_in (.inl k))
  have E2 : ¬ Emb t y := fun k => e (emb_in (.inr (.inl k)))
  have E3 : ¬ Emb t z := fun k => e (emb_in (.inr (.inr k)))
  obtain ⟨b, mb, g0, g1, g2, g3⟩ := (Q_mem s0 node_cc).mp n
  rw [t1_node] at g1; rw [t2_node] at g2; rw [t3_node] at g3; rw [lb_node] at g0
  have G1 := pl_step (fun k => S1 k E1) g1; have G2 := pl_step (fun k => S2 k E2) g2; have G3 := pl_step (fun k => S3 k E3) g3
  refine (Q_mem s0 node_cc).mpr ?_
  rcases T.keep le_rfl (T.mem.mp m) mb with k | ⟨⟨a0, a1, a2, a3⟩, k1, k2, k3⟩
  · exact ⟨b, by rwa [T.quo], by rwa [lb_node], by rwa [t1_node], by rwa [t2_node], by rwa [t3_node]⟩
  rw [← T.quo] at k1 k2 k3
  rcases fu_cases ht' with rfl | ⟨j', x', y', z', rfl, hx', hy', hz'⟩
  · exact absurd rfl tc
  obtain ⟨m1, m2, m3⟩ := lt_node j' x' y' z'
  have t0' := t0
  rw [t1_node] at a1 k1; rw [t2_node] at a2 k2; rw [t3_node] at a3 k3; rw [lb_node] at a0
  have ne : ¬ (Emb x' x ∧ Emb y' y ∧ Emb z' z) := fun h => e (emb_nn.mpr (.inr ⟨a0.symm.trans g0, h⟩))
  by_cases c1 : Emb x' x
  · by_cases c2 : Emb y' y
    · have c3 : ¬ Emb z' z := fun h => ne ⟨c1, c2, h⟩
      obtain ⟨i1, i2⟩ := ih z' m3 _ z hz' hz a3 g3 c3
      refine ⟨_, k3 ((Q_one (fu_ne hz')).not.mpr i1), ?_⟩
      simp only [ht, u3, lb_node, t1_node, t2_node, t3_node, pd_Q (fu_ne hz') i1 a3, pl_succ]
      exact ⟨g0, G1, G2, i2⟩
    · obtain ⟨i1, i2⟩ := ih y' m2 _ y hy' hy a2 g2 c2
      refine ⟨_, k2 ((Q_one (fu_ne hy')).not.mpr i1), ?_⟩
      simp only [ht, u2, lb_node, t1_node, t2_node, t3_node, pd_Q (fu_ne hy') i1 a2, pl_succ]
      exact ⟨g0, G1, i2, G3⟩
  · obtain ⟨i1, i2⟩ := ih x' m1 _ x hx' hx a1 g1 c1
    refine ⟨_, k1 ((Q_one (fu_ne hx')).not.mpr i1), ?_⟩
    simp only [ht, u1, lb_node, t1_node, t2_node, t3_node, pd_Q (fu_ne hx') i1 a1, pl_succ]
    exact ⟨g0, i2, G2, G3⟩

/-! ### The name of all terms -/

/-- The box k[free, free]; the place that k does not use holds the empty name. -/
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
