import LogicUnity.CrossRepo.RoadWeakBaseCovUpBoxKeep

/-!
# WEAK BASE, the well-order for the covering, upper side: the sets of labels in W/t, and the name of all terms

After `cover-order/PROOF.md`, section 4. In every model of RCA₀.
* **`ok_qq`**: if each set of labels in W is one of `S.ok`, then the same holds for W/t.
* **`mem_top`**, `ok_top`: the name `top` contains all terms, and its sets of labels are in `S.ok`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b c d p q r s t u w x y z j L R W W' X q1 q2 : 𝔐.N}
open RCA0 Ktc Kcn Ksw
open Wob (t1_le t2_le t3_le Mb sig_mb mb_nil mb_ne mb_cons mb_le pl fn_pl pl_zero pl_ne pl_succ pl_le)
open NxE.Clo (Kl fn_Kl lP fn_lP L0 lab_rec L0_lab lt_Kl lP_Kl t2_Kl tb_Kl fp fp_L0 fp_ne lb_cases sig_lb lb_L0 lb_Kl)

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable (S : LS 𝔐)
theorem okb_node (h : j ≠ 1) : OkB S (node j p q r) ↔ (p = 0 ∨ Ok S (pd p)) ∧ (q = 0 ∨ Ok S (pd q)) ∧ (r = 0 ∨ Ok S (pd r)) := by
  simp only [OkB, lb_node, t1_node, t2_node, t3_node, h, false_and, false_or, not_false_eq_true, true_and]
theorem okb_kb : OkB S (kb p L d) ↔ (p = 0 ∨ Ok S (pd p)) ∧ S.ok L := by
  simp only [OkB, kb, lb_node, t1_node, t2_node, true_and, not_true_eq_false, false_and, or_false]
theorem okb_one : ((1 : 𝔐.N) = 0 ∨ Ok S (pd 1)) := .inr (by rw [show (1 : 𝔐.N) = 0 + 1 from (_root_.zero_add _).symm, pd_succ]; exact ok_nil S)
theorem okb_nc : OkB S nc ∧ OkB S nn := by
  have k := nc_lb (𝔐 := 𝔐)
  rw [nc, lb_node, nn, lb_node] at k
  exact ⟨(okb_node S k.1).mpr ⟨okb_one S, okb_one S, okb_one S⟩, (okb_node S k.2.1).mpr ⟨okb_one S, okb_one S, okb_one S⟩⟩
theorem ok_n : Ok S (cons nn 0) := (ok_cons S).mpr ⟨(okb_nc S).2, ok_nil S⟩
theorem ok_en : (en : 𝔐.N) = 0 ∨ Ok S (pd en) := .inr (by rw [en, pd_succ]; exact ok_n S)
theorem ok_qN (h : Ok S W) : Ok S (qN W) := by
  refine strong1 (R := fun W => Ok S W → Ok S (qN W)) (by rdd [(sig_Ok S).ap1, fn_qN.app1]) (fun W ih h => ?_) W h
  by_cases W0 : W = 0
  · rw [W0, qN_nil]; exact ok_nil S
  classical
  have e : qN W = _ := (qN_ex.choose_spec.2 W)
  rw [if_neg W0] at e
  obtain ⟨h1, h2⟩ := ((ok_def S).mp h).resolve_left W0
  have k := ih _ (tl_lt W0) h1
  rw [e]; split_ifs
  · exact (ok_cons S).mpr ⟨h2, k⟩
  · exact k
theorem ok_nN (h : Ok S W) (h1 : Ok S q1) (h2 : Ok S q2) (r : 𝔐.N) : Ok S (nN (pair (q1 + 1) (pair (q2 + 1) r)) W) := by
  refine strong1 (R := fun W => Ok S W → Ok S (nN (pair (q1 + 1) (pair (q2 + 1) r)) W)) (by rdd [(sig_Ok S).ap1, fn_nN.app2]) (fun W ih h => ?_) W h
  by_cases W0 : W = 0
  · rw [W0, nN_nil]; exact ok_nil S
  have e : nN (pair (q1 + 1) (pair (q2 + 1) r)) W = nS1 _ (hd W) _ := ((nN_ex.choose_spec.2 _ W).resolve_left fun h => W0 h.1).2
  obtain ⟨k1, k2⟩ := ((ok_def S).mp h).resolve_left W0
  have k := ih _ (tl_lt W0) k1
  have p1 : q1 + 1 = 0 ∨ Ok S (pd (q1 + 1)) := .inr (by rwa [pd_succ])
  have p2 : q2 + 1 = 0 ∨ Ok S (pd (q2 + 1)) := .inr (by rwa [pd_succ])
  rw [e, nS1]; simp only [fst_pair, snd_pair]; split_ifs with a b
  · exact (ok_cons S).mpr ⟨(okb_node S one_ne.symm).mpr ⟨p1, .inl rfl, ok_en S⟩, (ok_cons S).mpr ⟨(okb_node S one_ne.symm).mpr ⟨.inl rfl, p2, ok_en S⟩, k⟩⟩
  · exact (ok_cons S).mpr ⟨(okb_kb S).mpr ⟨.inl rfl, (k2.2.resolve_right fun h => h.1 b.1).2⟩, (ok_cons S).mpr ⟨(okb_kb S).mpr ⟨p1, S.ok_zero⟩, k⟩⟩
  · exact (ok_cons S).mpr ⟨k2, k⟩
/-- **The sets of labels in W/t are again in `S.ok`.** -/
theorem ok_qq (h : Cq t) (o : Ok S W) (m : Q S t W ≠ 0) : Ok S (qq S t W) := by
  refine strong2 (R := fun t W => Cq t → Ok S W → Q S t W ≠ 0 → Ok S (qq S t W)) (by rdd [sig_cq.ap1, (sig_Ok S).ap1, (fn_Q S).app2, (fn_qq S).app2]) (fun t ih W h o m => ?_) t W h o m
  by_cases tc : t = cc
  · rw [tc] at m ⊢; rw [qq_cc S ((Q_cc S W).mp m), qC]; split_ifs
    · exact ok_n S
    · exact ok_nil S
  by_cases tn : t = atom 0
  · rw [tn] at m ⊢; rw [qq_a0 S ((Q_a0 S W).mp m)]; exact ok_qN S o
  obtain ⟨F, T⟩ := tail_ex S (cq_ne h) tc tn W
  -- a place with a quotient
  have P (x a : 𝔐.N) (hx : Cq x) (l : x < t) (k : a = 0 ∨ Ok S (pd a)) (n : Q S x (pl W a) ≠ 0) : pd (Q S x (pl W a)) = 0 ∨ Ok S (pd (pd (Q S x (pl W a)))) :=
    .inr (ih x l _ hx (ok_pl S o k) n)
  have N (b r : 𝔐.N) (g : ht S (Q S) t W b) (kb : OkB S b) (kr : Ok S r) : Ok S (nx S (Q S) t W b r) := by
    obtain ⟨g0, g⟩ := g
    obtain ⟨o1, o2⟩ := kb
    rcases cq_cases h with rfl | rfl | ⟨j, x, y, z, rfl, j1, -, -, -, hx, hy, hz⟩ | ⟨x, c, rfl, hc, hx⟩
    · exact absurd rfl tn
    · exact absurd rfl tc
    · obtain ⟨l1, l2, l3⟩ := lt_node j x y z
      simp only [lb_node, t1_node, t2_node, t3_node, j1, not_false_eq_true, false_and, false_or, true_and] at g g0
      obtain ⟨a1, a2, a3⟩ := g
      have b1 : lb b ≠ 1 := by rwa [g0]
      obtain ⟨-, o2, o3⟩ := o2.resolve_left fun h => b1 h.1
      have U1 : OkB S (u1 (Q S) (node j x y z) W b) := by rw [u1, t1_node, okb_node S b1]; exact ⟨P x _ hx l1 o1 a1, o2, o3⟩
      have U2 : OkB S (u2 (Q S) (node j x y z) W b) := by rw [u2, t2_node, okb_node S b1]; exact ⟨o1, P y _ hy l2 o2 a2, o3⟩
      have U3 : OkB S (u3 (Q S) (node j x y z) W b) := by rw [u3, t3_node, okb_node S b1]; exact ⟨o1, o2, P z _ hz l3 o3 a3⟩
      rw [nx, if_neg (by rwa [lb_node])]; split_ifs <;> simp only [ok_cons, U1, U2, U3, kr, true_and]
    · simp only [lb_Kl', lP_Kl, t2_Kl, not_true_eq_false, false_and, or_false, true_and] at g g0
      obtain ⟨a1, a2, -⟩ := g
      have oL := (o2.resolve_right fun h => h.1 g0).2
      have lx := (lt_Kl x c).1
      have q0 := S.ok_quo c _ hc oL a2
      rw [nx, if_pos (lb_Kl' _ _)]; simp only [t2_Kl, lP_Kl]; split_ifs with q
      · refine (ok_cons S).mpr ⟨(okb_kb S).mpr ⟨.inl rfl, q0⟩, (ok_cons S).mpr ⟨(okb_kb S).mpr ⟨.inr ?_, S.ok_zero⟩, kr⟩⟩
        rw [q.2, pl_zero] at a1
        have px := pd_Q S (cq_ne hx) a1
        have ox := ih x lx W hx o a1
        by_cases c0 : c = L0
        · rw [pN, t2_Kl, if_pos c0, lP_Kl, px, pd_succ]; exact ox
        · have tl : t2 (t1 (Kl x c)) = NxE.Clo.tb c := by rw [Kl, t1_node, fp_ne c0, t2_node]
          have lt : NxE.Clo.tb c < Kl x c := by rw [← tl]; exact (t2_le _).trans_lt (t1_lt (cq_ne h))
          have a4 := tail_mem S q.1 hc
          rw [pN, t2_Kl, if_neg c0, lP_Kl, tl, px, pd_Q S (cq_ne (cq_tb hc)) a4, pd_succ]
          exact ok_nN S o ox (ih _ lt W (cq_tb hc) o a4) _
      · exact (ok_cons S).mpr ⟨(okb_kb S).mpr ⟨o1, q0⟩, (ok_cons S).mpr ⟨(okb_kb S).mpr ⟨o1, oL⟩, (ok_cons S).mpr ⟨(okb_kb S).mpr ⟨P x _ hx lx o1 a1, oL⟩, kr⟩⟩⟩
  rw [T.quo]
  have key : ∀ R, R ≤ W → Ok S R → F R ≠ 0 → Ok S (pd (F R)) := by
    refine strong1 (by have a : Fn fun v : Fin 1 → 𝔐.N => pd (F (v 0)) := by tdd [T.fn.app1]
                       rdd [(sig_Ok S).ap1, T.fn.app1, a]) fun R ih l o h => ?_
    by_cases R0 : R = 0
    · rw [R0, T.nil] at h; exact absurd rfl h
    obtain ⟨k1, k2⟩ := ((ok_def S).mp o).resolve_left R0
    by_cases g : ht S (Q S) t W (hd R)
    · rw [T.hit R l R0 g, pd_succ]; exact N _ _ g k2 k1
    · obtain ⟨a, e⟩ := T.miss R l R0 g h
      rw [e, pd_succ]; exact (ok_cons S).mpr ⟨k2, ih _ (tl_lt R0) ((tl_le R).trans l) k1 a⟩
  exact key W le_rfl o (T.mem.mp m)

/-! ### The name of all terms -/

theorem ok_top : Ok S top := by
  have n21 : (1 + 1 : 𝔐.N) ≠ 1 := fun h => one_ne (succ_inj _ _ (h.trans (_root_.zero_add _).symm))
  have n31 : (1 + 1 + 1 : 𝔐.N) ≠ 1 := fun h => succ_ne_zero _ (succ_inj _ _ (h.trans (_root_.zero_add _).symm))
  have e := ok_en S
  unfold top bg bh bf
  simp only [ok_cons, okb_nc S, okb_node S n21, okb_node S n31, okb_node S (one_ne (𝔐 := 𝔐)).symm, okb_kb, e, true_and, true_or, S.ok_zero, ok_nil]
/-- **Each term is in the name `top`.** -/
theorem mem_top (h : Cs t) : Q S t top ≠ 0 := by
  have n21 : (1 + 1 : 𝔐.N) ≠ 1 := fun h => one_ne (succ_inj _ _ (h.trans (_root_.zero_add _).symm))
  have n31 : (1 + 1 + 1 : 𝔐.N) ≠ 1 := fun h => succ_ne_zero _ (succ_inj _ _ (h.trans (_root_.zero_add _).symm))
  have n1 : Mb nn (top : 𝔐.N) := by simp [top, mb_cons]
  have e : Q S (atom 0) (pl top en) ≠ 0 := by rw [en, pl_succ, Q_a0]; exact mb_cons.mpr (.inl rfl)
  refine strong1 (R := fun t => Cs t → Q S t top ≠ 0) (by rdd [sig_cs.ap1, (fn_Q S).app2]) (fun t ih h => ?_) t h
  rcases h with rfl | h
  · exact (Q_a0 S _).mpr n1
  rcases NxE.Clo.Cut.cp_cases h with rfl | ⟨x, rfl, k⟩ | ⟨x, y, z, rfl, k1, k2, k3⟩ | ⟨x, y, rfl, k1, k2⟩ | ⟨x, b, rfl, k1, k2⟩
  · exact (Q_cc S _).mpr (by simp [top, mb_cons])
  · refine (Q_node S n31 _ _ _ _).mpr ⟨bg, by simp [top, mb_cons], ?_⟩
    simp only [bg, lb_node, t1_node, t2_node, t3_node, pl_zero]
    exact ⟨trivial, e, e, ih _ (lt_node _ _ _ _).2.2 (.inr k)⟩
  · refine (Q_node S n21 _ _ _ _).mpr ⟨bf, by simp [top, mb_cons], ?_⟩
    simp only [bf, lb_node, t1_node, t2_node, t3_node, pl_zero]
    exact ⟨trivial, ih _ (lt_node _ _ _ _).1 (.inr k1), ih _ (lt_node _ _ _ _).2.1 (.inr k2), ih _ (lt_node _ _ _ _).2.2 k3⟩
  · refine (Q_node S one_ne.symm _ _ _ _).mpr ⟨bh, by simp [top, mb_cons], ?_⟩
    simp only [bh, lb_node, t1_node, t2_node, t3_node, pl_zero]
    exact ⟨trivial, ih _ (lt_node _ _ _ _).1 (.inr k1), ih _ (lt_node _ _ _ _).2.1 (.inr k2), e⟩
  · refine (Q_Kl S _ _ _).mpr ⟨kb 0 0 0, by simp [top, mb_cons], lb_kb _ _ _, ?_⟩
    simp only [kb, t1_node, t2_node, t3_node, pl_zero]
    exact ⟨ih _ (lt_Kl _ _).1 (.inr k2), S.mem_zero _ k1, .inl rfl⟩
end

end LogicUnity.CrossRepo.WeakBase.Cup.Box
