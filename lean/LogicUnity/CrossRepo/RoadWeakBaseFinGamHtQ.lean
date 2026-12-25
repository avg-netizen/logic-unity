import LogicUnity.CrossRepo.RoadWeakBaseFinGamHt
import LogicUnity.CrossRepo.RoadWeakBaseGamUpBoxKeep

/-!
# WEAK BASE, the finite form for M_Γ: the height of a quotient of a name

For `finite-tapes-exact`. In every model of RCA₀, for any sets of labels (`Gup.Box.LS`) with a measure m.
* `cons_node`, `cons_kb`, `cons_same`: one more box in front of a list.
* **`hw_qq`**: if m (L/b) ≤ K · (m L + |b| + 1), then hw (W/t) ≤ (2K + 8) · (hw W + 1) · |t|², with |t| the number of nodes. Copies do not count in a height: the replaced box gives at most three boxes in front of the rest, each with one place changed.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap.Hts
open RCA0
open LogicUnity.CrossRepo.WeakBase.Ktc
open LogicUnity.CrossRepo.WeakBase.Feq (le_wit)
open LogicUnity.CrossRepo.WeakBase.Wob (pl pl_zero pl_ne)
open LogicUnity.CrossRepo.WeakBase.Gup.Box hiding V A
variable {𝔐 : Model.{0}} [RCA0 𝔐] {b c g p q r s t x y z j K L B P R W Y : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {m : 𝔐.N → 𝔐.N} (hm : Fn fun v : Fin 1 → 𝔐.N => m (v 0))
include hm
theorem cons_node (h : j ≠ 1) (h0 : hw hm Y ≤ B) (h1 : hw hm (pd p) ≤ B) (h2 : hw hm (pd q) ≤ B) (h3 : hw hm (pd r) ≤ B) : hw hm (cons (node j p q r) Y) ≤ B + 1 := by
  classical
  rw [hw_cons, lb_node, t1_node, t2_node, t3_node, if_neg h]
  exact add_le_add_left (max_le h0 (max_le h1 (max_le h2 h3))) 1
theorem cons_kb (h0 : hw hm Y ≤ B) (h1 : hw hm (pd p) ≤ B) (h2 : m L ≤ B) : hw hm (cons (kb p L) Y) ≤ B + 1 := by
  classical
  rw [hw_cons, if_pos (by rw [kb, lb_node]), kb, t1_node, t2_node]
  exact add_le_add_left (max_le h0 (max_le h1 h2)) 1
theorem cons_same (h : R ≠ 0) (h0 : hw hm Y ≤ B + hw hm (tl R)) : hw hm (cons (hd R) Y) ≤ B + hw hm R := by
  classical
  rw [hw_cons, hw_ne hm h, ← _root_.add_assoc]
  exact add_le_add_left (max_le (h0.trans (add_le_add_right (le_max_left _ _) _)) ((le_max_right _ _).trans le_add_self)) 1
/-- The rest of a name has at most the height of the name. -/
theorem hw_pl (h : hw hm (pd c) ≤ hw hm W) : hw hm (pl W c) ≤ hw hm W := by
  by_cases c0 : c = 0
  · rw [c0, pl_zero]
  · rwa [pl_ne c0]
variable [LS 𝔐]
/-- **From the replaced box to the name**: P bounds the new parts. -/
theorem walk {F : 𝔐.N → 𝔐.N} (T : Tail F t W) (o : Ok W) (h : Q t W ≠ 0)
    (N : ∀ b r B, ht Q t W b → OkB b → hw hm (pd (t1 b)) ≤ hw hm W → (lb b = 1 → m (t2 b) ≤ hw hm W) → (lb b ≠ 1 → hw hm (pd (t2 b)) ≤ hw hm W ∧ hw hm (pd (t3 b)) ≤ hw hm W) →
      hw hm r ≤ B → P + hw hm W ≤ B → hw hm (nx Q t W b r) ≤ B + 3) : hw hm (qq t W) ≤ P + 2 * hw hm W + 3 := by
  rw [T.quo]
  have key : ∀ R, R ≤ W → Ok R → hw hm R ≤ hw hm W → F R ≠ 0 → hw hm (pd (F R)) ≤ P + hw hm W + 3 + hw hm R := by
    refine strong1 (by have a : Fn fun v : Fin 1 → 𝔐.N => pd (F (v 0)) := by tdd [T.fn.app1]
                       rdd [sig_Ok.ap1, T.fn.app1, (fn_hw hm).app1, a]) fun R ih l o le h => ?_
    by_cases R0 : R = 0
    · rw [R0, T.nil] at h; exact absurd rfl h
    obtain ⟨k1, k2⟩ := (ok_def.mp o).resolve_left R0
    have tr {a : 𝔐.N} (h : a + 1 ≤ hw hm R) : a ≤ hw hm W := (le_self_add.trans h).trans le
    by_cases g : ht Q t W (hd R)
    · rw [T.hit R l R0 g, pd_succ]
      exact (N _ _ _ g k2 (tr (hw_p1 hm R0)) (fun l => tr (hw_lab hm R0 l)) (fun l => ⟨tr (hw_p2 hm R0 l), tr (hw_p3 hm R0 l)⟩) ((tr (hw_tl hm R0)).trans le_add_self) le_rfl).trans le_self_add
    · obtain ⟨a, e⟩ := T.miss R l R0 g h
      rw [e, pd_succ]
      exact cons_same hm R0 (ih _ (tl_lt R0) ((tl_le R).trans l) k1 (tr (hw_tl hm R0)) a)
  exact (key W le_rfl o le_rfl (T.mem.mp h)).trans (le_of_eq (by ring))
/-- **The height of a quotient of a name.** -/
theorem hw_qq (hq : ∀ b L, Lab b → LS.ok L → LS.mem b L → m (LS.quo b L) ≤ K * (m L + wt b + 1)) (h : Nt t) (o : Ok W) (h0 : Q t W ≠ 0) :
    hw hm (qq t W) ≤ (2 * K + 8) * (hw hm W + 1) * (wt t * wt t) := by
  refine strong2 (R := fun t W => Nt t → Ok W → Q t W ≠ 0 → hw hm (qq t W) ≤ (2 * K + 8) * (hw hm W + 1) * (wt t * wt t))
    (by rdd [sig_nt.ap1, sig_Ok.ap1, fn_Q.app2, fn_qq.app2, (fn_hw hm).app1, fn_wt.app1]) (fun t ih W h o h0 => ?_) t W h o h0
  by_cases tc : t = cc
  · rw [tc] at h0 ⊢; rw [qq_cc ((Q_cc _).mp h0), hw_zero]; exact _root_.zero_le
  obtain ⟨F, T⟩ := Gup.Box.tail_ex (nt_ne h) tc W
  -- a place with a quotient
  have P (x a v : 𝔐.N) (hx : Nt x) (l : x < t) (k : a = 0 ∨ Ok (pd a)) (n : Q x (pl W a) ≠ 0) (e : hw hm (pd a) ≤ hw hm W) (w : wt x ≤ v) :
      hw hm (pd (pd (Q x (pl W a)))) ≤ (2 * K + 8) * (hw hm W + 1) * (v * v) :=
    (ih x l _ hx (ok_pl o k) n).trans (mul_le _ _ _ _ (mul_le _ _ _ _ le_rfl (add_le_add_left (hw_pl hm e) 1)) (mul_le _ _ _ _ w w))
  rcases nt_shape h with rfl | ⟨j, x, y, z, rfl, j1, -, -, -, hx, hy, hz⟩ | ⟨x, c, rfl, hc, hx⟩
  · exact absurd rfl tc
  · obtain ⟨l1, l2, l3⟩ := lt_node j x y z
    refine (walk hm (P := (2 * K + 8) * (hw hm W + 1) * ((wt x + wt y + wt z) * (wt x + wt y + wt z))) T o h0 fun b r B g kb e1 _ e2 hr hB => ?_).trans ?_
    · obtain ⟨g0, g⟩ := g
      simp only [lb_node, t1_node, t2_node, t3_node, j1, not_false_eq_true, false_and, false_or, true_and] at g g0
      obtain ⟨a1, a2, a3⟩ := g
      have b1 : lb b ≠ 1 := by rwa [g0]
      obtain ⟨o1, o2⟩ := kb
      obtain ⟨-, o2, o3⟩ := o2.resolve_left fun h => b1 h.1
      obtain ⟨e2, e3⟩ := e2 b1
      have hP := (le_self_add : _ ≤ _ + hw hm W).trans hB
      have hg := (le_add_self : hw hm W ≤ _).trans hB
      have p1 := (P x _ _ hx l1 o1 a1 e1 (le_wit (wt y + wt z) (by ring))).trans hP
      have p2 := (P y _ _ hy l2 o2 a2 e2 (le_wit (wt x + wt z) (by ring))).trans hP
      have p3 := (P z _ _ hz l3 o3 a3 e3 (le_wit (wt x + wt y) (by ring))).trans hP
      have q1 := e1.trans hg; have q2 := e2.trans hg; have q3 := e3.trans hg
      have up {a : 𝔐.N} (n : 𝔐.N) (h : a ≤ B) : a ≤ B + n := h.trans le_self_add
      -- one, two, three boxes
      have c1 {Y C : 𝔐.N} (l : B ≤ C) (h : hw hm Y ≤ C) : hw hm (cons (u1 Q (node j x y z) W b) Y) ≤ C + 1 := by
        rw [u1, t1_node]; exact cons_node hm b1 h (p1.trans l) (q2.trans l) (q3.trans l)
      have c2 {Y C : 𝔐.N} (l : B ≤ C) (h : hw hm Y ≤ C) : hw hm (cons (u2 Q (node j x y z) W b) Y) ≤ C + 1 := by
        rw [u2, t2_node]; exact cons_node hm b1 h (q1.trans l) (p2.trans l) (q3.trans l)
      have c3 {Y C : 𝔐.N} (l : B ≤ C) (h : hw hm Y ≤ C) : hw hm (cons (u3 Q (node j x y z) W b) Y) ≤ C + 1 := by
        rw [u3, t3_node]; exact cons_node hm b1 h (q1.trans l) (q2.trans l) (p3.trans l)
      rw [nx, if_neg (by rwa [lb_node])]; split_ifs
      · exact (c3 le_rfl hr).trans (le_wit 2 (by ring))
      · exact (c1 le_self_add (c2 le_rfl hr)).trans (le_wit 1 (by ring))
      · exact (c1 (le_self_add.trans le_self_add) (c2 le_self_add (c3 le_rfl hr))).trans (le_of_eq (by ring))
    · rw [wt_node]
      rw [show 1 + wt x + wt y + wt z = wt x + wt y + wt z + 1 by ring]
      generalize wt x + wt y + wt z = v
      exact le_wit (2 * K * (hw hm W + 1) * (2 * v + 1) + 16 * (hw hm W + 1) * v + 6 * hw hm W + 5) (by ring)
  · refine (walk hm (P := (2 * K + 8) * (hw hm W + 1) * (wt x * wt x) + K * (hw hm W + wt c + 1)) T o h0 fun b r B g kb e1 e2 _ hr hB => ?_).trans ?_
    · obtain ⟨g0, g⟩ := g
      simp only [lb_kk, t1_kk, t2_kk, not_true_eq_false, false_and, or_false, true_and] at g g0
      obtain ⟨a1, a2⟩ := g
      obtain ⟨o1, o2⟩ := kb
      have oL := (o2.resolve_right fun h => h.1 g0).2
      have hg := (le_add_self : hw hm W ≤ _).trans hB
      have p1 := (P x _ _ hx (lt_kk _ _) o1 a1 e1 le_rfl).trans ((le_self_add.trans le_self_add).trans hB)
      have p2 := ((hq c _ hc oL a2).trans (mul_le _ _ _ _ le_rfl (add_le_add_left (add_le_add_left (e2 g0) _) _))).trans ((le_add_self.trans le_self_add).trans hB)
      rw [nx, if_pos (lb_kk _ _)]; simp only [t1_kk, t2_kk]
      exact (cons_kb hm (cons_kb hm hr p1 ((e2 g0).trans hg)) ((e1.trans hg).trans le_self_add) (p2.trans le_self_add)).trans (le_wit 1 (by ring))
    · rw [wt_kk]
      generalize wt x = u; generalize wt c = v; generalize hw hm W = g
      exact le_wit (2 * K * (g + 1) * (v * v + 2 * u * v + 4 * u) + K * (8 * g * v + 7 * v + 7 * g + 7) + 8 * (g + 1) * (v * v + 2 * u * v + 4 * u + 4 * v) + 30 * g + 29) (by ring)
end

end LogicUnity.CrossRepo.WeakBase.FinTap.Hts
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.Hts.hw_qq
