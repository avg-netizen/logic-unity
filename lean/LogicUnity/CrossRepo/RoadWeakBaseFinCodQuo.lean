import LogicUnity.CrossRepo.RoadWeakBaseFinCodLab
import LogicUnity.CrossRepo.RoadWeakBaseCovUpSys

/-!
# WEAK BASE, the finite form for canonical codes: the height of a quotient of a name

In every model of RCA₀, for the names with boxes of `RoadWeakBaseCovUpBoxDef`.
* `Wk t`: the terms t with all the parts that the program of the quotient goes into (`wk_cp`: the terms behind canonical codes are of this kind). `wt t` is the number of nodes.
* `hb_kt`, `dp_wt`: the height and the last branch of the tree of a label b are at most wt b. `hq_LL`: the height of a quotient of a set of labels, by the label b.
* `hw_nN`: the height of the name N of `Cup.Box.nN`; each box gives at most two.
* **`hw_qq`**: hw (W/t) ≤ 40 · (hw W + 1) · (wt t)².
-/

namespace LogicUnity.CrossRepo.WeakBase.FinCod
open RCA0
open LogicUnity.CrossRepo.WeakBase.Ktc (cc)
open LogicUnity.CrossRepo.WeakBase.Feq (le_wit)
open LogicUnity.CrossRepo.WeakBase.FinTap (wt fn_wt wt_atom wt_cc wt_L0 wt_node wt_pos)
open LogicUnity.CrossRepo.WeakBase.NxE.Clo (Kl fn_Kl lP fn_lP L0 L0_lab lt_Kl lP_Kl t2_Kl fp fp_L0 fp_ne)
open LogicUnity.CrossRepo.WeakBase.NxE.Clo.Cut (Cp sig_cp cp_cases)
open LogicUnity.CrossRepo.WeakBase.Wob (pl pl_zero pl_ne)
open LogicUnity.CrossRepo.WeakBase.Cup.Box hiding V A tb fn_tb tb_ex
variable {𝔐 : Model.{0}} [RCA0 𝔐] {b c d g p q r s t x y z j L D B P R W Y : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The terms -/

open Classical in
theorem wk_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = cc ∨ t = atom 0 ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧ F (t1 t) = 1 ∧ (lb t = 1 ∧ t = Kl (lP t) (t2 t) ∨ ¬ lb t = 1 ∧ F (t2 t) = 1 ∧ F (t3 t) = 1)) then 1 else 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = cc ∨ t = atom 0 ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧ ent s (t1 t) = 1 ∧ (lb t = 1 ∧ t = Kl (lP t) (t2 t) ∨ ¬ lb t = 1 ∧ ent s (t2 t) = 1 ∧ ent s (t3 t) = 1)) then 1 else 0)
    (by unfold cc; tdd [fn_Kl.app2, fn_lP.app1, NxE.Clo.fn_tb.app1, NxE.Clo.fn_fp.app2])
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  by_cases t0 : t = 0
  · have h0 (j x y z : 𝔐.N) : t ≠ node j x y z := fun h => node_ne j x y z (h.symm.trans t0)
    simp only [h0, false_and, or_false]
  · rw [val _ (t1_lt t0), val _ (t2_lt t0), val _ (t3_lt t0)]
/-- **The terms with all the parts that the quotient goes into.** -/
def Wk (t : 𝔐.N) : Prop := wk_ex.choose t = 1
theorem sig_wk : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Wk (v 0) := by unfold Wk; rdd [(wk_ex (𝔐 := 𝔐)).choose_spec.1.app1]
theorem wk_def : Wk t ↔ t = cc ∨ t = atom 0 ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧ Wk (t1 t) ∧ (lb t = 1 ∧ t = Kl (lP t) (t2 t) ∨ ¬ lb t = 1 ∧ Wk (t2 t) ∧ Wk (t3 t))) := by
  conv_lhs => rw [Wk, wk_ex.choose_spec.2]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne.symm h
theorem wk_0 : Wk (atom 0 : 𝔐.N) := wk_def.mpr (.inr (.inl rfl))
theorem wk_node (h : j ≠ 1) (h1 : Wk x) (h2 : Wk y) (h3 : Wk z) : Wk (node j x y z) := by
  refine wk_def.mpr (.inr (.inr ?_)); rw [lb_node, t1_node, t2_node, t3_node]; exact ⟨rfl, h1, .inr ⟨h, h2, h3⟩⟩
theorem wk_tb (b : 𝔐.N) : Wk (NxE.Clo.tb b) := by
  refine strong1 (R := fun b => Wk (NxE.Clo.tb b)) (sig_wk.ap1 NxE.Clo.fn_tb) (fun b ih => ?_) b
  rw [NxE.Clo.tb, NxE.Clo.tb_ex.choose_spec.2]
  split_ifs with h k
  · exact wk_0
  · exact wk_node one_ne.symm wk_0 (ih _ (t2_lt (by rw [h]; exact node_ne _ _ _ _))) wk_0
  · exact wk_0
theorem wk_fp (h : Wk x) (b : 𝔐.N) : Wk (fp x b) := by
  unfold fp; split_ifs
  · exact h
  · exact wk_node one_ne.symm h (wk_tb _) wk_0
/-- **The terms behind canonical codes are of this kind.** -/
theorem wk_cp (h : Cp t) : Wk t := by
  refine strong1 (R := fun t => Cp t → Wk t) (sig_cp.imp sig_wk) (fun t ih h => ?_) t h
  rcases cp_cases h with rfl | ⟨x, rfl, k⟩ | ⟨x, y, z, rfl, k1, k2, k3⟩ | ⟨x, y, rfl, k1, k2⟩ | ⟨x, b, rfl, k1, k2⟩
  · exact wk_def.mpr (.inl rfl)
  · exact wk_node three_ne.2.1 wk_0 wk_0 (ih _ (lt_node _ _ _ _).2.2 k)
  · refine wk_node two_ne.2 (ih _ (lt_node _ _ _ _).1 k1) (ih _ (lt_node _ _ _ _).2.1 k2) ?_
    rcases k3 with rfl | k3
    · exact wk_0
    · exact ih _ (lt_node _ _ _ _).2.2 k3
  · exact wk_node one_ne.symm (ih _ (lt_node _ _ _ _).1 k1) (ih _ (lt_node _ _ _ _).2.1 k2) wk_0
  · refine wk_def.mpr (.inr (.inr ?_))
    rw [lP_Kl, Kl, lb_node, t1_node, t2_node, t3_node]
    exact ⟨rfl, wk_fp (ih _ (lt_Kl _ _).1 k2) _, .inl ⟨rfl, rfl⟩⟩

/-! ### Labels -/

theorem wt_low (P b : 𝔐.N) : wt P + wt b + 2 ≤ wt (Kl P b) := by
  rw [Kl, wt_node, wt_atom]; unfold fp; split_ifs
  · exact le_of_eq (by ring)
  · rw [wt_node]; exact le_wit (1 + wt (NxE.Clo.tb b) + wt (atom 0 : 𝔐.N)) (by ring)
theorem hb_kt (b : 𝔐.N) : hb (kt b) ≤ wt b := by
  refine strong1 (R := fun b => hb (kt b) ≤ wt b) (by rdd [fn_hb.app1, fn_kt.app1, fn_wt.app1]) (fun b ih => ?_) b
  by_cases h : b = Kl (lP b) (t2 b)
  · have l := lt_Kl (lP b) (t2 b); have w := wt_low (lP b) (t2 b)
    rw [← h] at l w
    rw [h, kt_Kl, hb_K, ← h]
    refine (add_le_add_left (max_le ((ih _ l.1).trans le_self_add) ((ih _ l.2).trans le_add_self)) 1).trans (le_trans ?_ w)
    exact le_wit 1 (by ring)
  · rw [kt, Cup.Box.kt_ex.choose_spec.2.2 b h, hb_zero]; exact _root_.zero_le
theorem dp_wt (b : 𝔐.N) : dp b + 1 ≤ wt b := by
  refine strong1 (R := fun b => dp b + 1 ≤ wt b) (by rdd [fn_dp.app1, fn_wt.app1]) (fun b ih => ?_) b
  by_cases h : b = Kl (lP b) (t2 b)
  · have l := lt_Kl (lP b) (t2 b); have w := wt_low (lP b) (t2 b)
    rw [← h] at l w
    rw [h, dp_Kl, ← h]
    exact (add_le_add_left (ih _ l.2) 1).trans ((le_wit (wt (lP b) + 1) (by ring)).trans w)
  · rw [dp, dp_ex.choose_spec.2.2 b h, _root_.zero_add]; exact wt_pos b

/-! ### Boxes -/

theorem cons_node (h : j ≠ 1) (h0 : hw Y ≤ B) (h1 : hw (pd p) ≤ B) (h2 : hw (pd q) ≤ B) (h3 : hw (pd r) ≤ B) : hw (cons (node j p q r) Y) ≤ B + 1 := by
  rw [hw_cons, bx, lb_node, t1_node, t2_node, t3_node, if_neg h]
  exact add_le_add_left (max_le h0 (max_le h1 (max_le h2 h3))) 1
theorem cons_kb (h0 : hw Y ≤ B) (h1 : hw (pd p) ≤ B) (h2 : hv L ≤ B) (h3 : d ≤ B) : hw (cons (kb p L d) Y) ≤ B + 1 := by
  rw [hw_cons, bx, if_pos (by rw [kb, lb_node]), kb, t1_node, t2_node, t3_node]
  exact add_le_add_left (max_le h0 (max_le h1 (max_le h2 h3))) 1
theorem cons_same (h : R ≠ 0) (h0 : hw Y ≤ B + hw (tl R)) : hw (cons (hd R) Y) ≤ B + hw R := by
  rw [hw_cons, hw_ne h, ← _root_.add_assoc]
  exact add_le_add_left (max_le (h0.trans (add_le_add_right (le_max_left _ _) _)) ((le_max_right _ _).trans le_add_self)) 1
/-- The rest of a name has at most the height of the name. -/
theorem hw_pl (h : hw (pd c) ≤ hw W) : hw (pl W c) ≤ hw W := by
  by_cases c0 : c = 0
  · rw [c0, pl_zero]
  · rwa [pl_ne c0]
theorem hw_pz : hw (pd (0 : 𝔐.N)) ≤ B := by rw [pd_zero, hw_zero]; exact _root_.zero_le
theorem hw_n1 : hw (cons (nn : 𝔐.N) 0) = 1 := by
  have p : pd (1 : 𝔐.N) = 0 := by rw [show (1 : 𝔐.N) = 0 + 1 from (_root_.zero_add 1).symm, pd_succ]
  have k : ¬ (Cup.sc 5 : 𝔐.N) = 1 := by rw [show (1 : 𝔐.N) = Cup.sc 1 by simp [Cup.sc], Cup.sc_inj]; decide
  rw [hw_cons, bx, nn, lb_node, if_neg k, t1_node, t2_node, t3_node, p, hw_zero]; simp
theorem hw_en (h : 1 ≤ B) : hw (pd (en : 𝔐.N)) ≤ B := by rw [en, pd_succ, hw_n1]; exact h
theorem hw_qC (W : 𝔐.N) : hw (qC W) ≤ 1 := by
  unfold qC; split_ifs
  · rw [hw_n1]
  · rw [hw_zero]; exact _root_.zero_le
open Classical in
theorem hw_qN (W : 𝔐.N) : hw (qN W) ≤ hw W := by
  refine strong1 (R := fun W => hw (qN W) ≤ hw W) (by rdd [fn_hw.app1, fn_qN.app1]) (fun W ih => ?_) W
  by_cases W0 : W = 0
  · rw [W0, qN_nil]
  have i := ih _ (tl_lt W0)
  have t : qN W = if hd W = nc ∨ lb (hd W) = 1 + 1 then cons (hd W) (qN (tl W)) else qN (tl W) := by
    rw [qN, qN_ex.choose_spec.2, if_neg W0]; rfl
  rw [t]; split_ifs
  · have := cons_same (B := 0) W0 (Y := qN (tl W)) (by rwa [_root_.zero_add])
    rwa [_root_.zero_add] at this
  · exact i.trans (le_self_add.trans (hw_tl W0))
/-- **The height of the name N**: each box gives at most two. -/
theorem hw_nN (o : 1 ≤ D) (h1 : hw (pd (fst c)) ≤ D) (h2 : hw (pd (fst (snd c))) ≤ D) (h3 : snd (snd c) ≤ D) (R : 𝔐.N) : hw (nN c R) ≤ D + 2 * hw R := by
  refine strong1 (R := fun R => hw (nN c R) ≤ D + 2 * hw R) (by have h : Fn fun v : Fin 1 → 𝔐.N => nN c (v 0) := fn_nN.app2 (.const _) (.var 0)
                                                                rdd [fn_hw.app1, h]) (fun R ih => ?_) R
  by_cases R0 : R = 0
  · rw [R0, nN_nil, hw_zero]; exact _root_.zero_le
  have i := ih _ (tl_lt R0)
  have t : nN c R = nS1 c (hd R) (nN c (tl R)) := ((nN_ex.choose_spec.2 c R).resolve_left fun h => R0 h.1).2
  rw [t]
  obtain ⟨m, hm⟩ : ∃ m, hw R = m + 1 := ⟨_, hw_ne R0⟩
  have dn {a : 𝔐.N} (h : a + 1 ≤ hw R) : a ≤ m := by rw [hm] at h; exact le_of_add_le_add_right h
  have i' : hw (nN c (tl R)) ≤ D + 2 * m := i.trans (add_le_add_right (mul_le _ _ _ _ le_rfl (dn (hw_tl R0))) _)
  have u {a : 𝔐.N} (h : a ≤ D) : a ≤ D + 2 * m := h.trans le_self_add
  have u' {a : 𝔐.N} (h : a ≤ m) : a ≤ D + 2 * m := h.trans (le_wit (D + m) (by ring))
  have up {a : 𝔐.N} (h : a ≤ D + 2 * m) : a ≤ D + 2 * m + 1 := h.trans le_self_add
  have fin {a : 𝔐.N} (h : a ≤ D + 2 * m + 1 + 1) : a ≤ D + 2 * hw R := h.trans (le_of_eq (by rw [hm]; ring))
  unfold nS1; split_ifs with b1 b2
  · exact fin (cons_node one_ne.symm (cons_node one_ne.symm i' hw_pz (u h2) (hw_en (u o))) (up (u h1)) hw_pz (hw_en (up (u o))))
  · exact fin (cons_kb (cons_kb i' (u h1) (by rw [hv_zero]; exact _root_.zero_le) _root_.zero_le) hw_pz (up (u' (dn (hw_lab R0 b2.1)))) (up (u h3)))
  · refine fin (le_trans ?_ le_self_add)
    rw [hw_cons]
    exact add_le_add_left (max_le i' (u' (dn (by rw [hw_ne R0]; exact add_le_add_left (le_max_right _ _) 1)))) 1

/-! ### The quotient -/

section
variable {S : LS 𝔐}
/-- **From the replaced box to the name**: P bounds the new parts. -/
theorem walk {F : 𝔐.N → 𝔐.N} (T : Tail S F t W) (h : Q S t W ≠ 0)
    (N : ∀ b r B, ht S (Q S) t W b → hw (pd (t1 b)) ≤ hw W → (lb b = 1 → hv (t2 b) ≤ hw W ∧ t3 b ≤ hw W) → (lb b ≠ 1 → hw (pd (t2 b)) ≤ hw W ∧ hw (pd (t3 b)) ≤ hw W) →
      hw r ≤ B → P + hw W ≤ B → hw (nx S (Q S) t W b r) ≤ B + 3) : hw (qq S t W) ≤ P + 2 * hw W + 3 := by
  rw [T.quo]
  have key : ∀ R, R ≤ W → hw R ≤ hw W → F R ≠ 0 → hw (pd (F R)) ≤ P + hw W + 3 + hw R := by
    refine strong1 (by have a : Fn fun v : Fin 1 → 𝔐.N => pd (F (v 0)) := by tdd [T.fn.app1]
                       rdd [T.fn.app1, fn_hw.app1, a]) fun R ih l le h => ?_
    by_cases R0 : R = 0
    · rw [R0, T.nil] at h; exact absurd rfl h
    have tr {a : 𝔐.N} (h : a + 1 ≤ hw R) : a ≤ hw W := (le_self_add.trans h).trans le
    by_cases g : ht S (Q S) t W (hd R)
    · rw [T.hit R l R0 g, pd_succ]
      exact (N _ _ _ g (tr (hw_p1 R0)) (fun l => ⟨tr (hw_lab R0 l), tr (hw_num R0 l)⟩) (fun l => ⟨tr (hw_p2 R0 l), tr (hw_p3 R0 l)⟩) ((tr (hw_tl R0)).trans le_add_self) le_rfl).trans le_self_add
    · obtain ⟨a, e⟩ := T.miss R l R0 g h
      rw [e, pd_succ]
      exact cons_same R0 (ih _ (tl_lt R0) ((tl_le R).trans l) (tr (hw_tl R0)) a)
  exact (key W le_rfl le_rfl (T.mem.mp h)).trans (le_of_eq (by ring))
/-- **The height of a quotient of a name.** -/
theorem hw_qq (hq : ∀ b L, S.mem b L → hv (S.quo b L) ≤ 16 * ((hv L + 1) * (wt b + 1))) (h : Wk t) (h0 : Q S t W ≠ 0) :
    hw (qq S t W) ≤ 40 * (hw W + 1) * (wt t * wt t) := by
  refine strong2 (R := fun t W => Wk t → Q S t W ≠ 0 → hw (qq S t W) ≤ 40 * (hw W + 1) * (wt t * wt t))
    (by rdd [sig_wk.ap1, (fn_Q S).app2, (fn_qq S).app2, fn_hw.app1, fn_wt.app1]) (fun t ih W h h0 => ?_) t W h h0
  by_cases tc : t = cc
  · rw [tc] at h0 ⊢; rw [qq_cc S ((Q_cc S _).mp h0), wt_cc]; exact (hw_qC W).trans (le_wit (40 * hw W + 39) (by ring))
  by_cases tn : t = atom 0
  · rw [tn] at h0 ⊢; rw [qq_a0 S ((Q_a0 S _).mp h0), wt_atom]; exact (hw_qN W).trans (le_wit (39 * hw W + 40) (by ring))
  obtain ⟨e, w1, w2⟩ := (wk_def.mp h).resolve_left tc |>.resolve_left tn
  have t0 : t ≠ 0 := by rw [e]; exact node_ne _ _ _ _
  have wtt : wt t = 1 + wt (t1 t) + wt (t2 t) + wt (t3 t) := by conv_lhs => rw [e, wt_node]
  obtain ⟨F, T⟩ := Cup.Box.tail_ex S t0 tc tn W
  -- a place with a quotient
  have P (x a v : 𝔐.N) (hx : Wk x) (l : x < t) (n : Q S x (pl W a) ≠ 0) (e : hw (pd a) ≤ hw W) (w : wt x ≤ v) :
      hw (pd (pd (Q S x (pl W a)))) ≤ 40 * (hw W + 1) * (v * v) :=
    (ih x l _ hx n).trans (mul_le _ _ _ _ (mul_le _ _ _ _ le_rfl (add_le_add_left (hw_pl e) 1)) (mul_le _ _ _ _ w w))
  rcases w2 with ⟨j1, k⟩ | ⟨j1, w2, w3⟩
  · -- t = k_b x
    have xw : Wk (lP t) ∧ wt (lP t) ≤ wt (t1 t) ∧ (t2 t ≠ L0 → Wk (t2 (t1 t)) ∧ wt (t2 (t1 t)) ≤ wt (t1 t)) := by
      have e1 : t1 t = fp (lP t) (t2 t) := by conv_lhs => rw [k, Kl, t1_node]
      by_cases b0 : t2 t = L0
      · have e2 : t1 t = lP t := by rw [e1, b0, fp_L0]
        rw [← e2]; exact ⟨w1, le_rfl, fun h => absurd b0 h⟩
      · rw [fp_ne b0] at e1
        have w1' := w1
        rw [e1] at w1' ⊢
        obtain ⟨-, a1, a2⟩ := (wk_def.mp w1').resolve_left (node_ne_atom _ _ _ _ _) |>.resolve_left (node_ne_atom _ _ _ _ _)
        rw [lb_node, t2_node, t3_node] at a2; rw [t1_node] at a1
        obtain ⟨-, a2, -⟩ := a2.resolve_left fun h => one_ne h.1.symm
        rw [t2_node, wt_node]
        exact ⟨a1, le_wit (1 + wt (NxE.Clo.tb (t2 t)) + wt (atom 0 : 𝔐.N)) (by ring), fun _ => ⟨a2, le_wit (1 + wt (lP t) + wt (atom 0 : 𝔐.N)) (by ring)⟩⟩
    obtain ⟨x1, x2, x3⟩ := xw
    have dt := dp_wt (t2 t)
    have b3 := wt_pos (t3 t)
    have cl : 40 * (hw W + 1) * (wt (t1 t) * wt (t1 t)) + 2 * hw W + 16 * ((hw W + 1) * (wt (t2 t) + 1)) + wt (t2 t) + 1 + 2 * hw W + 3 ≤ 40 * (hw W + 1) * (wt t * wt t) := by
      have : wt (t1 t) + wt (t2 t) + 2 ≤ wt t := by rw [wtt]; exact (add_le_add_right b3 _ |>.trans' (le_of_eq (by ring)) : wt (t1 t) + wt (t2 t) + 2 ≤ 1 + wt (t1 t) + wt (t2 t) + wt (t3 t))
      refine le_trans ?_ (mul_le _ _ _ _ le_rfl (mul_le _ _ _ _ this this))
      generalize wt (t1 t) = u; generalize wt (t2 t) = v; generalize hw W = g
      exact le_wit (40 * (g + 1) * (v * v + 2 * u * v + 4 * u) + 144 * g * v + 143 * v + 140 * g + 140) (by ring)
    refine (walk T h0 fun b r B g e1 e2 _ hr hB => ?_).trans cl
    obtain ⟨g0, g⟩ := g
    obtain ⟨a1, a2, a3⟩ : Q S (lP t) (pl W (t1 b)) ≠ 0 ∧ S.mem (t2 t) (t2 b) ∧ _ := (g.resolve_right fun h => h.1 j1).2
    obtain ⟨e2, e3⟩ := e2 (g0.trans j1)
    have hg := (le_add_self : hw W ≤ _).trans hB
    have o : (1 : 𝔐.N) ≤ B := le_trans (le_wit (40 * (hw W + 1) * (wt (t1 t) * wt (t1 t)) + 2 * hw W + 16 * ((hw W + 1) * (wt (t2 t) + 1)) + wt (t2 t) + hw W) (by ring)) hB
    have p1 := P (lP t) _ _ x1 (lP_lt t0) a1 e1 x2
    have p1' : hw (pd (pd (Q S (lP t) (pl W (t1 b))))) ≤ B := p1.trans (le_trans (le_wit (2 * hw W + 16 * ((hw W + 1) * (wt (t2 t) + 1)) + wt (t2 t) + 1 + hw W) (by ring)) hB)
    have p2 : hv (S.quo (t2 t) (t2 b)) ≤ B := ((hq _ _ a2).trans (mul_le _ _ _ _ le_rfl (mul_le _ _ _ _ (add_le_add_left e2 1) le_rfl))).trans (le_trans (le_wit (40 * (hw W + 1) * (wt (t1 t) * wt (t1 t)) + 2 * hw W + wt (t2 t) + 1 + hw W) (by ring)) hB)
    have p3 : dp (t2 t) + 1 ≤ B := dt.trans (le_trans (le_wit (40 * (hw W + 1) * (wt (t1 t) * wt (t1 t)) + 2 * hw W + 16 * ((hw W + 1) * (wt (t2 t) + 1)) + 1 + hw W) (by ring)) hB)
    have up {a : 𝔐.N} (n : 𝔐.N) (h : a ≤ B) : a ≤ B + n := h.trans le_self_add
    have up2 {a : 𝔐.N} (h : a ≤ B) : a ≤ B + 1 + 1 := (h.trans le_self_add).trans le_self_add
    rw [nx, if_pos j1]; split_ifs with K
    · -- the name N
      have pn : hw (pd (pN (Q S) t W)) ≤ B := by
        rw [K.2, pl_zero] at p1 p1'
        unfold pN; split_ifs with b0
        · exact p1'
        rw [pd_succ]
        obtain ⟨y1, y2⟩ := x3 b0
        refine (hw_nN (D := 40 * (hw W + 1) * (wt (t1 t) * wt (t1 t)) + wt (t2 t) + 1) le_add_self ?_ ?_ ?_ W).trans (le_trans (le_wit (16 * ((hw W + 1) * (wt (t2 t) + 1)) + hw W) (by ring)) hB)
        · rw [fst_pair]; exact p1.trans (le_wit (wt (t2 t) + 1) (by ring))
        · rw [snd_pair, fst_pair]
          by_cases q0 : Q S (t2 (t1 t)) W = 0
          · rw [q0, pd_zero]; exact hw_pz
          · have := P (t2 (t1 t)) 0 _ y1 ((Wob.t2_le _).trans_lt (t1_lt t0)) (by rwa [pl_zero]) hw_pz y2
            rw [pl_zero] at this; exact this.trans (le_wit (wt (t2 t) + 1) (by ring))
        · rw [snd_pair, snd_pair]; exact dt.trans (le_wit (40 * (hw W + 1) * (wt (t1 t) * wt (t1 t)) + 1) (by ring))
      exact (cons_kb (cons_kb hr pn (by rw [hv_zero]; exact _root_.zero_le) _root_.zero_le) hw_pz (up 1 p2) (up 1 (e3.trans hg))).trans (le_wit 1 (by ring))
    · exact (cons_kb (cons_kb (cons_kb hr p1' (e2.trans hg) (e3.trans hg)) (up 1 (e1.trans hg)) (up 1 (e2.trans hg)) (up 1 p3)) (up2 (e1.trans hg)) (up2 p2) (up2 (e3.trans hg))).trans (le_of_eq (by ring))
  · -- the other terms
    refine (walk (P := 40 * (hw W + 1) * ((wt (t1 t) + wt (t2 t) + wt (t3 t)) * (wt (t1 t) + wt (t2 t) + wt (t3 t)))) T h0 fun b r B g e1 _ e2 hr hB => ?_).trans ?_
    · obtain ⟨g0, g⟩ := g
      obtain ⟨a1, a2, a3⟩ := (g.resolve_left fun h => j1 h.1).2
      have b1 : lb b ≠ 1 := by rwa [g0]
      obtain ⟨e2, e3⟩ := e2 b1
      have hP := (le_self_add : _ ≤ _ + hw W).trans hB
      have hg := (le_add_self : hw W ≤ _).trans hB
      have p1 := (P _ _ _ w1 (t1_lt t0) a1 e1 (le_wit (wt (t2 t) + wt (t3 t)) (by ring))).trans hP
      have p2 := (P _ _ _ w2 (t2_lt t0) a2 e2 (le_wit (wt (t1 t) + wt (t3 t)) (by ring))).trans hP
      have p3 := (P _ _ _ w3 (t3_lt t0) a3 e3 (le_wit (wt (t1 t) + wt (t2 t)) (by ring))).trans hP
      have q1 := e1.trans hg; have q2 := e2.trans hg; have q3 := e3.trans hg
      -- one, two, three boxes
      have c1 {Y C : 𝔐.N} (l : B ≤ C) (h : hw Y ≤ C) : hw (cons (u1 (Q S) t W b) Y) ≤ C + 1 := by
        rw [u1]; exact cons_node b1 h (p1.trans l) (q2.trans l) (q3.trans l)
      have c2 {Y C : 𝔐.N} (l : B ≤ C) (h : hw Y ≤ C) : hw (cons (u2 (Q S) t W b) Y) ≤ C + 1 := by
        rw [u2]; exact cons_node b1 h (q1.trans l) (p2.trans l) (q3.trans l)
      have c3 {Y C : 𝔐.N} (l : B ≤ C) (h : hw Y ≤ C) : hw (cons (u3 (Q S) t W b) Y) ≤ C + 1 := by
        rw [u3]; exact cons_node b1 h (q1.trans l) (q2.trans l) (p3.trans l)
      rw [nx, if_neg j1]; split_ifs
      · exact (c3 le_rfl hr).trans (le_wit 2 (by ring))
      · exact (c1 le_self_add (c2 le_rfl hr)).trans (le_wit 1 (by ring))
      · exact (c1 (le_self_add.trans le_self_add) (c2 le_self_add (c3 le_rfl hr))).trans (le_of_eq (by ring))
    · rw [wtt, show 1 + wt (t1 t) + wt (t2 t) + wt (t3 t) = wt (t1 t) + wt (t2 t) + wt (t3 t) + 1 by ring]
      generalize wt (t1 t) + wt (t2 t) + wt (t3 t) = v
      exact le_wit (80 * (hw W + 1) * v + 38 * hw W + 37) (by ring)
end
/-- **The height of a quotient of a set of labels of the ranking.** -/
theorem hq_LL (b L : 𝔐.N) (h : (LL 𝔐).mem b L) : hv ((LL 𝔐).quo b L) ≤ 16 * ((hv L + 1) * (wt b + 1)) :=
  (hv_quo h).trans (mul_le _ _ _ _ le_rfl (mul_le _ _ _ _ le_rfl (add_le_add_left (hb_kt b) 1)))

end LogicUnity.CrossRepo.WeakBase.FinCod
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.hw_qq
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.hq_LL
