-- DRAFT, NOT CHECKED (2026-12-24, 21:22): no Lean run after the last changes. See ../NOTE.md, section 4.
import LogicUnity.CrossRepo.RoadWeakBaseCovUpBoxOk
import LogicUnity.CrossRepo.RoadWeakBaseCovUpEndCn

/-!
# WEAK BASE, the well-order for the covering, upper side: the first step

After `cover-order/PROOF.md`, section 4, Lemma 6 for W₀. In every model of RCA₀. The name `top` = W₀ is not good, as it has g[∗] and k[∗; E, ∞] at once; its quotients are.
* `mem_topq`: each term of `Cq` is in `top`.
* `nk_cons`, `ng_cons`, `nh_cons`: the numbers of the free boxes, along a list.
* `F_miss`, `F_hit`: the walk along a list, step by step.
* **`nm_first`**: `top`/t is a good name for each t in `Cq`. For t = g x: of kind 2, without g[∗]. For t = h x y: of kind 1. For t = f x y z: of kind 0. For t = k_b x: of kind 2, with L = E/b; its box k[N; E, ∞] holds a name of kind 1, or W₀/x.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b c d p q r s t u w x y z j L R W : 𝔐.N}
open RCA0 Ktc Kcn Ksw
open Wob (Mb at' mb_cons mb_nil pl pl_zero pl_succ pl_ne fr)
open NxE.Clo (Kl lP L0 lt_Kl lP_Kl t2_Kl fp fp_ne)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Labels of the boxes -/

theorem s1 : (1 : 𝔐.N) = sc 1 := (_root_.zero_add _).symm
theorem s2 : (1 + 1 : 𝔐.N) = sc 2 := congrArg (· + 1) s1
theorem s3 : (1 + 1 + 1 : 𝔐.N) = sc 3 := congrArg (· + 1) s2
theorem n21 : (1 + 1 : 𝔐.N) ≠ 1 := by rw [s2, s1]; exact sc_inj.not.mpr (by omega)
theorem n31 : (1 + 1 + 1 : 𝔐.N) ≠ 1 := by rw [s3, s1]; exact sc_inj.not.mpr (by omega)
theorem n32 : (1 + 1 + 1 : 𝔐.N) ≠ 1 + 1 := by rw [s3, s2]; exact sc_inj.not.mpr (by omega)
theorem n10 : (0 : 𝔐.N) ≠ 1 := one_ne.symm
theorem n41 : (sc 4 : 𝔐.N) ≠ 1 := by rw [s1]; exact sc_inj.not.mpr (by omega)
theorem n51 : (sc 5 : 𝔐.N) ≠ 1 := by rw [s1]; exact sc_inj.not.mpr (by omega)
theorem lb_box : lb (nc : 𝔐.N) = sc 4 ∧ lb (nn : 𝔐.N) = sc 5 ∧ lb (bg : 𝔐.N) = sc 3 ∧ lb (bh : 𝔐.N) = sc 0 ∧ lb (bf : 𝔐.N) = sc 2 := by
  refine ⟨by rw [nc, lb_node], by rw [nn, lb_node], by rw [bg, lb_node, s3], by rw [bh, lb_node]; rfl, by rw [bf, lb_node, s2]⟩
open Classical in
theorem fb_node (h : j ≠ 1) (p q r : 𝔐.N) : fb (node j p q r) = (if p = 0 then 1 else 0) + (if q = 0 then 1 else 0) + (if r = 0 then 1 else 0) := by
  rw [fb, if_neg (by rwa [lb_node]), fr, t1_node, t2_node, t3_node]
open Classical in
theorem fb_kb (p L d : 𝔐.N) : fb (kb p L d) = if p = 0 then 1 else 0 := by rw [fb, if_pos (lb_kb _ _ _), kb, t1_node]

/-! ### Counting along a list -/

theorem nk_cons (b R : 𝔐.N) : (Fk b → nk (cons b R) = nk R + 1) ∧ (¬ Fk b → nk (cons b R) = nk R) := by have := nk_ne (cons b R) (cons_ne _ _); rwa [hd_cons, tl_cons] at this
theorem ng_cons (b R : 𝔐.N) : (Fg b → ng (cons b R) = ng R + 1) ∧ (¬ Fg b → ng (cons b R) = ng R) := by have := ng_ne (cons b R) (cons_ne _ _); rwa [hd_cons, tl_cons] at this
theorem nh_cons (b R : 𝔐.N) : (fb b = 2 → nh (cons b R) = nh R + 1) ∧ (¬ fb b = 2 → nh (cons b R) = nh R) := by have := nh_ne (cons b R) (cons_ne _ _); rwa [hd_cons, tl_cons] at this
theorem n_nil : nk (0 : 𝔐.N) = 0 ∧ ng (0 : 𝔐.N) = 0 ∧ nh (0 : 𝔐.N) = 0 :=
  ⟨(cnt_ex sig_fk).choose_spec.2.1, (cnt_ex sig_fg).choose_spec.2.1, (cnt_ex (P := fun b : 𝔐.N => fb b = 2) (sig_fb 2)).choose_spec.2.1⟩

/-! ### The walk along a list -/

variable (S : LS 𝔐)
theorem le_c (b R : 𝔐.N) : R ≤ cons b R := by have := tl_le (cons b R); rwa [tl_cons] at this
section
variable {S} {F : 𝔐.N → 𝔐.N} (T : Tail S F t W)
include T
theorem F_miss (l : cons b R ≤ W) (e : lb b ≠ lb t) (h : F (cons b R) ≠ 0) : F R ≠ 0 ∧ F (cons b R) = cons b (pd (F R)) + 1 := by
  have := T.miss _ l (cons_ne _ _) (by rw [hd_cons]; exact fun g => e g.1) h
  rwa [tl_cons, hd_cons] at this
theorem F_hit (l : cons b R ≤ W) (g : ht S (Q S) t W b) : F (cons b R) = nx S (Q S) t W b R + 1 := by
  have := T.hit _ l (cons_ne _ _) (by rwa [hd_cons])
  rwa [tl_cons, hd_cons] at this
end
/-- **Each term of `Cq` is in `top`.** -/
theorem mem_topq (h : Cq t) : Q S t top ≠ 0 := by
  have n1 : Mb nn (top : 𝔐.N) := by simp [top, mb_cons]
  have e : Q S (atom 0) (pl top en) ≠ 0 := by rw [en, pl_succ, Q_a0]; exact mb_cons.mpr (.inl rfl)
  refine strong1 (R := fun t => Cq t → Q S t top ≠ 0) (by rdd [sig_cq.ap1, (fn_Q S).app2]) (fun t ih h => ?_) t h
  rcases cq_cases h with rfl | rfl | ⟨j, x, y, z, rfl, j1, jj, k3, k0, hx, hy, hz⟩ | ⟨x, b, rfl, hb, hx⟩
  · exact (Q_a0 S _).mpr n1
  · exact (Q_cc S _).mpr (by simp [top, mb_cons])
  · have i1 := ih _ (lt_node _ _ _ _).1 hx; have i2 := ih _ (lt_node _ _ _ _).2.1 hy; have i3 := ih _ (lt_node _ _ _ _).2.2 hz
    rcases jj with rfl | rfl | rfl
    · refine (Q_node S j1 _ _ _ _).mpr ⟨bh, by simp [top, mb_cons], ?_⟩
      simp only [bh, lb_node, t1_node, t2_node, t3_node, pl_zero]
      exact ⟨trivial, i1, i2, by rw [k0 rfl]; exact e⟩
    · refine (Q_node S j1 _ _ _ _).mpr ⟨bf, by simp [top, mb_cons], ?_⟩
      simp only [bf, lb_node, t1_node, t2_node, t3_node, pl_zero]
      exact ⟨trivial, i1, i2, i3⟩
    · refine (Q_node S j1 _ _ _ _).mpr ⟨bg, by simp [top, mb_cons], ?_⟩
      simp only [bg, lb_node, t1_node, t2_node, t3_node, pl_zero]
      exact ⟨trivial, by rw [(k3 rfl).1]; exact e, by rw [(k3 rfl).2]; exact e, i3⟩
  · refine (Q_Kl S _ _ _).mpr ⟨kb 0 0 0, by simp [top, mb_cons], lb_kb _ _ _, ?_⟩
    simp only [kb, t1_node, t2_node, t3_node, pl_zero]
    exact ⟨ih _ (lt_Kl _ _).1 hx, S.mem_zero _ hb, .inl rfl⟩

/-! ### The shapes of the quotients -/

theorem hb_node (h : j ≠ 1) (h1 : Pn S p) (h2 : Pn S q) (h3 : Pn S r) : Hb S (node j p q r) := by
  refine ⟨by rwa [t1_node], fun _ => by rwa [t2_node], fun _ => by rwa [t3_node], fun k => absurd (by rwa [lb_node] at k) h⟩
theorem hb_kb (h1 : Pn S p) (h2 : S.ok L) : Hb S (kb p L d) := by
  refine ⟨by rwa [kb, t1_node], fun k => absurd (lb_kb _ _ _) k, fun k => absurd (lb_kb _ _ _) k, fun _ => by rwa [kb, t2_node]⟩
theorem pn_en : Pn S en := by rw [en]; exact (pn_succ S).mpr (nm_nn S)
theorem pn_one : Pn S 1 := by rw [show (1 : 𝔐.N) = 0 + 1 from (_root_.zero_add _).symm]; exact (pn_succ S).mpr (nm_nil S)
theorem hb_nc : Hb S (nc : 𝔐.N) := hb_node S n41 (pn_one S) (pn_one S) (pn_one S)
theorem hb_bg : Hb S (bg : 𝔐.N) := hb_node S n31 (pn_en S) (pn_en S) (pn_zero S)
theorem hb_bh : Hb S (bh : 𝔐.N) := hb_node S n10 (pn_zero S) (pn_zero S) (pn_en S)
theorem hb_bf : Hb S (bf : 𝔐.N) := hb_node S n21 (pn_zero S) (pn_zero S) (pn_zero S)

theorem fb_bg : fb (bg : 𝔐.N) = 1 := fg_bg.2
theorem mb3 : mB V (bf : 𝔐.N) = gE 0 := fb3 fb_bf
/-- The values of A₃ and A₂ along a list, by the numbers of free places. -/
theorem A_no {i : ℕ} (l : i < 4) (h : fb b ≠ i) : A i (cons b R) = A i R := by classical rw [A_cons l, if_neg h]
theorem A3_f (h : A 3 R = 0) : A 3 (cons bf R) = cons (at' (gE 0)) 0 := by classical rw [A_cons (by omega), if_pos fb_bf, h, mb3, Wob.ins_nil]
theorem iv_1 (h : A 3 W = cons (at' (gE 0)) 0) (k : A 2 W = 0) : Iv W := fun _ => ⟨h, fun g => absurd k g⟩
theorem iv_0 (h : A 3 W = 0) : Iv W := fun g => absurd h g

/-- W₀/n. -/
theorem nm_n : Nm S (qN (top : 𝔐.N)) := by
  classical
  have e : qN (top : 𝔐.N) = cons nc (cons bf 0) := by
    obtain ⟨l1, l2, l3, l4, l5⟩ := lb_box (𝔐 := 𝔐)
    have g {b : 𝔐.N} (h : b ≠ nc) (k : lb b ≠ 1 + 1) (R : 𝔐.N) : qN (cons b R) = qN R := by rw [qN_cons, if_neg (by tauto)]
    have ne {b : 𝔐.N} (h : lb b ≠ sc 4) : b ≠ nc := fun e => h (by rw [e, l1])
    have a1 : lb (nn : 𝔐.N) ≠ sc 4 ∧ lb (nn : 𝔐.N) ≠ 1 + 1 := by rw [l2, s2]; exact ⟨sc_inj.not.mpr (by omega), sc_inj.not.mpr (by omega)⟩
    have a2 : lb (bg : 𝔐.N) ≠ sc 4 ∧ lb (bg : 𝔐.N) ≠ 1 + 1 := by rw [l3, s2]; exact ⟨sc_inj.not.mpr (by omega), sc_inj.not.mpr (by omega)⟩
    have a3 : lb (bh : 𝔐.N) ≠ sc 4 ∧ lb (bh : 𝔐.N) ≠ 1 + 1 := by rw [l4, s2]; exact ⟨sc_inj.not.mpr (by omega), sc_inj.not.mpr (by omega)⟩
    have a4 : lb (kb 0 0 0 : 𝔐.N) ≠ sc 4 ∧ lb (kb 0 0 0 : 𝔐.N) ≠ 1 + 1 := by rw [lb_kb, s2, s1]; exact ⟨sc_inj.not.mpr (by omega), sc_inj.not.mpr (by omega)⟩
    rw [top, qN_cons, if_pos (.inl rfl), g (ne a1.1) a1.2, g (ne a2.1) a2.2, g (ne a3.1) a3.2, qN_cons, if_pos (.inr (by rw [l5, s2])), g (ne a4.1) a4.2, qN_nil]
  rw [e]
  refine ⟨(he_cons S).mpr ⟨hb_nc S, (he_cons S).mpr ⟨hb_bf S, he_nil S⟩⟩, iv_1 ?_ ?_⟩
  · rw [A_no (by omega) (by rw [fb_nc]; omega)]; exact A3_f A_nil.2.2.2
  · rw [A_no (by omega) (by rw [fb_nc]; omega), A_no (by omega) (by rw [fb_bf]; omega)]; exact A_nil.2.2.1

/-! ### New boxes -/

theorem fH1 (p : 𝔐.N) : fb (node 0 (p + 1) 0 en) = 1 := by rw [fb_node n10]; simp [en_ne, one_ne]
theorem fH2 (p : 𝔐.N) : fb (node 0 0 (p + 1) en) = 1 := by rw [fb_node n10]; simp [en_ne, one_ne]
theorem fG (p : 𝔐.N) : fb (node (1 + 1 + 1) en en (p + 1)) = 0 := by rw [fb_node n31]; simp [en_ne, one_ne]
theorem fF1 (p : 𝔐.N) : fb (node (1 + 1) (p + 1) 0 0) = 2 := by rw [fb_node n21]; simp [one_ne]
theorem fF2 (p : 𝔐.N) : fb (node (1 + 1) 0 (p + 1) 0) = 2 := by rw [fb_node n21]; simp [one_ne]
theorem fF3 (p : 𝔐.N) : fb (node (1 + 1) 0 0 (p + 1)) = 2 := by rw [fb_node n21]; simp [one_ne]
theorem fK0 (L d : 𝔐.N) : fb (kb 0 L d) = 1 := by rw [fb_kb, if_pos rfl]
theorem fK1 (p L d : 𝔐.N) : fb (kb (p + 1) L d) = 0 := by rw [fb_kb, if_neg (succ_ne_zero _)]
theorem nFk (h : lb b ≠ 1) : ¬ Fk b := fun k => h k.1
theorem nFg (h : fb b ≠ 1) : ¬ Fg b := fun k => h k.2
theorem lbs : lb (nc : 𝔐.N) ≠ 1 ∧ lb (nn : 𝔐.N) ≠ 1 ∧ lb (bg : 𝔐.N) ≠ 1 ∧ lb (bh : 𝔐.N) ≠ 1 ∧ lb (bf : 𝔐.N) ≠ 1 := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := lb_box (𝔐 := 𝔐)
  rw [l1, l2, l3, l4, l5, s1]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact sc_inj.not.mpr (by omega)
theorem kL_no (h : ¬ Fk b) (R : 𝔐.N) : kL (cons b R) = kL R := by classical rw [kL_cons]; exact if_neg h
theorem kL_kb (L d R : 𝔐.N) : kL (cons (kb 0 L d) R) = L + 1 := by classical rw [kL_cons, if_pos ⟨lb_kb _ _ _, by rw [kb, t1_node]⟩, kb, t2_node]
theorem Fk_kb (L d : 𝔐.N) : Fk (kb 0 L d) := ⟨lb_kb _ _ _, by rw [kb, t1_node]⟩
theorem nFk_kb (p L d : 𝔐.N) : ¬ Fk (kb (p + 1) L d) := fun h => succ_ne_zero _ (by have := h.2; rwa [kb, t1_node] at this)
theorem nFg_kb (p L d : 𝔐.N) : ¬ Fg (kb p L d) := fun h => h.1 (lb_kb _ _ _)

/-- A name of kind 1: N for W₀. -/
theorem nm_N {q1 q2 : 𝔐.N} (h1 : Nm S q1) (h2 : Nm S q2) (r : 𝔐.N) : Nm S (nN (pair (q1 + 1) (pair (q2 + 1) r)) top) := by
  classical
  obtain ⟨l1, l2, l3, l4, l5⟩ := lbs (𝔐 := 𝔐)
  obtain ⟨m1, m2, m3, m4, m5⟩ := lb_box (𝔐 := 𝔐)
  have g {c b : 𝔐.N} (h : lb b ≠ sc 0) (k : lb b ≠ 1) (R : 𝔐.N) : nN c (cons b R) = cons b (nN c R) := by
    rw [nN_cons, nS1, if_neg (fun e => h (by rw [e, m4])), if_neg fun e => k e.1]
  have e : nN (pair (q1 + 1) (pair (q2 + 1) r)) top = cons nc (cons nn (cons bg (cons (node 0 (q1 + 1) 0 en) (cons (node 0 0 (q2 + 1) en) (cons bf (cons (kb 0 0 r) (cons (kb (q1 + 1) 0 0) 0))))))) := by
    have k6 : (kb 0 0 0 : 𝔐.N) ≠ bh := fun e => l4 (by rw [← e, lb_kb])
    rw [top, g (by rw [m1]; exact sc_inj.not.mpr (by omega)) l1, g (by rw [m2]; exact sc_inj.not.mpr (by omega)) l2, g (by rw [m3]; exact sc_inj.not.mpr (by omega)) l3, nN_cons, nS1, if_pos rfl,
      g (by rw [m5]; exact sc_inj.not.mpr (by omega)) l5, nN_cons, nS1, if_neg k6, if_pos (show lb (kb 0 0 0) = 1 ∧ t1 (kb 0 0 0) = 0 from Fk_kb 0 0), nN_nil]
    simp only [fst_pair, snd_pair, kb, t2_node]
  have p1 := (pn_succ S).mpr h1; have p2 := (pn_succ S).mpr h2
  rw [e]
  refine ⟨?_, iv_1 ?_ ?_⟩
  · simp only [he_cons, hb_nc S, hb_nn S, hb_bg S, hb_bf S, hb_node S n10 p1 (pn_zero S) (pn_en S), hb_node S n10 (pn_zero S) p2 (pn_en S), hb_kb S (pn_zero S) S.ok_zero, hb_kb S p1 S.ok_zero, he_nil S, true_and]
  · rw [A_no (by omega) (by rw [fb_nc]; omega), A_no (by omega) (by rw [fb_nn]; omega), A_no (by omega) (by rw [fb_bg]; omega), A_no (by omega) (by rw [fH1]; omega), A_no (by omega) (by rw [fH2]; omega)]
    refine A3_f ?_
    rw [A_no (by omega) (by rw [fK0]; omega), A_no (by omega) (by rw [fK1]; omega)]; exact A_nil.2.2.2
  · rw [A_no (by omega) (by rw [fb_nc]; omega), A_no (by omega) (by rw [fb_nn]; omega), A_no (by omega) (by rw [fb_bg]; omega), A_no (by omega) (by rw [fH1]; omega), A_no (by omega) (by rw [fH2]; omega),
      A_no (by omega) (by rw [fb_bf]; omega), A_no (by omega) (by rw [fK0]; omega), A_no (by omega) (by rw [fK1]; omega)]; exact A_nil.2.2.1

/-! ### The first step -/

theorem ht_node (h : j ≠ 1) (e : lb b = j) (h1 : Q S x (pl W (t1 b)) ≠ 0) (h2 : Q S y (pl W (t2 b)) ≠ 0) (h3 : Q S z (pl W (t3 b)) ≠ 0) : ht S (Q S) (node j x y z) W b :=
  ⟨by rw [lb_node, e], .inr ⟨by rwa [lb_node], by rwa [t1_node], by rwa [t2_node], by rwa [t3_node]⟩⟩
/-- **The quotients of W₀ are good names.** -/
theorem nm_first (h : Cq t) : Nm S (qq S t top) := by
  classical
  refine strong1 (R := fun t => Cq t → Nm S (qq S t top)) (by rdd [sig_cq.ap1, (sig_nm S).ap1, (fn_qq S).app2]) (fun t ih h => ?_) t h
  have M := mem_topq S h
  have ea : Q S (atom 0) (pl top en) ≠ 0 := by rw [en, pl_succ, Q_a0]; exact mb_cons.mpr (.inl rfl)
  by_cases tc : t = cc
  · rw [tc] at M ⊢
    rw [qq_cc S ((Q_cc S _).mp M), qC, if_pos (by simp [top, mb_cons])]; exact nm_nn S
  by_cases tn : t = atom 0
  · rw [tn] at M ⊢
    rw [qq_a0 S ((Q_a0 S _).mp M)]; exact nm_n S
  obtain ⟨F, T⟩ := tail_ex S (cq_ne h) tc tn top
  obtain ⟨t4, t5⟩ := lb_t h tc tn
  obtain ⟨m1, m2, m3, m4, m5⟩ := lb_box (𝔐 := 𝔐)
  obtain ⟨l1, l2, l3, l4, l5⟩ := lbs (𝔐 := 𝔐)
  -- the tails of the list
  obtain ⟨r5, e5⟩ : ∃ r : 𝔐.N, r = cons (kb 0 0 0) 0 := ⟨_, rfl⟩
  obtain ⟨r4, e4⟩ : ∃ r : 𝔐.N, r = cons bf r5 := ⟨_, rfl⟩
  obtain ⟨r3, e3⟩ : ∃ r : 𝔐.N, r = cons bh r4 := ⟨_, rfl⟩
  obtain ⟨r2, e2⟩ : ∃ r : 𝔐.N, r = cons bg r3 := ⟨_, rfl⟩
  obtain ⟨r1, e1⟩ : ∃ r : 𝔐.N, r = cons nn r2 := ⟨_, rfl⟩
  have e0 : (top : 𝔐.N) = cons nc r1 := by rw [e1, e2, e3, e4, e5]; rfl
  have L1 : r1 ≤ (top : 𝔐.N) := by rw [e0]; exact le_c _ _
  have L2 : r2 ≤ (top : 𝔐.N) := le_trans (by rw [e1]; exact le_c _ _) L1
  have L3 : r3 ≤ (top : 𝔐.N) := le_trans (by rw [e2]; exact le_c _ _) L2
  have L4 : r4 ≤ (top : 𝔐.N) := le_trans (by rw [e3]; exact le_c _ _) L3
  have L5 : r5 ≤ (top : 𝔐.N) := le_trans (by rw [e4]; exact le_c _ _) L4
  have M0 : F (cons nc r1) ≠ 0 := by rw [← e0]; exact T.mem.mp M
  obtain ⟨M1, E0⟩ := F_miss T e0.ge (by rw [m1]; exact t4.symm) M0
  rw [e1] at M1 L1
  obtain ⟨M2, E1⟩ := F_miss T L1 (by rw [m2]; exact t5.symm) M1
  have E : qq S t top = cons nc (cons nn (pd (F r2))) := by rw [T.quo, e0, E0, pd_succ, e1, E1, pd_succ]
  -- the sums A₃ and A₂ of the first two boxes
  have Z {i : ℕ} (l : i < 4) (i0 : i ≠ 0) (R : 𝔐.N) : A i (cons nc (cons nn R)) = A i R := by rw [A_no l (by rw [fb_nc]; exact i0.symm), A_no l (by rw [fb_nn]; exact i0.symm)]
  have H (R : 𝔐.N) (h : He S R) : He S (cons nc (cons nn R)) := (he_cons S).mpr ⟨hb_nc S, (he_cons S).mpr ⟨hb_nn S, h⟩⟩
  have PQ (x : 𝔐.N) (hx : Cq x) (l : x < t) : pd (Q S x top) = qq S x top + 1 ∧ Pn S (qq S x top + 1) := ⟨pd_Q S (cq_ne hx) (mem_topq S hx), (pn_succ S).mpr (ih x l hx)⟩
  rw [E]
  rcases cq_cases h with rfl | rfl | ⟨j, x, y, z, rfl, j1, jj, k3, k0, hx, hy, hz⟩ | ⟨x, b, rfl, hb, hx⟩
  · exact absurd rfl tn
  · exact absurd rfl tc
  · obtain ⟨l1', l2', l3'⟩ := lt_node j x y z
    obtain ⟨X1, X2⟩ := PQ x hx l1'; obtain ⟨Y1, Y2⟩ := PQ y hy l2'; obtain ⟨Z1, Z2⟩ := PQ z hz l3'
    have ix := mem_topq S hx; have iy := mem_topq S hy; have iz := mem_topq S hz
    have N1 : lb (node j x y z) ≠ 1 := by rwa [lb_node]
    rcases jj with rfl | rfl | rfl
    · -- h
      rw [e2] at M2 L2
      obtain ⟨M3, E2⟩ := F_miss T L2 (by rw [m3, lb_node]; exact sc_inj.not.mpr (by omega : ¬ 3 = 0)) M2
      have g : ht S (Q S) (node 0 x y z) top bh := ht_node S j1 (by rw [bh, lb_node]) (by rwa [bh, t1_node, pl_zero]) (by rwa [bh, t2_node, pl_zero]) (by rw [bh, t3_node, k0 rfl]; exact ea)
      have E3 := F_hit T (by rw [← e3]; exact L3) g
      have n3 : lb (node 0 x y z) ≠ 1 + 1 + 1 := by rw [lb_node]; exact (succ_ne_zero _).symm
      rw [nx, if_neg N1, if_neg n3, if_pos (lb_node _ _ _ _), u1, u2] at E3
      simp only [bh, lb_node, t1_node, t2_node, t3_node, pl_zero, X1, Y1] at E3
      rw [e2, E2, pd_succ, e3, bh, E3, pd_succ, e4, e5]
      refine ⟨H _ ?_, iv_1 ?_ ?_⟩
      · simp only [he_cons, hb_bg S, hb_bf S, hb_node S n10 X2 (pn_zero S) (pn_en S), hb_node S n10 (pn_zero S) Y2 (pn_en S), hb_kb S (pn_zero S) S.ok_zero, he_nil S, true_and]
      · rw [Z (by omega) (by omega), A_no (by omega) (by rw [fb_bg]; omega), A_no (by omega) (by rw [fH1]; omega), A_no (by omega) (by rw [fH2]; omega)]
        refine A3_f ?_
        rw [A_no (by omega) (by rw [fK0]; omega)]; exact A_nil.2.2.2
      · rw [Z (by omega) (by omega), A_no (by omega) (by rw [fb_bg]; omega), A_no (by omega) (by rw [fH1]; omega), A_no (by omega) (by rw [fH2]; omega), A_no (by omega) (by rw [fb_bf]; omega), A_no (by omega) (by rw [fK0]; omega)]
        exact A_nil.2.2.1
    · -- f
      rw [e2] at M2 L2
      obtain ⟨M3, E2⟩ := F_miss T L2 (by rw [m3, lb_node, s2]; exact sc_inj.not.mpr (by omega)) M2
      rw [e3] at M3 L3
      obtain ⟨M4, E3⟩ := F_miss T L3 (by rw [m4, lb_node, s2]; exact sc_inj.not.mpr (by omega)) M3
      have g : ht S (Q S) (node (1 + 1) x y z) top bf := ht_node S j1 (by rw [bf, lb_node]) (by rwa [bf, t1_node, pl_zero]) (by rwa [bf, t2_node, pl_zero]) (by rwa [bf, t3_node, pl_zero])
      have E4 := F_hit T (by rw [← e4]; exact L4) g
      have n3 : lb (node (1 + 1) x y z) ≠ 1 + 1 + 1 := by rw [lb_node]; exact n32.symm
      have n0 : lb (node (1 + 1) x y z) ≠ 0 := by rw [lb_node]; exact succ_ne_zero _
      rw [nx, if_neg N1, if_neg n3, if_neg n0, u1, u2, u3] at E4
      simp only [bf, lb_node, t1_node, t2_node, t3_node, pl_zero, X1, Y1, Z1] at E4
      rw [e2, E2, pd_succ, e3, E3, pd_succ, e4, bf, E4, pd_succ, e5]
      refine ⟨H _ ?_, iv_0 ?_⟩
      · simp only [he_cons, hb_bg S, hb_bh S, hb_node S n21 X2 (pn_zero S) (pn_zero S), hb_node S n21 (pn_zero S) Y2 (pn_zero S), hb_node S n21 (pn_zero S) (pn_zero S) Z2, hb_kb S (pn_zero S) S.ok_zero, he_nil S, true_and]
      · rw [Z (by omega) (by omega), A_no (by omega) (by rw [fb_bg]; omega), A_no (by omega) (by rw [fb_bh]; omega), A_no (by omega) (by rw [fF1]; omega), A_no (by omega) (by rw [fF2]; omega), A_no (by omega) (by rw [fF3]; omega), A_no (by omega) (by rw [fK0]; omega)]
        exact A_nil.2.2.2
    · -- g
      have g : ht S (Q S) (node (1 + 1 + 1) x y z) top bg := ht_node S j1 (by rw [bg, lb_node]) (by rw [bg, t1_node, (k3 rfl).1]; exact ea) (by rw [bg, t2_node, (k3 rfl).2]; exact ea) (by rwa [bg, t3_node, pl_zero])
      have E2 := F_hit T (by rw [← e2]; exact L2) g
      rw [nx, if_neg N1, if_pos (lb_node _ _ _ _), u3] at E2
      simp only [bg, lb_node, t1_node, t2_node, t3_node, pl_zero, Z1] at E2
      rw [e2, bg, E2, pd_succ, e3, e4, e5]
      set G := node (1 + 1 + 1) en en (qq S z top + 1) with hG
      have lG : lb G ≠ 1 := by rw [hG, lb_node]; exact n31
      have fG' : fb G = 0 := fG _
      refine ⟨H _ ?_, fun _ => ⟨?_, fun _ => ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, .inl ?_⟩⟩⟩
      · simp only [hG, he_cons, hb_bh S, hb_bf S, hb_node S n31 (pn_en S) (pn_en S) Z2, hb_kb S (pn_zero S) S.ok_zero, he_nil S, true_and]
      · rw [Z (by omega) (by omega), A_no (by omega) (by rw [fG']; omega), A_no (by omega) (by rw [fb_bh]; omega)]
        refine A3_f ?_
        rw [A_no (by omega) (by rw [fK0]; omega)]; exact A_nil.2.2.2
      · simp [mb_cons]
      · simp [mb_cons]
      · simp [mb_cons]
      · simp [mb_cons]
      · simp [mb_cons]
      · rw [(nh_cons _ _).2 (by rw [fb_nc]; omega), (nh_cons _ _).2 (by rw [fb_nn]; omega), (nh_cons _ _).2 (by rw [fG']; omega), (nh_cons _ _).1 fb_bh, (nh_cons _ _).2 (by rw [fb_bf]; omega), (nh_cons _ _).2 (by rw [fK0]; omega), n_nil.2.2, _root_.zero_add]
      · rw [(nk_cons _ _).2 (nFk l1), (nk_cons _ _).2 (nFk l2), (nk_cons _ _).2 (nFk lG), (nk_cons _ _).2 (nFk l4), (nk_cons _ _).2 (nFk l5), (nk_cons _ _).1 (Fk_kb _ _), n_nil.1, _root_.zero_add]
      · rw [kL_no (nFk l1), kL_no (nFk l2), kL_no (nFk lG), kL_no (nFk l4), kL_no (nFk l5), kL_kb, pd_succ]; simp [mb_cons]
      · rw [(ng_cons _ _).2 (nFg (by rw [fb_nc]; omega)), (ng_cons _ _).2 (nFg (by rw [fb_nn]; omega)), (ng_cons _ _).2 (nFg (by rw [fG']; omega)), (ng_cons _ _).2 (nFg (by rw [fb_bh]; omega)), (ng_cons _ _).2 (nFg (by rw [fb_bf]; omega)),
          (ng_cons _ _).2 (nFg_kb _ _ _), n_nil.2.1]
  · -- k
    have lt : lb (Kl x b) = 1 := lb_Kl' _ _
    have ix := mem_topq S hx
    have K : K2 (top : 𝔐.N) := by refine ⟨?_, ?_, ?_⟩ <;> simp [top, mb_cons]
    rw [e2] at M2 L2
    obtain ⟨M3, E2⟩ := F_miss T L2 (by rw [lt]; exact l3) M2
    rw [e3] at M3 L3
    obtain ⟨M4, E3⟩ := F_miss T L3 (by rw [lt]; exact l4) M3
    rw [e4] at M4 L4
    obtain ⟨M5, E4⟩ := F_miss T L4 (by rw [lt]; exact l5) M4
    have hz : t1 (kb 0 0 0 : 𝔐.N) = 0 ∧ t2 (kb 0 0 0 : 𝔐.N) = 0 ∧ t3 (kb 0 0 0 : 𝔐.N) = 0 := by simp only [kb, t1_node, t2_node, t3_node, and_self]
    have g : ht S (Q S) (Kl x b) top (kb 0 0 0) := ⟨by rw [lt, lb_kb], .inl ⟨lt, by rwa [lP_Kl, hz.1, pl_zero], by rw [t2_Kl, hz.2.1]; exact S.mem_zero _ hb, .inl hz.2.2⟩⟩
    have E5 := F_hit T (by rw [← e5]; exact L5) g
    rw [nx, if_pos lt, if_pos ⟨K, hz.1⟩, t2_Kl, hz.2.1, hz.2.2] at E5
    -- the place of N
    obtain ⟨m, em, hm⟩ : ∃ m, pN (Q S) (Kl x b) top = m + 1 ∧ Nm S m := by
      have px := (PQ x hx (lt_Kl _ _).1).1
      have nx' := ih x (lt_Kl _ _).1 hx
      by_cases b0 : b = L0
      · exact ⟨_, by rw [pN, t2_Kl, if_pos b0, lP_Kl, px], nx'⟩
      · have tl : t2 (t1 (Kl x b)) = NxE.Clo.tb b := by rw [Kl, t1_node, fp_ne b0, t2_node]
        have l : NxE.Clo.tb b < Kl x b := by rw [← tl]; exact (Wob.t2_le _).trans_lt (t1_lt (cq_ne h))
        have pt := (PQ _ (cq_tb hb) l).1
        exact ⟨_, by rw [pN, t2_Kl, if_neg b0, lP_Kl, tl, px, pt], nm_N S nx' (ih _ l (cq_tb hb)) _⟩
    have q0 := S.ok_quo b 0 hb S.ok_zero (S.mem_zero _ hb)
    have qn : S.quo b 0 ≠ 0 := fun e => by have := S.val_lt b 0 hb S.ok_zero (S.mem_zero _ hb); rw [e, cE_refl] at this; exact absurd this (by simp)
    rw [e2, E2, pd_succ, e3, E3, pd_succ, e4, E4, pd_succ, e5, E5, pd_succ, em]
    have pm := (pn_succ S).mpr hm
    refine ⟨H _ ?_, fun _ => ⟨?_, fun _ => ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, .inr ⟨?_, ?_, ?_⟩⟩⟩⟩
    · simp only [he_cons, hb_bg S, hb_bh S, hb_bf S, hb_kb S (pn_zero S) q0, hb_kb S pm S.ok_zero, he_nil S, true_and]
    · rw [Z (by omega) (by omega), A_no (by omega) (by rw [fb_bg]; omega), A_no (by omega) (by rw [fb_bh]; omega)]
      refine A3_f ?_
      rw [A_no (by omega) (by rw [fK0]; omega), A_no (by omega) (by rw [fK1]; omega)]; exact A_nil.2.2.2
    · simp [mb_cons]
    · simp [mb_cons]
    · simp [mb_cons]
    · simp [mb_cons]
    · simp [mb_cons]
    · rw [(nh_cons _ _).2 (by rw [fb_nc]; omega), (nh_cons _ _).2 (by rw [fb_nn]; omega), (nh_cons _ _).2 (by rw [fb_bg]; omega), (nh_cons _ _).1 fb_bh, (nh_cons _ _).2 (by rw [fb_bf]; omega), (nh_cons _ _).2 (by rw [fK0]; omega),
        (nh_cons _ _).2 (by rw [fK1]; omega), n_nil.2.2, _root_.zero_add]
    · rw [(nk_cons _ _).2 (nFk l1), (nk_cons _ _).2 (nFk l2), (nk_cons _ _).2 (nFk l3), (nk_cons _ _).2 (nFk l4), (nk_cons _ _).2 (nFk l5), (nk_cons _ _).1 (Fk_kb _ _), (nk_cons _ _).2 (nFk_kb _ _ _), n_nil.1, _root_.zero_add]
    · rw [kL_no (nFk l1), kL_no (nFk l2), kL_no (nFk l3), kL_no (nFk l4), kL_no (nFk l5), kL_kb, pd_succ]; simp [mb_cons]
    · rw [(ng_cons _ _).2 (nFg (by rw [fb_nc]; omega)), (ng_cons _ _).2 (nFg (by rw [fb_nn]; omega)), (ng_cons _ _).1 fg_bg, (ng_cons _ _).2 (nFg (by rw [fb_bh]; omega)), (ng_cons _ _).2 (nFg (by rw [fb_bf]; omega)),
        (ng_cons _ _).2 (nFg_kb _ _ _), (ng_cons _ _).2 (nFg_kb _ _ _), n_nil.2.1, _root_.zero_add]
    · simp [mb_cons]
    · rw [kL_no (nFk l1), kL_no (nFk l2), kL_no (nFk l3), kL_no (nFk l4), kL_no (nFk l5), kL_kb, pd_succ]; exact qn

end LogicUnity.CrossRepo.WeakBase.Cup.Box
