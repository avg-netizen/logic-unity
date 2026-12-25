import LogicUnity.CrossRepo.RoadWeakBaseGamUpBoxKeep
import LogicUnity.CrossRepo.RoadWeakBaseGamUpNm

/-!
# WEAK BASE, the well-order for the covering of all recognized tapes, upper side: the first step

After `nt-order/PROOF.md`, section 4. In every model of RCA₀. Made by script from `RoadWeakBaseCovUpBoxTop`. The name `top` = W₀ is not good, as it has g[∗] and k[∗; Lab] at once; its quotients are.
* `nk_cons`, `ng_cons`, `nh_cons`: the numbers of the free boxes, along a list.
* `F_miss`, `F_hit`: the walk along a list, step by step.
* **`nm_first`**: `top`/t is a good name for each term t other than c. For t = g x: of kind 2, without g[∗]. For t = h x y: of kind 1. For t = f x y z: of kind 0. For t = k(x, b): of kind 2, with L = Lab/b. (`top`/c is the empty name.)
-/

namespace LogicUnity.CrossRepo.WeakBase.Gup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] [LS 𝔐] {a b c d p q r s t u w x y z j L R W : 𝔐.N}
open RCA0 Ktc Kcn Ksw
open Cup (sc sc_inj)
open Wob (Mb at' mb_cons mb_nil pl pl_zero pl_succ pl_ne fr)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Labels of the boxes -/

theorem s1 : (1 : 𝔐.N) = sc 1 := (_root_.zero_add _).symm
theorem s2 : (1 + 1 : 𝔐.N) = sc 2 := congrArg (· + 1) s1
theorem s3 : (1 + 1 + 1 : 𝔐.N) = sc 3 := congrArg (· + 1) s2
theorem n32 : (1 + 1 + 1 : 𝔐.N) ≠ 1 + 1 := by rw [s3, s2]; exact sc_inj.not.mpr (by omega)
theorem n10 : (0 : 𝔐.N) ≠ 1 := one_ne.symm
theorem n41 : (sc 4 : 𝔐.N) ≠ 1 := by rw [s1]; exact sc_inj.not.mpr (by omega)
theorem lb_box : lb (nc : 𝔐.N) = sc 4 ∧ lb (bg : 𝔐.N) = sc 3 ∧ lb (bh : 𝔐.N) = sc 0 ∧ lb (bf : 𝔐.N) = sc 2 := by
  refine ⟨by rw [nc, lb_node], by rw [bg, lb_node, s3], by rw [bh, lb_node]; rfl, by rw [bf, lb_node, s2]⟩
open Classical in
theorem fb_node (h : j ≠ 1) (p q r : 𝔐.N) : fb (node j p q r) = (if p = 0 then 1 else 0) + (if q = 0 then 1 else 0) + (if r = 0 then 1 else 0) := by
  rw [fb, if_neg (by rwa [lb_node]), fr, t1_node, t2_node, t3_node]
open Classical in
theorem fb_kb (p L : 𝔐.N) : fb (kb p L) = if p = 0 then 1 else 0 := by rw [fb, if_pos (lb_kb _ _), kb, t1_node]

/-! ### Counting along a list -/

theorem nk_cons (b R : 𝔐.N) : (Fk b → nk (cons b R) = nk R + 1) ∧ (¬ Fk b → nk (cons b R) = nk R) := by have := nk_ne (cons b R) (cons_ne _ _); rwa [hd_cons, tl_cons] at this
theorem ng_cons (b R : 𝔐.N) : (Fg b → ng (cons b R) = ng R + 1) ∧ (¬ Fg b → ng (cons b R) = ng R) := by have := ng_ne (cons b R) (cons_ne _ _); rwa [hd_cons, tl_cons] at this
theorem nh_cons (b R : 𝔐.N) : (fb b = 2 → nh (cons b R) = nh R + 1) ∧ (¬ fb b = 2 → nh (cons b R) = nh R) := by have := nh_ne (cons b R) (cons_ne _ _); rwa [hd_cons, tl_cons] at this
theorem n_nil : nk (0 : 𝔐.N) = 0 ∧ ng (0 : 𝔐.N) = 0 ∧ nh (0 : 𝔐.N) = 0 :=
  ⟨(cnt_ex sig_fk).choose_spec.2.1, (cnt_ex sig_fg).choose_spec.2.1, (cnt_ex (P := fun b : 𝔐.N => fb b = 2) (sig_fb 2)).choose_spec.2.1⟩

/-! ### The walk along a list -/

theorem le_c (b R : 𝔐.N) : R ≤ cons b R := by have := tl_le (cons b R); rwa [tl_cons] at this
section
variable {F : 𝔐.N → 𝔐.N} (T : Tail F t W)
include T
theorem F_miss (l : cons b R ≤ W) (e : lb b ≠ lb t) (h : F (cons b R) ≠ 0) : F R ≠ 0 ∧ F (cons b R) = cons b (pd (F R)) + 1 := by
  have := T.miss _ l (cons_ne _ _) (by rw [hd_cons]; exact fun g => e g.1) h
  rwa [tl_cons, hd_cons] at this
theorem F_hit (l : cons b R ≤ W) (g : ht Q t W b) : F (cons b R) = nx Q t W b R + 1 := by
  have := T.hit _ l (cons_ne _ _) (by rwa [hd_cons])
  rwa [tl_cons, hd_cons] at this
end
/-! ### The shapes of the quotients -/

theorem hb_node (h : j ≠ 1) (h1 : Pn p) (h2 : Pn q) (h3 : Pn r) : Hb (node j p q r) := by
  refine ⟨by rwa [t1_node], fun _ => by rwa [t2_node], fun _ => by rwa [t3_node], fun k => absurd (by rwa [lb_node] at k) h⟩
theorem hb_kb (h1 : Pn p) (h2 : LS.ok L) : Hb (kb p L) := by
  refine ⟨by rwa [kb, t1_node], fun k => absurd (lb_kb _ _) k, fun k => absurd (lb_kb _ _) k, fun _ => by rwa [kb, t2_node]⟩
theorem pn_one : Pn (1 : 𝔐.N) := by rw [show (1 : 𝔐.N) = 0 + 1 from (_root_.zero_add _).symm]; exact pn_succ.mpr nm_nil
theorem hb_nc : Hb (nc : 𝔐.N) := hb_node n41 pn_one pn_one pn_one
theorem fb_bg : fb (bg : 𝔐.N) = 1 := fg_bg.2
theorem lb_f : lb (bf : 𝔐.N) ≠ 1 := by rw [bf, lb_node]; exact n21
theorem fb_f3 : fb (bf : 𝔐.N) = 3 := by rw [fb, if_neg lb_f]; simp [fr, bf]
theorem mb3 : mB V (bf : 𝔐.N) = gE 0 := by rw [mB, mS, if_neg lb_f]; simp [Wob.mu, Wob.ad, bf]
/-- The values of A₃ and A₂ along a list, by the numbers of free places. -/
theorem A_no {i : ℕ} (l : i < 4) (h : fb b ≠ i) : A i (cons b R) = A i R := by classical rw [A_cons l, if_neg h]
theorem A3_f (h : A 3 R = 0) : A 3 (cons bf R) = cons (at' (gE 0)) 0 := by classical rw [A_cons (by omega), if_pos fb_f3, h, mb3, Wob.ins_nil]
theorem iv_1 (h : A 3 W = cons (at' (gE 0)) 0) (k : A 2 W = 0) : Iv W := fun _ => ⟨h, fun g => absurd k g⟩
theorem iv_0 (h : A 3 W = 0) : Iv W := fun g => absurd h g
theorem nm_c : Nm (cons nc 0 : 𝔐.N) := by
  refine ⟨he_cons.mpr ⟨hb_nc, he_nil⟩, iv_0 ?_⟩
  rw [A_no (by omega) (by rw [fb_nc]; omega)]; exact A_nil.2.2.2
theorem pn_en : Pn (en : 𝔐.N) := by rw [en]; exact pn_succ.mpr nm_c
theorem hb_bg : Hb (bg : 𝔐.N) := hb_node n31 pn_en pn_en pn_zero
theorem hb_bh : Hb (bh : 𝔐.N) := hb_node n10 pn_zero pn_zero pn_en
theorem hb_bf : Hb (bf : 𝔐.N) := hb_node n21 pn_zero pn_zero pn_zero

/-! ### New boxes -/

theorem fH1 (p : 𝔐.N) : fb (node 0 (p + 1) 0 en) = 1 := by rw [fb_node n10]; simp [en_ne, one_ne]
theorem fH2 (p : 𝔐.N) : fb (node 0 0 (p + 1) en) = 1 := by rw [fb_node n10]; simp [en_ne, one_ne]
theorem fG (p : 𝔐.N) : fb (node (1 + 1 + 1) en en (p + 1)) = 0 := by rw [fb_node n31]; simp [en_ne, one_ne]
theorem fF1 (p : 𝔐.N) : fb (node (1 + 1) (p + 1) 0 0) = 2 := by rw [fb_node n21]; simp [one_ne]
theorem fF2 (p : 𝔐.N) : fb (node (1 + 1) 0 (p + 1) 0) = 2 := by rw [fb_node n21]; simp [one_ne]
theorem fF3 (p : 𝔐.N) : fb (node (1 + 1) 0 0 (p + 1)) = 2 := by rw [fb_node n21]; simp [one_ne]
theorem fK0 (L : 𝔐.N) : fb (kb 0 L) = 1 := by rw [fb_kb, if_pos rfl]
theorem fK1 (p L : 𝔐.N) : fb (kb (p + 1) L) = 0 := by rw [fb_kb, if_neg (succ_ne_zero _)]
theorem nFk (h : lb b ≠ 1) : ¬ Fk b := fun k => h k.1
theorem nFg (h : fb b ≠ 1) : ¬ Fg b := fun k => h k.2
theorem lbs : lb (nc : 𝔐.N) ≠ 1 ∧ lb (bg : 𝔐.N) ≠ 1 ∧ lb (bh : 𝔐.N) ≠ 1 ∧ lb (bf : 𝔐.N) ≠ 1 := by
  obtain ⟨l1, l3, l4, l5⟩ := lb_box (𝔐 := 𝔐)
  rw [l1, l3, l4, l5, s1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> exact sc_inj.not.mpr (by omega)
theorem kL_no (h : ¬ Fk b) (R : 𝔐.N) : kL (cons b R) = kL R := by classical rw [kL_cons]; exact if_neg h
theorem kL_kb (L R : 𝔐.N) : kL (cons (kb 0 L) R) = L + 1 := by classical rw [kL_cons, if_pos ⟨lb_kb _ _, by rw [kb, t1_node]⟩, kb, t2_node]
theorem Fk_kb (L : 𝔐.N) : Fk (kb 0 L) := ⟨lb_kb _ _, by rw [kb, t1_node]⟩
theorem nFk_kb (p L : 𝔐.N) : ¬ Fk (kb (p + 1) L) := fun h => succ_ne_zero _ (by have := h.2; rwa [kb, t1_node] at this)
theorem nFg_kb (p L : 𝔐.N) : ¬ Fg (kb p L) := fun h => h.1 (lb_kb _ _)

/-! ### The first step -/

theorem ht_node (h : j ≠ 1) (e : lb b = j) (h1 : Q x (pl W (t1 b)) ≠ 0) (h2 : Q y (pl W (t2 b)) ≠ 0) (h3 : Q z (pl W (t3 b)) ≠ 0) : ht Q (node j x y z) W b :=
  ⟨by rw [lb_node, e], .inr ⟨by rwa [lb_node], by rwa [t1_node], by rwa [t2_node], by rwa [t3_node]⟩⟩
/-- **The quotients of W₀ are good names.** -/
theorem nm_first (h : Nt t) (tc : t ≠ cc) : Nm (qq t top) := by
  classical
  refine strong1 (R := fun t => Nt t → t ≠ cc → Nm (qq t top)) (by rdd [sig_nt.ap1, sig_nm.ap1, fn_qq.app2]) (fun t ih h tc => ?_) t h tc
  have M := mem_top h
  have ea : Q cc (pl top en : 𝔐.N) ≠ 0 := by rw [en, pl_succ, Q_cc]; exact mb_cons.mpr (.inl rfl)
  obtain ⟨F, T⟩ := tail_ex (nt_ne h) tc top
  have t4 := lb_t h tc
  obtain ⟨m1, m3, m4, m5⟩ := lb_box (𝔐 := 𝔐)
  obtain ⟨l1, l3, l4, l5⟩ := lbs (𝔐 := 𝔐)
  -- the tails of the list
  obtain ⟨r5, e5⟩ : ∃ r : 𝔐.N, r = cons (kb 0 0) 0 := ⟨_, rfl⟩
  obtain ⟨r4, e4⟩ : ∃ r : 𝔐.N, r = cons bf r5 := ⟨_, rfl⟩
  obtain ⟨r3, e3⟩ : ∃ r : 𝔐.N, r = cons bh r4 := ⟨_, rfl⟩
  obtain ⟨r2, e2⟩ : ∃ r : 𝔐.N, r = cons bg r3 := ⟨_, rfl⟩
  have e0 : (top : 𝔐.N) = cons nc r2 := by rw [e2, e3, e4, e5]; rfl
  have L2 : r2 ≤ (top : 𝔐.N) := by rw [e0]; exact le_c _ _
  have L3 : r3 ≤ (top : 𝔐.N) := le_trans (by rw [e2]; exact le_c _ _) L2
  have L4 : r4 ≤ (top : 𝔐.N) := le_trans (by rw [e3]; exact le_c _ _) L3
  have L5 : r5 ≤ (top : 𝔐.N) := le_trans (by rw [e4]; exact le_c _ _) L4
  have M0 : F (cons nc r2) ≠ 0 := by rw [← e0]; exact T.mem.mp M
  obtain ⟨M2, E0⟩ := F_miss T e0.ge (by rw [m1]; exact t4.symm) M0
  have E : qq t top = cons nc (pd (F r2)) := by rw [T.quo, e0, E0, pd_succ]
  -- the sums A₃ and A₂ of the first two boxes
  have Z {i : ℕ} (l : i < 4) (i0 : i ≠ 0) (R : 𝔐.N) : A i (cons nc R) = A i R := by rw [A_no l (by rw [fb_nc]; exact i0.symm)]
  have H (R : 𝔐.N) (h : He R) : He (cons nc R) := he_cons.mpr ⟨hb_nc, h⟩
  have PQ (x : 𝔐.N) (hx : Nt x) (l : x < t) : pd (Q x top) = qq x top + 1 ∧ Pn (qq x top + 1) := by
    refine ⟨pd_Q (nt_ne hx) (mem_top hx), pn_succ.mpr ?_⟩
    by_cases xc : x = cc
    · rw [xc, qq_cc (by simp [top, mb_cons])]; exact nm_nil
    · exact ih x l hx xc
  rw [E]
  rcases nt_shape h with rfl | ⟨j, x, y, z, rfl, j1, jj, k3, k0, hx, hy, hz⟩ | ⟨x, b, rfl, hb, hx⟩
  · exact absurd rfl tc
  · obtain ⟨l1', l2', l3'⟩ := lt_node j x y z
    obtain ⟨X1, X2⟩ := PQ x hx l1'; obtain ⟨Y1, Y2⟩ := PQ y hy l2'; obtain ⟨Z1, Z2⟩ := PQ z hz l3'
    have ix := mem_top hx; have iy := mem_top hy; have iz := mem_top hz
    have N1 : lb (node j x y z) ≠ 1 := by rwa [lb_node]
    rcases jj with rfl | rfl | rfl
    · -- h
      rw [e2] at M2 L2
      obtain ⟨M3, E2⟩ := F_miss T L2 (by rw [m3, lb_node]; exact sc_inj.not.mpr (by omega : ¬ 3 = 0)) M2
      have g : ht Q (node 0 x y z) top bh := ht_node j1 (by rw [bh, lb_node]) (by rwa [bh, t1_node, pl_zero]) (by rwa [bh, t2_node, pl_zero]) (by rw [bh, t3_node, k0 rfl]; exact ea)
      have E3 := F_hit T (by rw [← e3]; exact L3) g
      have n3 : lb (node 0 x y z) ≠ 1 + 1 + 1 := by rw [lb_node]; exact (succ_ne_zero _).symm
      rw [nx, if_neg N1, if_neg n3, if_pos (lb_node _ _ _ _), u1, u2] at E3
      simp only [bh, lb_node, t1_node, t2_node, t3_node, pl_zero, X1, Y1] at E3
      rw [e2, E2, pd_succ, e3, bh, E3, pd_succ, e4, e5]
      refine ⟨H _ ?_, iv_1 ?_ ?_⟩
      · simp only [he_cons, hb_bg, hb_bf, hb_node n10 X2 pn_zero pn_en, hb_node n10 pn_zero Y2 pn_en, hb_kb pn_zero LS.ok_zero, he_nil, true_and]
      · rw [Z (by omega) (by omega), A_no (by omega) (by rw [fb_bg]; omega), A_no (by omega) (by rw [fH1]; omega), A_no (by omega) (by rw [fH2]; omega)]
        refine A3_f ?_
        rw [A_no (by omega) (by rw [fK0]; omega)]; exact A_nil.2.2.2
      · rw [Z (by omega) (by omega), A_no (by omega) (by rw [fb_bg]; omega), A_no (by omega) (by rw [fH1]; omega), A_no (by omega) (by rw [fH2]; omega), A_no (by omega) (by rw [fb_f3]; omega), A_no (by omega) (by rw [fK0]; omega)]
        exact A_nil.2.2.1
    · -- f
      rw [e2] at M2 L2
      obtain ⟨M3, E2⟩ := F_miss T L2 (by rw [m3, lb_node, s2]; exact sc_inj.not.mpr (by omega)) M2
      rw [e3] at M3 L3
      obtain ⟨M4, E3⟩ := F_miss T L3 (by rw [m4, lb_node, s2]; exact sc_inj.not.mpr (by omega)) M3
      have g : ht Q (node (1 + 1) x y z) top bf := ht_node j1 (by rw [bf, lb_node]) (by rwa [bf, t1_node, pl_zero]) (by rwa [bf, t2_node, pl_zero]) (by rwa [bf, t3_node, pl_zero])
      have E4 := F_hit T (by rw [← e4]; exact L4) g
      have n3 : lb (node (1 + 1) x y z) ≠ 1 + 1 + 1 := by rw [lb_node]; exact n32.symm
      have n0 : lb (node (1 + 1) x y z) ≠ 0 := by rw [lb_node]; exact succ_ne_zero _
      rw [nx, if_neg N1, if_neg n3, if_neg n0, u1, u2, u3] at E4
      simp only [bf, lb_node, t1_node, t2_node, t3_node, pl_zero, X1, Y1, Z1] at E4
      rw [e2, E2, pd_succ, e3, E3, pd_succ, e4, bf, E4, pd_succ, e5]
      refine ⟨H _ ?_, iv_0 ?_⟩
      · simp only [he_cons, hb_bg, hb_bh, hb_node n21 X2 pn_zero pn_zero, hb_node n21 pn_zero Y2 pn_zero, hb_node n21 pn_zero pn_zero Z2, hb_kb pn_zero LS.ok_zero, he_nil, true_and]
      · rw [Z (by omega) (by omega), A_no (by omega) (by rw [fb_bg]; omega), A_no (by omega) (by rw [fb_bh]; omega), A_no (by omega) (by rw [fF1]; omega), A_no (by omega) (by rw [fF2]; omega), A_no (by omega) (by rw [fF3]; omega), A_no (by omega) (by rw [fK0]; omega)]
        exact A_nil.2.2.2
    · -- g
      have g : ht Q (node (1 + 1 + 1) x y z) top bg := ht_node j1 (by rw [bg, lb_node]) (by rw [bg, t1_node, (k3 rfl).1]; exact ea) (by rw [bg, t2_node, (k3 rfl).2]; exact ea) (by rwa [bg, t3_node, pl_zero])
      have E2 := F_hit T (by rw [← e2]; exact L2) g
      rw [nx, if_neg N1, if_pos (lb_node _ _ _ _), u3] at E2
      simp only [bg, lb_node, t1_node, t2_node, t3_node, pl_zero, Z1] at E2
      rw [e2, bg, E2, pd_succ, e3, e4, e5]
      set G := node (1 + 1 + 1) en en (qq z top + 1) with hG
      have lG : lb G ≠ 1 := by rw [hG, lb_node]; exact n31
      have fG' : fb G = 0 := fG _
      refine ⟨H _ ?_, fun _ => ⟨?_, fun _ => ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, .inl ?_⟩⟩⟩
      · simp only [hG, he_cons, hb_bh, hb_bf, hb_node n31 pn_en pn_en Z2, hb_kb pn_zero LS.ok_zero, he_nil, true_and]
      · rw [Z (by omega) (by omega), A_no (by omega) (by rw [fG']; omega), A_no (by omega) (by rw [fb_bh]; omega)]
        refine A3_f ?_
        rw [A_no (by omega) (by rw [fK0]; omega)]; exact A_nil.2.2.2
      · simp [mb_cons]
      · simp [mb_cons]
      · simp [mb_cons]
      · rw [(nh_cons _ _).2 (by rw [fb_nc]; omega), (nh_cons _ _).2 (by rw [fG']; omega), (nh_cons _ _).1 fb_bh, (nh_cons _ _).2 (by rw [fb_f3]; omega), (nh_cons _ _).2 (by rw [fK0]; omega), n_nil.2.2, _root_.zero_add]
      · rw [(nk_cons _ _).2 (nFk l1), (nk_cons _ _).2 (nFk lG), (nk_cons _ _).2 (nFk l4), (nk_cons _ _).2 (nFk l5), (nk_cons _ _).1 (Fk_kb _), n_nil.1, _root_.zero_add]
      · rw [kL_no (nFk l1), kL_no (nFk lG), kL_no (nFk l4), kL_no (nFk l5), kL_kb, pd_succ]; simp [mb_cons]
      · rw [(ng_cons _ _).2 (nFg (by rw [fb_nc]; omega)), (ng_cons _ _).2 (nFg (by rw [fG']; omega)), (ng_cons _ _).2 (nFg (by rw [fb_bh]; omega)), (ng_cons _ _).2 (nFg (by rw [fb_f3]; omega)),
          (ng_cons _ _).2 (nFg_kb _ _), n_nil.2.1]
  · -- k
    have lt : lb (kk x b) = 1 := lb_kk _ _
    have ix := mem_top hx
    rw [e2] at M2 L2
    obtain ⟨M3, E2⟩ := F_miss T L2 (by rw [lt]; exact l3) M2
    rw [e3] at M3 L3
    obtain ⟨M4, E3⟩ := F_miss T L3 (by rw [lt]; exact l4) M3
    rw [e4] at M4 L4
    obtain ⟨M5, E4⟩ := F_miss T L4 (by rw [lt]; exact l5) M4
    have hz : t1 (kb 0 0 : 𝔐.N) = 0 ∧ t2 (kb 0 0 : 𝔐.N) = 0 := by simp only [kb, t1_node, t2_node, and_self]
    have g : ht Q (kk x b) top (kb 0 0) := ⟨by rw [lt, lb_kb], .inl ⟨lt, by rwa [t1_kk, hz.1, pl_zero], by rw [t2_kk, hz.2]; exact LS.mem_zero _ hb⟩⟩
    have E5 := F_hit T (by rw [← e5]; exact L5) g
    rw [nx, if_pos lt, t1_kk, t2_kk, hz.1, hz.2, pl_zero] at E5
    obtain ⟨X1, X2⟩ := PQ x hx (lt_kk _ _)
    have q0 := LS.ok_quo b 0 hb LS.ok_zero (LS.mem_zero _ hb)
    have qn : LS.quo b 0 ≠ 0 := fun e => by have := LS.val_lt b 0 hb LS.ok_zero (LS.mem_zero _ hb); rw [e, cE_refl] at this; exact absurd this (by simp)
    rw [e2, E2, pd_succ, e3, E3, pd_succ, e4, E4, pd_succ, e5, E5, pd_succ, X1]
    refine ⟨H _ ?_, fun _ => ⟨?_, fun _ => ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, .inr ⟨?_, ?_, ?_⟩⟩⟩⟩
    · simp only [he_cons, hb_bg, hb_bh, hb_bf, hb_kb pn_zero q0, hb_kb X2 LS.ok_zero, he_nil, true_and]
    · rw [Z (by omega) (by omega), A_no (by omega) (by rw [fb_bg]; omega), A_no (by omega) (by rw [fb_bh]; omega)]
      refine A3_f ?_
      rw [A_no (by omega) (by rw [fK0]; omega), A_no (by omega) (by rw [fK1]; omega)]; exact A_nil.2.2.2
    · simp [mb_cons]
    · simp [mb_cons]
    · simp [mb_cons]
    · rw [(nh_cons _ _).2 (by rw [fb_nc]; omega), (nh_cons _ _).2 (by rw [fb_bg]; omega), (nh_cons _ _).1 fb_bh, (nh_cons _ _).2 (by rw [fb_f3]; omega), (nh_cons _ _).2 (by rw [fK0]; omega),
        (nh_cons _ _).2 (by rw [fK1]; omega), n_nil.2.2, _root_.zero_add]
    · rw [(nk_cons _ _).2 (nFk l1), (nk_cons _ _).2 (nFk l3), (nk_cons _ _).2 (nFk l4), (nk_cons _ _).2 (nFk l5), (nk_cons _ _).1 (Fk_kb _), (nk_cons _ _).2 (nFk_kb _ _), n_nil.1, _root_.zero_add]
    · rw [kL_no (nFk l1), kL_no (nFk l3), kL_no (nFk l4), kL_no (nFk l5), kL_kb, pd_succ]; simp [mb_cons]
    · rw [(ng_cons _ _).2 (nFg (by rw [fb_nc]; omega)), (ng_cons _ _).1 fg_bg, (ng_cons _ _).2 (nFg (by rw [fb_bh]; omega)), (ng_cons _ _).2 (nFg (by rw [fb_f3]; omega)),
        (ng_cons _ _).2 (nFg_kb _ _), (ng_cons _ _).2 (nFg_kb _ _), n_nil.2.1, _root_.zero_add]
    · simp [mb_cons]
    · rw [kL_no (nFk l1), kL_no (nFk l3), kL_no (nFk l4), kL_no (nFk l5), kL_kb, pd_succ]; exact qn

end LogicUnity.CrossRepo.WeakBase.Gup.Box
