-- DRAFT, NOT CHECKED (2026-12-24): the last complete run gave one error, in `down2` (an unknown name); it was replaced afterwards, but no run has passed.
import RoadWeakBaseCovUpEndHit

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side: Lemma 6 in kind 2, and for all terms

After `cover-order/PROOF.md`, section 4, Lemma 6, for the names of `RoadWeakBaseCovUpBoxDef`. In every model of RCA₀.
* `qv_e`, `qv_m`, `qv_p`: the number q of kind 2.
* **`down2`**: Lemma 6 for W of kind 2 and t = g x, h x y, f x y z, k_b x, if it holds for the parts of t and, for k_b x with b not the empty label, for the tail that belongs to b.
* **`down_all`**: Lemma 6: for each term t in `Cq` (each term with its tails) and each good name W with t in S(W): V(W/t) < V(W), and W/t is good.
-/

namespace LogicUnity.CrossRepo.WeakBase.Cup.Box
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b b' c d l p q r s t u w x y z j L R W W' : 𝔐.N} (S : LS 𝔐)
open RCA0 Ktc Kcn Ksw WoK
open Wob (Mb sig_mb mb_nil mb_ne mb_cons mb_le at' cT_at cT_lt Bd bd_nil bd_ins sig_bd insL insL_lt bd_insL ins_nil pl_zero nm_pl pl)
open NxE.Clo (Kl lP L0 lP_Kl t2_Kl lt_Kl)
open Cue (mem_lt less qm qp qm_lt qp_lt qp_qm qm_ell)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The number q -/

theorem qv_p (h : kL W ≠ 0) (g : Mb bg W) : qv W = qp (v (pd (kL W))) := by
  rw [qv, if_neg h, if_pos g, qp, I, I, ins_nil]
theorem qv_e (h : kL W ≠ 0) (g : ¬ Mb bg W) (l : pd (kL W) = 0) : qv W = Cml.ell := by rw [qv, if_neg h, if_neg g, if_pos l]
theorem qv_m (h : kL W ≠ 0) (g : ¬ Mb bg W) (l : pd (kL W) ≠ 0) : qv W = qm (v (pd (kL W))) := by rw [qv, if_neg h, if_neg g, if_neg l, qm, I, ins_nil]
theorem kL_pos : ∀ W : 𝔐.N, nk W ≠ 0 → kL W ≠ 0 := by
  intro W
  refine strong1 (R := fun W => nk W ≠ 0 → kL W ≠ 0) (.imp (Fn.eqF fn_nk (.const _)).not (Fn.eqF fn_kL (.const _)).not) (fun W ih h => ?_) W
  by_cases W0 : W = 0
  · rw [W0] at h; exact absurd (cnt_ex sig_fk).choose_spec.2.1 h
  by_cases p : Fk (hd W)
  · rw [(kL_ne W0).1 p]; exact succ_ne_zero _
  · rw [(nk_ne W W0).2 p] at h; rw [(kL_ne W0).2 p]; exact ih _ (tl_lt W0) h

/-! ### Kind 2 -/

theorem lb_bg : lb (bg : 𝔐.N) = 1 + 1 + 1 := lb_node _ _ _ _
theorem lb_bf : lb (bf : 𝔐.N) = 1 + 1 := lb_node _ _ _ _
theorem two_ne1 : (1 + 1 : 𝔐.N) ≠ 1 := fun h => one_ne (by have := congrArg pd h; rwa [pd_succ, pd_one] at this)
/-- **Lemma 6 in kind 2**, for t = g x, h x y, f x y z, k_b x. -/
theorem down2 (t0 : t ≠ 0) (tc : t ≠ cc) (tn : t ≠ atom 0) (hl : lb t ≠ sc 4 ∧ lb t ≠ sc 5) (n : Nm S W) (a3 : A 3 W ≠ 0) (a2 : A 2 W ≠ 0) (m : Q S t W ≠ 0)
    (h1 : lb t = 1 → Low S W (lP t) ∧ NxE.Clo.Lb (t2 t)) (h2 : lb t ≠ 1 → Low S W (t1 t) ∧ Low S W (t2 t) ∧ Low S W (t3 t))
    (h3 : lb t = 1 → t2 t ≠ L0 → Low S W (t2 (t1 t)) ∧ Q S (t2 (t1 t)) W ≠ 0) : cE (V (qq S t W)) (V W) = .lt ∧ Nm S (qq S t W) := by
  classical
  have o2 := (n.2 a3).2 a2
  obtain ⟨⟨mc, mn, kk⟩, c2, ⟨ck, mk⟩, cg⟩ := o2
  have mf := kk.1
  have mh := kk.2.1
  have pos := V_pos a3
  have ew : V W = Cue.V2 (qv W) (A 0 W) := VF2 a3 a2
  have k0 : kL W ≠ 0 := kL_pos W (by rw [ck]; exact one_ne)
  obtain ⟨F, T⟩ := tail_ex S t0 tc tn W
  set L := pd (kL W) with hL
  set y0 := kb 0 (S.quo (t2 t) L) 0 with hy0
  obtain ⟨R₁, -, r0, g, mb, rA, ⟨rH, rHe⟩, ⟨rk, rg, rh⟩, ⟨rL, rL'⟩, rM⟩ := hit_ex S T (V W) (W + y0 + 1) (T.mem.mp m)
  rw [T.quo]
  set W' := pd (F W) with hW'
  have elb : lb (hd R₁) = lb t := g.1
  have hb := mb_he S n.1 mb
  have wM {x : 𝔐.N} (h : Mb x W) (k : x ≠ hd R₁) : Mb x W' := (rM x ((lt_succ_le _ _).mpr ((mb_le h).trans le_self_add))).1 h k
  have mc' : Mb nc W' := wM mc fun e => hl.1 (by rw [← elb, ← e, nc, lb_node])
  have mn' : Mb nn W' := wM mn fun e => hl.2 (by rw [← elb, ← e, nn, lb_node])
  have bA0 : Bd (A 0 W) (V W) := bd_A S n (by omega)
  -- the rest of R₁ is good, and its members are below V(W)
  have he1 := (he_ne S r0).mp (rHe n.1)
  have restB (k : ℕ) (k3 : k < 3) : Bd (A k (tl R₁)) (V W) ∧ (fb (hd R₁) = k → Bd (mS V (hd R₁)) (V W)) := by
    have := (rA k (by omega)).2.2.2 (bd_A S n k3)
    rw [A_ne r0 (by omega)] at this
    split_ifs at this with f
    · exact ⟨(bd_ins.mp this).2, fun _ => bd_V.mp (cT_lt.mp (bd_ins.mp this).1)⟩
    · exact ⟨this, fun k => absurd k f⟩
  have restA : He S (tl R₁) ∧ Bd (A 0 (tl R₁)) (V W) := ⟨he1.2, (restB 0 (by omega)).1⟩
  have can {a b c : 𝔐.N} (h : a + b = a + c) : b = c := add_left_cancel h
  -- the end, if the name stays of kind 2
  have fin (e3 : A 3 W' = A 3 W) (eh : nh W' = 1) (he : He S W') (x2 : A 2 W' ≠ 0) (mf' : Mb bf W') (mh' : Mb bh W') (nk' : nk W' = 1) (mk' : Mb (kb 0 (pd (kL W')) 0) W')
      (cg' : ng W' = 0 ∨ ng W' = 1 ∧ Mb bg W' ∧ pd (kL W') ≠ 0) (q : cE (qv W') (qv W) = .lt ∧ Bd (A 0 W') (V W) ∨ cE (qv W') (qv W) = .eq ∧ cC (A 0 W') (A 0 W) = .lt) : cE (V W') (V W) = .lt ∧ Nm S W' := by
    have x3 : A 3 W' ≠ 0 := by rw [e3]; exact a3
    refine ⟨?_, he, fun _ => ⟨e3.trans (n.2 a3).1, fun _ => ⟨⟨mc', mn', mf', mh', mn'⟩, eh, ⟨nk', mk'⟩, cg'⟩⟩⟩
    rw [show V W' = Cue.V2 (qv W') (A 0 W') from VF2 x3 x2]
    rw [ew] at q ⊢; exact Cue.V2_lt q
  by_cases hk : lb t = 1 ∧ t1 (hd R₁) = 0
  · -- k_b x in the box k[∗; L, ∞]
    obtain ⟨j, z⟩ := hk
    obtain ⟨-, ⟨-, mq, mL, -⟩ | ⟨h, -⟩⟩ := g
    swap
    · exact absurd j h
    obtain ⟨lo, hB⟩ := h1 j
    have fk : Fk (hd R₁) := ⟨elb.trans j, z⟩
    have eb : hd R₁ = kb 0 L 0 := (cnt_one fn_nk nk_ne fk (b := kb 0 L 0) ⟨lb_kb _ _ _, by rw [kb, t1_node]⟩ W).2 ck mb mk
    have ok := hb.2.2.2 fk.1
    rw [eb, show t2 (kb 0 L 0) = L from t2_node _ _ _ _] at ok mL
    rw [z, pl_zero] at mq
    obtain ⟨p, e1, np, lp, -⟩ := plc S (a := 0) lo (pn_zero S) (by rwa [pl_zero]) (fun h => absurd rfl h)
    rw [pl_zero] at e1
    -- the place of N
    have hN : ∃ z, pN (Q S) t W = z + 1 ∧ Nm S z ∧ cE (V z) (V W) = .lt := by
      by_cases b0 : t2 t = L0
      · exact ⟨p, by rw [pN, if_pos b0, e1], np, lp⟩
      · obtain ⟨lo', mt⟩ := h3 j b0
        obtain ⟨p', e2, np', lp', -⟩ := plc S (a := 0) lo' (pn_zero S) (by rwa [pl_zero]) (fun h => absurd rfl h)
        rw [pl_zero] at e2
        exact ⟨_, by rw [pN, if_neg b0, e1, e2], nN_good S n a3 a2 ⟨np, lp⟩ ⟨np', lp'⟩⟩
    obtain ⟨z', eN, nz, lz⟩ := hN
    have okq := S.ok_quo _ _ hB ok mL
    have vl := S.val_lt _ _ hB ok mL
    have eN1 : nx S (Q S) t W (hd R₁) (tl R₁) = cons y0 (cons (kb (z' + 1) 0 0) (tl R₁)) := by
      rw [nx, if_pos j, if_pos ⟨kk, z⟩, eN, eb, hy0]; simp only [kb, t2_node, t3_node]
    rw [eN1] at rA rH rk rg rh rL rM
    have fy : fb y0 = 1 := by rw [hy0, fb_kb, if_pos rfl]
    have fz : fb (kb (z' + 1) 0 0) = 0 := by rw [fb_kb, if_neg (succ_ne_zero _)]
    have fr : fb (hd R₁) = 1 := by rw [eb, fb_kb, if_pos rfl]
    have ey : Fk y0 := ⟨by rw [hy0, lb_kb], by rw [hy0, kb, t1_node]⟩
    have nz' : ¬ Fk (kb (z' + 1) 0 0) := fun h => succ_ne_zero _ (by have := h.2; rwa [kb, t1_node] at this)
    -- numbers
    have nk1 : nk (cons y0 (cons (kb (z' + 1) 0 0) (tl R₁))) = nk R₁ := by
      have a := (nk_ne (cons y0 (cons (kb (z' + 1) 0 0) (tl R₁))) (cons_ne _ _)).1 (by rwa [hd_cons])
      have b := (nk_ne (cons (kb (z' + 1) 0 0) (tl R₁)) (cons_ne _ _)).2 (by rwa [hd_cons])
      rw [tl_cons] at a b; rw [a, b, (nk_ne R₁ r0).1 fk]
    have ng1 : ng (cons y0 (cons (kb (z' + 1) 0 0) (tl R₁))) = ng R₁ := by
      have a := cnt_new ng_ne (B := [y0, kb (z' + 1) 0 0]) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) ⟨h, -⟩ <;> exact h (lb_kb _ _ _)) (tl R₁)
      exact a.trans ((ng_ne R₁ r0).2 fun h => h.1 fk.1).symm
    have nh1 : nh (cons y0 (cons (kb (z' + 1) 0 0) (tl R₁))) = nh R₁ := by
      have a := cnt_new (P := fun b : 𝔐.N => fb b = 2) nh_ne (B := [y0, kb (z' + 1) 0 0]) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) h <;> omega) (tl R₁)
      exact a.trans ((nh_ne R₁ r0).2 (by omega)).symm
    rw [nk1] at rk; rw [ng1] at rg; rw [nh1] at rh
    have nk' : nk W' = 1 := (can rk).symm.trans ck
    have ng' : ng W' = ng W := (can rg).symm
    have nh' : nh W' = 1 := (can rh).symm.trans c2
    have eL : kL W' = S.quo (t2 t) L + 1 := by
      rw [rL fk ck, (kL_ne (cons_ne _ _)).1 (by rwa [hd_cons]), hd_cons, hy0, kb, t2_node]
    have pL : pd (kL W') = S.quo (t2 t) L := by rw [eL, pd_succ]
    have kL' : kL W' ≠ 0 := by rw [eL]; exact succ_ne_zero _
    have lell : cE (v L) (Cml.ell : 𝔐.N) ≠ .gt := by
      by_cases l : L = 0
      · rw [l, v_E, cE_refl]; simp
      · rw [S.val_ell _ ok l]; simp
    have qell : cE (v (S.quo (t2 t) L)) (Cml.ell : 𝔐.N) = .lt := (cE_T3 _ _ _).2.1 vl lell
    have q0 : pd (kL W') ≠ 0 := by rw [pL]; intro h; rw [h, v_E, cE_refl] at qell; cases qell
    have ek (k : ℕ) (k4 : k < 4) (k1 : 1 < k) : A k W' = A k W := (rA k k4).1 (by
      rw [A_cons k4, fy, if_neg (by omega), A_cons k4, fz, if_neg (by omega), A_ne r0 k4, fr, if_neg (by omega)])
    have hbN : He S (cons y0 (cons (kb (z' + 1) 0 0) (tl R₁))) → He S W' := fun h => rH h n.1
    -- the rest of R₁ is good and its members are below V(W)
    have rest : He S (tl R₁) ∧ Bd (A 0 (tl R₁)) (V W) := restA
    have he' : He S W' := hbN ((he_cons S).mpr ⟨hb_kb S (pn_zero S) okq _, (he_cons S).mpr ⟨hb_kb S ((pn_succ S).mpr nz) S.ok_zero _, rest.1⟩⟩)
    have b0' : Bd (A 0 W') (V W) := (rA 0 (by omega)).2.2.1 bA0 (bd_put (by omega) (fun h => by omega) (bd_put (by omega)
      (fun _ => bd_kb (fun _ => by rw [pd_succ]; exact lz) (v_low2 S pos S.ok_zero) (nu_low pos (V_ne W) _)) rest.2))
    have nb {x : 𝔐.N} (h : lb x ≠ 1) : x ≠ hd R₁ := fun e => h (by rw [e]; exact fk.1)
    refine fin (ek 3 (by omega) (by omega)) nh' he' (by rw [ek 2 (by omega) (by omega)]; exact a2) (wM mf (nb (by rw [lb_bf]; exact two_ne1))) (wM mh (nb lb_bh)) nk'
      (by rw [pL]; exact (rM y0 ((lt_succ_le _ _).mpr le_add_self)).2 (mb_cons.mpr (.inl rfl))) (cg.imp (fun h => ng'.trans h) fun h => ⟨ng'.trans h.1, wM h.2.1 (nb fg_bg.1), q0⟩) (.inl ⟨?_, b0'⟩)
    rcases cg with cg | ⟨cg, mg, L0'⟩
    · have ngW : ¬ Mb bg W := (cnt_one fn_ng ng_ne fg_bg fg_bg W).1 cg
      have ngW' : ¬ Mb bg W' := (cnt_one fn_ng ng_ne fg_bg fg_bg W').1 (ng'.trans cg)
      rw [qv_m kL' ngW' q0, pL]
      by_cases l : L = 0
      · rw [qv_e k0 ngW l]; exact qm_ell qell
      · rw [qv_m k0 ngW l]; exact qm_lt vl
    · rw [qv_p kL' (wM mg (nb fg_bg.1)), qv_p k0 mg, pL]; exact qp_lt vl
  · -- the other boxes
    have f4 := fb_lt (hd R₁)
    have bm : Bd (mS V (hd R₁)) (V W) := by
      by_cases f3 : fb (hd R₁) = 3
      · have j : lb (hd R₁) ≠ 1 := fun j => by rw [fb_k j] at f3; split_ifs at f3 <;> omega
        have : t1 (hd R₁) = 0 ∧ t2 (hd R₁) = 0 ∧ t3 (hd R₁) = 0 := by
          rw [fb_ne j] at f3; unfold Wob.fr at f3; split_ifs at f3 with a b c <;> first | exact ⟨a, b, c⟩ | omega
        rw [mS_ne j, this.1, this.2.1, this.2.2, ad_zero, ad_zero, ad_zero]; exact bd_nil _
      · exact (restB _ (by omega)).2 rfl
    obtain ⟨B, eB, hB⟩ := nx_new S hb bm g (fun h => hk ⟨h.1, h.2.2⟩) h1 h2 (tl R₁)
    obtain ⟨s1, s2, s3⟩ := nx_sum S r0 hB
    rw [← eB] at s1 s2 s3
    have up (k : ℕ) (k4 : k < 4) (l : fb (hd R₁) < k) : A k W' = A k W := (rA k k4).1 (s1 k k4 l)
    have lt : cC (A (fb (hd R₁)) W') (A (fb (hd R₁)) W) = .lt := (rA _ f4).2.1 s2
    have bds (k : ℕ) (k3 : k < 3) : Bd (A k W') (V W) := (rA k (by omega)).2.2.1 (bd_A S n k3) (s3 k (by omega) (restB k k3).1)
    have he' : He S W' := rH (by rw [eB]; exact he_new S (fun x hx => (hB x hx).2.2) he1.2) n.1
    have nfk : ¬ Fk (hd R₁) := fun h => hk ⟨elb.symm.trans h.1, h.2⟩
    have nq {x a : 𝔐.N} (hx : x ≠ 0) (h : Q S x a ≠ 0) : pd (Q S x a) ≠ 0 := by rw [pd_Q S hx h]; exact succ_ne_zero _
    have z1 : (0 : 𝔐.N) ≠ 1 := Ktc.zero_lt_one'.ne
    have t31 : (1 + 1 + 1 : 𝔐.N) ≠ 1 := fun h => succ_ne_zero _ (by have := congrArg pd h; rwa [pd_succ, pd_one] at this)
    have cases4 : fb (hd R₁) = 0 ∨ fb (hd R₁) = 1 ∨ fb (hd R₁) = 2 ∨ fb (hd R₁) = 3 := by omega
    rcases cases4 with f | f | f | f
    · -- a box without a free place
      have f0 {x : 𝔐.N} (hx : x ∈ B) : fb x = 0 := by have := (hB x hx).1; omega
      have nx1 {x : 𝔐.N} (hx : x ∈ B) : ¬ Fk x := fun h => by have := f0 hx; rw [fb_k h.1, if_pos h.2] at this; omega
      have nx2 {x : 𝔐.N} (hx : x ∈ B) : ¬ Fg x := fun h => by have := f0 hx; have := h.2; omega
      have nx3 {x : 𝔐.N} (hx : x ∈ B) : ¬ fb x = 2 := fun h => by have := f0 hx; omega
      rw [eB] at rk rg rh rL'
      rw [cnt_new nk_ne (fun x hx => nx1 hx), ← (nk_ne R₁ r0).2 nfk] at rk
      rw [cnt_new ng_ne (fun x hx => nx2 hx), ← (ng_ne R₁ r0).2 fun h => by have := h.2; omega] at rg
      rw [cnt_new (P := fun b : 𝔐.N => fb b = 2) nh_ne (fun x hx => nx3 hx), ← (nh_ne R₁ r0).2 (by omega)] at rh
      have nk' : nk W' = 1 := (can rk).symm.trans ck
      have ng' : ng W' = ng W := (can rg).symm
      have nh' : nh W' = 1 := (can rh).symm.trans c2
      have eL : kL W' = kL W := rL' nfk (kL_new (fun x hx => nx1 hx) _)
      have nb {x : 𝔐.N} (h : fb x ≠ 0) : x ≠ hd R₁ := fun e => h (by rw [e]; exact f)
      have mg : Mb bg W' ↔ Mb bg W := by
        rcases cg with cg | ⟨cg, mg, -⟩
        · exact iff_of_false ((cnt_one fn_ng ng_ne fg_bg fg_bg W').1 (ng'.trans cg)) ((cnt_one fn_ng ng_ne fg_bg fg_bg W).1 cg)
        · exact iff_of_true (wM mg (nb (by rw [fg_bg.2]; omega))) mg
      have eq : qv W' = qv W := by simp only [qv, eL, mg]
      rw [f] at lt
      refine fin (up 3 (by omega) (by omega)) nh' he' (by rw [up 2 (by omega) (by omega)]; exact a2) (wM mf (nb (by rw [fb_bf]; omega))) (wM mh (nb (by rw [fb_bh]; omega))) nk'
        (by rw [eL]; exact wM mk (nb (by rw [fb_kb, if_pos rfl]; omega))) (cg.imp (fun h => ng'.trans h) fun h => ⟨ng'.trans h.1, mg.mpr h.2.1, by rw [eL]; exact h.2.2⟩) (.inr ⟨by rw [eq, cE_refl], lt⟩)
    · -- the box g[∗]
      have jb : lb (hd R₁) ≠ 1 := fun j => nfk ⟨j, by rw [fb_k j] at f; by_contra z; rw [if_neg z] at f; omega⟩
      have fgb : Fg (hd R₁) := ⟨jb, f⟩
      rcases cg with cg | ⟨cg, mg, L0'⟩
      · exact absurd mb ((cnt_one fn_ng ng_ne fgb fgb W).1 cg)
      have eb : hd R₁ = bg := (cnt_one fn_ng ng_ne fgb fg_bg W).2 cg mb mg
      have jt : lb t = 1 + 1 + 1 := by rw [← elb, eb, lb_bg]
      obtain ⟨-, -, lo3⟩ := h2 (by rw [jt]; exact t31)
      obtain ⟨-, ⟨h, -⟩ | ⟨-, -, -, g3⟩⟩ := g
      · exact absurd (jt.symm.trans h) t31
      have eN : nx S (Q S) t W (hd R₁) (tl R₁) = [u3 (Q S) t W (hd R₁)].foldr cons (tl R₁) := by rw [nx, if_neg (by rw [jt]; exact t31), if_pos jt]; rfl
      have fu : fb (u3 (Q S) t W (hd R₁)) = 0 := by
        rw [u3, fb_node jb, if_neg (nq lo3.1 g3), eb]; simp [bg, en_ne]
      have lu : lb (u3 (Q S) t W (hd R₁)) ≠ 1 := by rw [u3, lb_node]; exact jb
      rw [eN] at rk rg rh rL'
      rw [cnt_new nk_ne (by simpa using fun h : Fk _ => lu h.1), ← (nk_ne R₁ r0).2 nfk] at rk
      rw [cnt_new ng_ne (by simpa using fun h : Fg _ => by have := h.2; omega), (ng_ne R₁ r0).1 fgb, cg, add_assoc] at rg
      rw [cnt_new (P := fun b : 𝔐.N => fb b = 2) nh_ne (by simp [fu]), ← (nh_ne R₁ r0).2 (by omega)] at rh
      have nk' : nk W' = 1 := (can rk).symm.trans ck
      have ng' : ng W' = 0 := by
        have := can rg
        exact (can (a := (1 : 𝔐.N)) (b := 0) (c := ng W') (by rw [_root_.add_zero]; exact this)).symm
      have nh' : nh W' = 1 := (can rh).symm.trans c2
      have eL : kL W' = kL W := rL' nfk (kL_new (by simpa using fun h : Fk _ => lu h.1) _)
      have nb {x : 𝔐.N} (h : lb x ≠ 1 + 1 + 1) : x ≠ hd R₁ := fun e => h (by rw [e, eb, lb_bg])
      refine fin (up 3 (by omega) (by omega)) nh' he' (by rw [up 2 (by omega) (by omega)]; exact a2) (wM mf (nb (by rw [lb_bf]; exact (lt_succ_self _).ne))) (wM mh (nb (by rw [bh, lb_node]; exact (succ_ne_zero _).symm))) nk'
        (by rw [eL]; exact wM mk (nb (by rw [lb_kb]; exact t31.symm))) (.inl ng') (.inl ⟨?_, bds 0 (by omega)⟩)
      rw [qv_m (by rw [eL]; exact k0) ((cnt_one fn_ng ng_ne fg_bg fg_bg W').1 ng') (by rw [eL]; exact L0'), qv_p k0 mg, eL]
      exact qp_qm _
    · -- the box h[∗, ∗]
      have eb : hd R₁ = bh := (cnt_one (P := fun b : 𝔐.N => fb b = 2) fn_nh nh_ne (a := hd R₁) (b := bh) f fb_bh W).2 c2 mb mh
      have jt : lb t = 0 := by rw [← elb, eb, bh, lb_node]
      obtain ⟨lo1, lo2, -⟩ := h2 (by rw [jt]; exact z1)
      obtain ⟨-, ⟨h, -⟩ | ⟨-, g1, g2, -⟩⟩ := g
      · exact absurd (jt.symm.trans h) z1
      have jb : lb (hd R₁) ≠ 1 := by rw [eb]; exact lb_bh
      have eN : nx S (Q S) t W (hd R₁) (tl R₁) = [u1 (Q S) t W (hd R₁), u2 (Q S) t W (hd R₁)].foldr cons (tl R₁) := by
        rw [nx, if_neg (by rw [jt]; exact z1), if_neg (by rw [jt]; exact (succ_ne_zero _).symm), if_pos jt]; rfl
      have w1 : fb (u1 (Q S) t W (hd R₁)) = 1 := by rw [u1, fb_node jb, if_neg (nq lo1.1 g1), eb]; simp [bh, en_ne]
      have w2 : fb (u2 (Q S) t W (hd R₁)) = 1 := by rw [u2, fb_node jb, if_neg (nq lo2.1 g2), eb]; simp [bh, en_ne]
      rw [eN, cnt_new (P := fun b : 𝔐.N => fb b = 2) nh_ne (by simp [w1, w2]), (nh_ne R₁ r0).1 f, c2, add_assoc] at rh
      have nh' : nh W' = 0 := by
        have := can rh
        exact (can (a := (1 : 𝔐.N)) (b := 0) (c := nh W') (by rw [_root_.add_zero]; exact this)).symm
      have x2 := A2_none W' nh'
      have e3 := up 3 (by omega) (by omega)
      refine ⟨?_, he', fun _ => ⟨e3.trans (n.2 a3).1, fun h => absurd x2 h⟩⟩
      rw [VF1 (by rw [e3]; exact a3) x2]
      exact less (V_ne W) (by rw [VF2 a3 a2, hd_mv]; exact lt_succ_self _) (cE_seed (V_ne W)) (bd_V.mpr (bds 1 (by omega))) (bds 0 (by omega))
    · -- the box f[∗, ∗, ∗]
      rw [f] at lt
      exact V_down S (i := 3) (by omega) n (.inr (.inr rfl)) ⟨fun k k4 l => by omega, lt, fun k k4 l => bds k (by omega), he'⟩

/-! ### All terms -/

/-- **Lemma 6**: for each term t of `Cq` and each good name W with t in S(W): V(W/t) < V(W), and W/t is good. -/
theorem down_all (ht' : Cq t) (m : Q S t W ≠ 0) (n : Nm S W) : cE (V (qq S t W)) (V W) = .lt ∧ Nm S (qq S t W) := by
  revert ht' m n
  refine strong2 (R := fun t W => Cq t → Q S t W ≠ 0 → Nm S W → cE (V (qq S t W)) (V W) = .lt ∧ Nm S (qq S t W))
    (.imp (sig_cq.ap1 (.var 0)) (.imp (Fn.eqF (fn_Q S) (.const _)).not (.imp ((sig_nm S).ap1 (.var 1)) (.and ((ofn_cE.app2 (fn_V.app1 (fn_qq S)) (fn_V.app1 (.var 1))).sig .lt) ((sig_nm S).ap1 (fn_qq S))))))
    (fun t ih W ht' m n => ?_) t W
  by_cases tn : t = atom 0
  · rw [tn] at m ⊢; rw [Q_a0] at m; rw [qq_a0 S m]; exact down_n S n m
  by_cases tc : t = cc
  · rw [tc] at m ⊢; rw [Q_cc] at m; rw [qq_cc S m]; exact down_c S m
  have low {s : 𝔐.N} (l : s < t) (hs : Cq s) : Low S W s := ⟨cq_ne hs, fun a pa mm => ih s l _ hs mm (nm_pl S n pa)⟩
  have t0 := cq_ne ht'
  have hl := lb_t ht' tc tn
  have h1 : lb t = 1 → Low S W (lP t) ∧ NxE.Clo.Lb (t2 t) := by
    rcases cq_cases ht' with h | h | ⟨j, x, y, z, h, j1, -⟩ | ⟨x, b, h, hb, hx⟩
    · exact absurd h tn
    · exact absurd h tc
    · intro h'; rw [h, lb_node] at h'; exact absurd h' j1
    · intro _; have l := (lt_Kl x b).1
      rw [← h] at l; rw [h, lP_Kl, t2_Kl]; exact ⟨low l hx, hb⟩
  have h2 : lb t ≠ 1 → Low S W (t1 t) ∧ Low S W (t2 t) ∧ Low S W (t3 t) := by
    rcases cq_cases ht' with h | h | ⟨j, x, y, z, h, -, -, -, -, hx, hy, hz⟩ | ⟨x, b, h, -⟩
    · exact absurd h tn
    · exact absurd h tc
    · intro _; have l := lt_node j x y z
      rw [← h] at l; rw [h, t1_node, t2_node, t3_node]; exact ⟨low l.1 hx, low l.2.1 hy, low l.2.2 hz⟩
    · intro h'; exact absurd (by rw [h, lb_Kl']) h'
  by_cases c : A 3 W = 0 ∨ A 2 W = 0
  · exact down01 S t0 tc tn n c m h1 h2
  push Not at c
  refine down2 S t0 tc tn hl n c.1 c.2 m h1 h2 fun j b0 => ?_
  have hb := (h1 j).2
  have e : t2 (t1 t) = NxE.Clo.tb (t2 t) := by
    rcases cq_cases ht' with h | h | ⟨j', x, y, z, h, j1, -⟩ | ⟨x, b, h, -⟩
    · exact absurd h tn
    · exact absurd h tc
    · rw [h, lb_node] at j; exact absurd j j1
    · rw [h, t2_Kl] at b0 ⊢
      rw [Kl, t1_node, NxE.Clo.fp_ne b0, t2_node]
  have l : t2 (t1 t) < t := (Wob.t2_le _).trans_lt (t1_lt t0)
  rw [e] at l ⊢
  exact ⟨low l (cq_tb hb), tail_mem S ((n.2 c.1).2 c.2).1.2.2 hb⟩

end LogicUnity.CrossRepo.WeakBase.Cup.Box
#print axioms LogicUnity.CrossRepo.WeakBase.Cup.Box.down_all
