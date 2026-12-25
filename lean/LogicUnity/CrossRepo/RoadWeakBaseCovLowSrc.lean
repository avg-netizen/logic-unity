import LogicUnity.CrossRepo.RoadWeakBaseCovLowWord

/-!
# WEAK BASE, a well-order below the covering, part 2: a symbol κ_b for each label b, and canonical sources, in every model of RCA₀

* `Gl b`: b is a label, its value is in normal form, and `pwW` of the value is the word of b. `gl_pow`: this passes from b to ω^b.
* `kap b p`: the move of two seeds over p·ω^(ω^b), b with its value. `gs_kap`: if p is canonical, so is it. **`ts_kap`: its tree is b₂(c, c, `Ns b` (tree of p)).**
* Terms over c, g, h, f and κ_b(x) = b₁(b, x, c), where b satisfies `Fb`: it is good, and its tail is that of right depth 2. `Fk t`: t is such a term.
* `Jk n t`: the source of t, read at the stage n. `Jk_can`: Jk 0 t is canonical.
* **`Zk_refl`**: if the tree of Jk n u is embedded in that of Jk m v, then u is embedded in v, with exchange in h. In particular κ_b(x) goes into κ_b'(x') at the root only if b goes into b' and x into x'.
-/

namespace LogicUnity.CrossRepo.WeakBase.NxE.Clo
variable {𝔐 : Model.{0}} [RCA0 𝔐] {x y z a b r s t u v w n m p q c d P T j : 𝔐.N}
open RCA0 Ktc Skl
open Ksw (w01 rd_w01 two two_cases fn_two leg_two cp_two tid_two rea_two ts_two Exm sig_exm exm_nn exm_atom exm_in emb_exm)
open Kcn (tid_red o1_ne rd01 digs_one mns_self rea_step cE_zero)
open Cvo (Gs)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Good labels -/

/-- The value of b is in normal form, and its word is the word of b. -/
def Gl (b : 𝔐.N) : Prop := Lb b ∧ NF (xl b) ∧ pwW (xl b) = ww b
theorem sig_gl : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Gl (v 0) := by unfold Gl; rdd [sig_lb.ap1, sig_nf.ap1, fn_xl.app1, fn_pwW.app1, fn_ww.app1]
theorem gl_L0 : Gl (L0 : 𝔐.N) := ⟨lb_L0, by rw [xl_L0]; exact nf_zero, by rw [xl_L0, ww_L0, pwW_zero]⟩
theorem wjoin_nil (h : Wl u) (d : 𝔐.N) : wjoin d u 0 = u := by rw [wjoin, wsh_nil]; exact h
theorem xl_pow (b : 𝔐.N) : xl (Kl L0 b) = om (xl b) 0 0 := by rw [xl_Kl, xl_L0, ad_zero]
theorem gl_pow (h : Gl b) : Gl (Kl L0 b) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨lb_Kl.mpr ⟨lb_L0, h1⟩, by rw [xl_pow]; exact nf_om.mpr ⟨h2, nf_zero, .inl rfl⟩, ?_⟩
  rw [xl_pow, pwW_om, pwW_zero, h3, ww_Kl, ww_L0, cps_succ, cps_zero]
  exact wjoin_nil (pu_join pu_nil (raise_spec (pu_ww h1)).1).1 _
theorem wl_ls (h : Wl w) : Ls w := by
  refine strong1 (R := fun w => Wl w → Ls w) (by rdd [sig_wl.ap1, sig_ls.ap1]) (fun w ih h => ?_) w h
  by_cases w0 : w = 0
  · rw [w0]; exact ls_nil
  · obtain ⟨e, h'⟩ := h.eq w0
    rw [e]; exact ls_cons.mpr (ih _ (tl_lt w0) h')

/-! ### The move over p·ω^(ω^b) -/

/-- **The move of two seeds over the sum with the one term p·ω^(ω^b).** -/
noncomputable def kap (b p : 𝔐.N) : 𝔐.N := mov 0 0 (cons p 0) (dig 1 0 (om (xl b) 0 0))
theorem fn_kap : Fn fun v : Fin 2 → 𝔐.N => kap (v 0) (v 1) := by unfold kap mov; tdd [fn_wtg.app2, fn_pwW.app1, fn_xl.app1, Fn.om]
theorem nf_pow (h : Gl b) : NF (om (xl b) 0 0) := nf_om.mpr ⟨h.2.1, nf_zero, .inl rfl⟩
theorem leg_kap (h : Gl b) (hp : Leg p) : Leg (kap b p) := by
  obtain ⟨w, s⟩ := dig_spec (nf_pow h) (d := 1) Ktc.zero_lt_one'
  rw [kap, leg_mov, leng1]
  exact ⟨leg_seed, leg_seed, ⟨ls1 _, all1 hp⟩, wl_ls w, s⟩
theorem cp_kap (h : Gl b) : cp n (kap b p) = mv n 0 0 (tm (cp n p + 1) (om (xl b) 0 0) 0) := by
  have l : (0 : 𝔐.N) < leng (cons (cp n p) (0 : 𝔐.N)) := by rw [leng1]; exact Ktc.zero_lt_one'
  rw [kap, cp_mov, cp_seed, leng1, cpl_cons, cpl_nil, sm_dig (nf_pow h) l, nth_zero]
theorem digs_kap (h : Gl b) (o : 𝔐.N) : digs 1 0 (tm o (om (xl b) 0 0) 0) = dig 1 0 (om (xl b) 0 0) := by
  rw [digs_tm, digs_nil, wjoin_nil (dig_spec (nf_pow h) Ktc.zero_lt_one').1]
theorem tid_kap (h : Gl b) (hp : tid (cp n p) = cp n p) : tid (cp n (kap b p)) = cp n (kap b p) := by rw [cp_kap h]; exact tid_red (om_ne _ _ _) tid_seed tid_seed hp
theorem rea_kap (h : Gl b) (hp : rea n (cp n p) = p) : rea n (cp n (kap b p)) = kap b p := by
  rw [cp_kap h, rea_mv, rea_seed, real_some, real_nil, hp, mns_self, rais_zero, show leng (tm (cp n p + 1) (om (xl b) 0 0) (0 : 𝔐.N)) = 1 from leng1 _, digs_kap h, kap]
theorem gs_kap (h : Gl b) (hp : Gs p) : Gs (kap b p) := ⟨leg_kap h hp.1, tid_kap h hp.2.1, rea_kap h hp.2.2⟩
/-- **Its tree.** -/
theorem ts_kap (h : Gl b) (p : 𝔐.N) : Rco.ts (kap b p) = node (1 + 1) cc cc (Ns b (Rco.ts p)) := by
  have e : rd 1 (dig 1 0 (om (xl b) 0 0)) = rdg 1 0 (Kl L0 b) := by
    rw [dig, rd_cons, rdg, ← (gl_pow h).2.2, xl_pow]
  rw [kap, Rco.ts_mov, Rco.ts_seed, leng1, Rco.tsl_ne (cons_ne _ _), hd_cons, tl_cons, Rco.tsl_nil, e, rdg_top h.1]; rfl

/-! ### The terms -/

/-- The tail of a label ω^x with x a successor. -/
def tw : 𝔐.N := node 0 (atom 0) (atom 0) (atom 0)
/-- **The labels that are used**: good, and with the tail `tw`. -/
def Fb (b : 𝔐.N) : Prop := Gl b ∧ tb b = tw
theorem sig_fb : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fb (v 0) := by unfold Fb tw; tdd [sig_gl.ap1, fn_tb.app1]
theorem fb_ne (h : Fb b) : b ≠ L0 := fun e => by
  have := h.2; rw [e, tb, tb_ex.choose_spec.2, if_neg L0_ne] at this; exact atom_ne_node _ _ _ _ _ this
theorem Ns_fb (h : Fb b) (X : 𝔐.N) : Ns b X = node 1 (node 0 X tw (atom 0)) b (atom 0) := by rw [Ns, fp_ne (fb_ne h), h.2]

open Classical in
theorem fk_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = cc then 1 else if t = gg (t3 t) ∧ F (t3 t) = 1 then 1 else if t = hh (t1 t) (t2 t) ∧ F (t1 t) = 1 ∧ F (t2 t) = 1 then 1 else
    if t = kk (t1 t) (t2 t) ∧ Fb (t1 t) ∧ F (t2 t) = 1 then 1 else if t = ff (t1 t) (t2 t) (t3 t) ∧ F (t1 t) = 1 ∧ F (t2 t) = 1 ∧ F (t3 t) = 1 then 1 else 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = cc then 1 else if t = gg (t3 t) ∧ ent s (t3 t) = 1 then 1 else if t = hh (t1 t) (t2 t) ∧ ent s (t1 t) = 1 ∧ ent s (t2 t) = 1 then 1 else
    if t = kk (t1 t) (t2 t) ∧ Fb (t1 t) ∧ ent s (t2 t) = 1 then 1 else if t = ff (t1 t) (t2 t) (t3 t) ∧ ent s (t1 t) = 1 ∧ ent s (t2 t) = 1 ∧ ent s (t3 t) = 1 then 1 else 0) (by unfold gg hh kk ff cc; tdd [sig_fb.ap1])
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  by_cases t0 : t = 0
  · have k (j x y z : 𝔐.N) : t ≠ node j x y z := fun h => node_ne j x y z (h.symm.trans t0)
    simp only [gg, hh, kk, ff, k, false_and, if_false]
  · rw [val _ (t1_lt t0), val _ (t2_lt t0), val _ (t3_lt t0)]
/-- **The terms over c, g, h, f and the symbols κ_b.** -/
def Fk (t : 𝔐.N) : Prop := fk_ex.choose t = 1
theorem sig_fk : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fk (v 0) := by unfold Fk; rdd [(fk_ex (𝔐 := 𝔐)).choose_spec.1.app1]
theorem fk_iff : Fk t ↔ t = cc ∨ (∃ x, t = gg x ∧ Fk x) ∨ (∃ x y, t = hh x y ∧ Fk x ∧ Fk y) ∨ (∃ b x, t = kk b x ∧ Fb b ∧ Fk x) ∨ ∃ x y z, t = ff x y z ∧ Fk x ∧ Fk y ∧ Fk z := by
  have h1 : (0 : 𝔐.N) ≠ 1 := one_ne.symm
  have e := fk_ex.choose_spec.2 t
  constructor
  · intro h
    rw [Fk, e] at h
    split_ifs at h with a b c d e
    · exact .inl a
    · exact .inr (.inl ⟨_, b⟩)
    · exact .inr (.inr (.inl ⟨_, _, c⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, _, d⟩)))
    · exact .inr (.inr (.inr (.inr ⟨_, _, _, e⟩)))
    · exact absurd h h1
  · intro h
    rw [Fk, e]
    split_ifs with a b c d e
    all_goals first | rfl | skip
    exfalso
    rcases h with h | ⟨x, rfl, h⟩ | ⟨x, y, rfl, h⟩ | ⟨x, y, rfl, h⟩ | ⟨x, y, z, rfl, h⟩
    · exact a h
    · exact b (by rw [gg, t3_node]; exact ⟨rfl, h⟩)
    · exact c (by rw [hh, t1_node, t2_node]; exact ⟨rfl, h⟩)
    · exact d (by rw [kk, t1_node, t2_node]; exact ⟨rfl, h⟩)
    · exact e (by rw [ff, t1_node, t2_node, t3_node]; exact ⟨rfl, h⟩)
/-- c goes into every term. -/
theorem cc_fk (h : Fk t) : Exm cc t := by
  refine strong1 (R := fun t => Fk t → Exm cc t) (by unfold cc; tdd [sig_fk.ap1, sig_exm.ap2]) (fun t ih h => ?_) t h
  rcases fk_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, rfl, a, b⟩ | ⟨b, x, rfl, -, a⟩ | ⟨x, y, z, rfl, a, b, c⟩
  exacts [exm_atom.mpr rfl, exm_in (.inr (.inr (ih _ (lt_node _ _ _ _).2.2 a))), exm_in (.inl (ih _ (lt_node _ _ _ _).1 a)), exm_in (.inr (.inl (ih _ (lt_node _ _ _ _).2.1 a))), exm_in (.inl (ih _ (lt_node _ _ _ _).1 a))]

/-! ### The sources -/

open Classical in
theorem Jk_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ n t, F n t = if t = node 0 (t1 t) (t2 t) (t3 t) then two n (F n (t1 t)) (F n (t2 t)) else
    if t = node 1 (t1 t) (t2 t) (t3 t) then kap (t1 t) (F n (t2 t)) else
    if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then mov (F n (t1 t)) (F n (t2 t)) (cons (F n (t3 t)) 0) w01 else
    if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then rai (F (n + 1) (t3 t)) else mov 0 0 0 0 := by
  obtain ⟨F, hF, e⟩ := rec_shift (𝔐 := 𝔐) (H := fun n t s => if t = node 0 (t1 t) (t2 t) (t3 t) then two n (ent s (pair n (t1 t))) (ent s (pair n (t2 t))) else
    if t = node 1 (t1 t) (t2 t) (t3 t) then kap (t1 t) (ent s (pair n (t2 t))) else
    if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then mov (ent s (pair n (t1 t))) (ent s (pair n (t2 t))) (cons (ent s (pair n (t3 t))) 0) w01 else
    if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then rai (ent s (pair (n + 1) (t3 t))) else mov 0 0 0 0) (by unfold mov rai w01; tdd [fn_two.app3, fn_wtg.app2, fn_pwW.app1, fn_xl.app1, Fn.om])
  refine ⟨F, hF, fun n t => ?_⟩
  obtain ⟨s, h, val⟩ := e n t
  rw [h]
  have h0 {j : 𝔐.N} (b : t = node j (t1 t) (t2 t) (t3 t)) : t ≠ 0 := by rw [b]; exact node_ne _ _ _ _
  split_ifs with a k b c
  · rw [val _ _ le_self_add (t1_lt (h0 a)), val _ _ le_self_add (t2_lt (h0 a))]
  · rw [val _ _ le_self_add (t2_lt (h0 k))]
  · rw [val _ _ le_self_add (t1_lt (h0 b)), val _ _ le_self_add (t2_lt (h0 b)), val _ _ le_self_add (t3_lt (h0 b))]
  · rw [val _ _ le_rfl (t3_lt (h0 c))]
  · rfl
/-- **The source of a term, to be read at the stage n.** -/
noncomputable def Jk (n t : 𝔐.N) : 𝔐.N := Jk_ex.choose n t
theorem fn_Jk : Fn fun v : Fin 2 → 𝔐.N => Jk (v 0) (v 1) := Jk_ex.choose_spec.1
theorem Jk_def (n t : 𝔐.N) : open Classical in Jk n t = if t = node 0 (t1 t) (t2 t) (t3 t) then two n (Jk n (t1 t)) (Jk n (t2 t)) else
    if t = node 1 (t1 t) (t2 t) (t3 t) then kap (t1 t) (Jk n (t2 t)) else
    if t = node (1 + 1) (t1 t) (t2 t) (t3 t) then mov (Jk n (t1 t)) (Jk n (t2 t)) (cons (Jk n (t3 t)) 0) w01 else
    if t = node (1 + 1 + 1) (t1 t) (t2 t) (t3 t) then rai (Jk (n + 1) (t3 t)) else mov 0 0 0 0 := Jk_ex.choose_spec.2 n t
theorem Jk_cc : Jk n (cc : 𝔐.N) = mov 0 0 0 0 := by rw [Jk_def, if_neg cc_node, if_neg cc_node, if_neg cc_node, if_neg cc_node]
theorem Jk_hh : Jk n (hh x y) = two n (Jk n x) (Jk n y) := by rw [hh, Jk_def, t1_node, t2_node, t3_node, if_pos rfl]
theorem Jk_kk : Jk n (kk b x) = kap b (Jk n x) := by rw [kk, Jk_def, t1_node, t2_node, t3_node, if_neg fun h => one_ne (node_inj.mp h).1, if_pos rfl]
theorem Jk_ff : Jk n (ff x y z) = mov (Jk n x) (Jk n y) (cons (Jk n z) 0) w01 := by
  rw [ff, Jk_def, t1_node, t2_node, t3_node, if_neg fun h => two_ne.1 (node_inj.mp h).1, if_neg fun h => two_ne.2 (node_inj.mp h).1, if_pos rfl]
theorem Jk_gg : Jk n (gg x) = rai (Jk (n + 1) x) := by
  rw [gg, Jk_def, t1_node, t2_node, t3_node, if_neg fun h => three_ne.1 (node_inj.mp h).1, if_neg fun h => three_ne.2.1 (node_inj.mp h).1, if_neg fun h => three_ne.2.2 (node_inj.mp h).1, if_pos rfl]

theorem Jk_leg (h : Fk t) (n : 𝔐.N) : Leg (Jk n t) := by
  refine strong2 (R := fun t n => Fk t → Leg (Jk n t)) (by rdd [sig_fk.ap1, sig_leg.ap1, fn_Jk.app2]) (fun t ih n h => ?_) t n h
  rcases fk_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, rfl, a, b⟩ | ⟨b, x, rfl, hb, a⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · rw [Jk_cc, leg_mov]; exact ⟨leg_seed, leg_seed, ⟨ls_nil, fun i hi => absurd (leng_nil (𝔐 := 𝔐) ▸ hi) (not_lt_zero i)⟩, ls_nil, scp_nil _⟩
  · rw [Jk_gg]; exact leg_rai.mpr (ih _ (lt_node _ _ _ _).2.2 _ a)
  · have ha := ih _ (lt_node _ _ _ _).1 n a
    have hb := ih _ (lt_node _ _ _ _).2.1 n b
    rw [Jk_hh]
    obtain ⟨p, q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, e, -⟩ := two_cases n (Jk n x) (Jk n y) <;> rw [e]
    exacts [leg_two ha hb, leg_two hb ha]
  · rw [Jk_kk]; exact leg_kap hb.1 (ih _ (lt_node _ _ _ _).2.1 n a)
  · rw [Jk_ff, w01, leg_mov, leng1]
    exact ⟨ih _ (lt_node _ _ _ _).1 _ a, ih _ (lt_node _ _ _ _).2.1 _ b, ⟨ls1 _, all1 (ih _ (lt_node _ _ _ _).2.2 _ c)⟩, ls2 _ _, scp_cons Ktc.zero_lt_one' (scp_cons (lt_succ_self _) (scp_nil _))⟩
theorem cp_Jk_ff : cp n (Jk n (ff x y z)) = mv n (cp n (Jk n x)) (cp n (Jk n y)) (tm (cp n (Jk n z) + 1) (om 0 0 0) 0) := by
  rw [Jk_ff, w01, cp_mov, leng1, rd01, sm_loop, sm_say, cpl_cons, cpl_nil, leng1, if_pos Ktc.zero_lt_one', nth_zero, cf_say, smul_pos o1_ne, ad_zero]
/-- For all stages n: the value of Jk n t is tidy, and its real form is Jk n t. -/
theorem Jk_val (h : Fk t) (n : 𝔐.N) : cp n (Jk n t) ≠ 0 ∧ tid (cp n (Jk n t)) = cp n (Jk n t) ∧ rea n (cp n (Jk n t)) = Jk n t := by
  refine strong2 (R := fun t n => Fk t → cp n (Jk n t) ≠ 0 ∧ tid (cp n (Jk n t)) = cp n (Jk n t) ∧ rea n (cp n (Jk n t)) = Jk n t) (by simp only [ne_eq]; rdd [sig_fk.ap1, fn_cp.app2, fn_tid.app1, fn_rea.app2, fn_Jk.app2]) (fun t ih n h => ?_) t n h
  rcases fk_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, rfl, a, b⟩ | ⟨b, x, rfl, hb, a⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · have := Ksw.J_val (𝔐 := 𝔐) fou_cc n; rwa [Ksw.J_cc, ← Jk_cc (n := n)] at this
  · obtain ⟨p, q, r⟩ := ih _ (lt_node _ _ _ _).2.2 (n + 1) a
    rw [Jk_gg, cp_rai]
    exact ⟨p, q, by rw [rea_step p ((hp_iff.mp (hp_cp (Jk_leg a (n + 1)) (n + 1))).resolve_left p).2.1, r]⟩
  · obtain ⟨-, q1, r1⟩ := ih _ (lt_node _ _ _ _).1 n a
    obtain ⟨-, q2, r2⟩ := ih _ (lt_node _ _ _ _).2.1 n b
    rw [Jk_hh]
    obtain ⟨p, q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, e, k⟩ := two_cases n (Jk n x) (Jk n y) <;> rw [e, cp_two k]
    exacts [⟨mv_ne _ _ _ _, tid_two q1 q2, rea_two r1 r2⟩, ⟨mv_ne _ _ _ _, tid_two q2 q1, rea_two r2 r1⟩]
  · obtain ⟨-, q1, r1⟩ := ih _ (lt_node _ _ _ _).2.1 n a
    rw [Jk_kk]
    exact ⟨by rw [cp_kap hb.1]; exact mv_ne _ _ _ _, tid_kap hb.1 q1, rea_kap hb.1 r1⟩
  · obtain ⟨-, q1, r1⟩ := ih _ (lt_node _ _ _ _).1 n a
    obtain ⟨-, q2, r2⟩ := ih _ (lt_node _ _ _ _).2.1 n b
    obtain ⟨-, q3, r3⟩ := ih _ (lt_node _ _ _ _).2.2 n c
    rw [cp_Jk_ff]
    refine ⟨mv_ne _ _ _ _, tid_red o1_ne q1 q2 q3, ?_⟩
    rw [rea_mv, r1, r2, real_some, real_nil, r3, mns_self, rais_zero, show leng (tm (cp n (Jk n z) + 1) (om 0 0 0) (0 : 𝔐.N)) = 1 from leng1 _, digs_one, Jk_ff]; rfl
/-- **The sources Jk 0 t are canonical.** -/
theorem Jk_can (h : Fk t) : can (Jk 0 t) = Jk 0 t := by rw [can, (Jk_val h 0).2.1, (Jk_val h 0).2.2]

/-! ### Their trees -/

/-- The tree of Jk n t. -/
noncomputable def Zk (n t : 𝔐.N) : 𝔐.N := Rco.ts (Jk n t)
theorem fn_Zk : Fn fun v : Fin 2 → 𝔐.N => Zk (v 0) (v 1) := by unfold Zk; rdd [Rco.fn_ts.app1, fn_Jk.app2]
theorem Zk_cc : Zk n (cc : 𝔐.N) = node (1 + 1) cc cc (atom 0) := by rw [Zk, Jk_cc, ← Ksw.J_cc (n := n)]; exact Ksw.Z_cc
theorem Zk_ff : Zk n (ff x y z) = node (1 + 1) (Zk n x) (Zk n y) (node 1 (Zk n z) (atom 1) (atom 0)) := by
  have l : lv (say (0 : 𝔐.N)) ≠ 0 := by rw [← cf_live, cf_say]; exact o1_ne
  rw [Zk, Jk_ff, w01, Rco.ts_mov, leng1, rd01, Rco.tsl_ne (cons_ne _ _), hd_cons, tl_cons, Rco.tsl_nil, sA_loop, if_neg l, sA_say, sA_say, leng1, leng_nil, if_pos Ktc.zero_lt_one', if_neg (not_lt_zero _), nth_zero]; rfl
theorem Zk_kk (hb : Fb b) : Zk n (kk b x) = node (1 + 1) cc cc (node 1 (node 0 (Zk n x) tw (atom 0)) b (atom 0)) := by rw [Zk, Jk_kk, ts_kap hb.1, Ns_fb hb]; rfl
theorem Zk_hh (n x y : 𝔐.N) : ∃ a b, (a = x ∧ b = y ∨ a = y ∧ b = x) ∧ Zk n (hh x y) = node (1 + 1) cc cc (node 0 (Zk n a) (Zk n b) (atom 0)) := by
  obtain ⟨p, q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, e, -⟩ := two_cases n (Jk n x) (Jk n y)
  · exact ⟨x, y, .inl ⟨rfl, rfl⟩, by rw [Zk, Jk_hh, e, ts_two]; rfl⟩
  · exact ⟨y, x, .inr ⟨rfl, rfl⟩, by rw [Zk, Jk_hh, e, ts_two]; rfl⟩
theorem Zk_root (h : Fk t) (n : 𝔐.N) : Zk n t = node (lb (Zk n t)) (t1 (Zk n t)) (t2 (Zk n t)) (t3 (Zk n t)) ∧ (lb (Zk n t) = 1 + 1 ∨ lb (Zk n t) = 1 + 1 + 1) := by
  refine strong2 (R := fun t n => Fk t → Zk n t = node (lb (Zk n t)) (t1 (Zk n t)) (t2 (Zk n t)) (t3 (Zk n t)) ∧ (lb (Zk n t) = 1 + 1 ∨ lb (Zk n t) = 1 + 1 + 1)) (by tdd [sig_fk.ap1, fn_Zk.app2]) (fun t ih n h => ?_) t n h
  rcases fk_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, rfl, a, b⟩ | ⟨b, x, rfl, hb, a⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · rw [Zk_cc]; simp
  · have k := (ih _ (lt_node _ _ _ _).2.2 (n + 1) a).1
    have e : Zk n (gg x) = node (1 + 1 + 1) (atom 0) (atom 0) (Zk (n + 1) x) := by
      rw [Zk, Jk_gg, Rco.ts_rai, if_neg]; · rfl
      intro c; exact node_ne_atom _ _ _ _ _ (k.symm.trans c)
    rw [e]; simp
  · obtain ⟨p, q, -, e⟩ := Zk_hh n x y
    rw [e]; simp
  · rw [Zk_kk hb]; simp
  · rw [Zk_ff]; simp
theorem Zk_gg (h : Fk x) : Zk n (gg x) = node (1 + 1 + 1) (atom 0) (atom 0) (Zk (n + 1) x) := by
  rw [Zk, Jk_gg, Rco.ts_rai, if_neg]; · rfl
  intro k; exact node_ne_atom _ _ _ _ _ ((Zk_root h (n + 1)).1.symm.trans k)
theorem Zk_atom (h : Fk t) (n i : 𝔐.N) : ¬ Emb (Zk n t) (atom i) := by rw [(Zk_root h n).1]; exact not_atom
/-- The tree of a term goes into b₀(x, y, a₀) and into b₁(x, y, a₀) only through x or y. -/
theorem Zk_low (h : Fk t) (hj : j = 0 ∨ j = 1) (k : Emb (Zk n t) (node j x y (atom 0))) : Emb (Zk n t) x ∨ Emb (Zk n t) y := by
  obtain ⟨e, l⟩ := Zk_root h n
  have na := Zk_atom h n
  rw [e] at k na ⊢
  rcases emb_nn.mp k with (h | h | h) | ⟨h, -⟩
  · exact .inl h
  · exact .inr h
  · exact absurd h (na _)
  · rcases l with l | l <;> rcases hj with rfl | rfl <;> rw [l] at h
    exacts [absurd h two_ne.1, absurd h two_ne.2, absurd h three_ne.1, absurd h three_ne.2.1]
theorem Zk_pow (h : Fk t) (k : Emb (Zk n t) (node 1 x (atom 1) (atom 0))) : Emb (Zk n t) x := (Zk_low h (.inr rfl) k).resolve_right (Zk_atom h n _)

/-! ### Labels contain no c -/

/-- c goes into the tree of every term. -/
theorem cc_Zk (h : Fk t) (n : 𝔐.N) : Emb cc (Zk n t) := by
  refine strong2 (R := fun t n => Fk t → Emb cc (Zk n t)) (by unfold cc; tdd [sig_fk.ap1, sig_emb.ap2, fn_Zk.app2]) (fun t ih n h => ?_) t n h
  have c0 : Emb (cc : 𝔐.N) cc := emb_atom.mpr rfl
  rcases fk_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, rfl, a, b⟩ | ⟨b, x, rfl, hb, a⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · rw [Zk_cc]; exact emb_in (.inl c0)
  · rw [Zk_gg a]; exact emb_in (.inr (.inr (ih _ (lt_node _ _ _ _).2.2 _ a)))
  · obtain ⟨p, q, -, e⟩ := Zk_hh n x y
    rw [e]; exact emb_in (.inl c0)
  · rw [Zk_kk hb]; exact emb_in (.inl c0)
  · rw [Zk_ff]; exact emb_in (.inl (ih _ (lt_node _ _ _ _).1 _ a))
theorem cc_at {i : 𝔐.N} (h : i ≠ 1 + 1) : ¬ Emb cc (atom i) := fun k => h (atom_inj.mp (emb_atom.mp k)).symm
theorem cc_node3 {j : 𝔐.N} (h : Emb cc (node j x y (atom 0))) : Emb cc x ∨ Emb cc y := by
  rcases emb_node.mp h with h | h | h | ⟨a, b, c, e, -⟩
  exacts [.inl h, .inr h, absurd h (cc_at two_ne.1.symm), absurd e (atom_ne_node _ _ _ _ _)]
theorem cc_tb (t : 𝔐.N) : ¬ Emb cc (tb t) := by
  refine strong1 (R := fun t => ¬ Emb cc (tb t)) (by unfold cc; tdd [sig_emb.ap2, fn_tb.app1]) (fun t ih => ?_) t
  have a0 : ¬ Emb (cc : 𝔐.N) (atom 0) := cc_at two_ne.1.symm
  rw [tb, tb_ex.choose_spec.2]
  split_ifs with h k
  · exact a0
  · have l : t2 t < t := t2_lt (by rw [h]; exact node_ne _ _ _ _)
    exact fun e => (cc_node3 e).elim a0 (ih _ l)
  · exact a0
/-- **c does not go into a label.** -/
theorem cc_lb (h : Lb t) : ¬ Emb cc t := by
  refine strong1 (R := fun t => Lb t → ¬ Emb cc t) (by unfold cc; tdd [sig_lb.ap1, sig_emb.ap2]) (fun t ih h => ?_) t h
  rcases lb_cases h with rfl | ⟨P, b, rfl, hP, hb⟩
  · exact cc_at two_ne.2.symm
  · have p := ih _ (lt_Kl _ _).1 hP; have q := ih _ (lt_Kl _ _).2 hb
    intro e
    rcases cc_node3 e with e | e
    · unfold fp at e; split_ifs at e
      · exact p e
      · exact (cc_node3 e).elim p (cc_tb _)
    · exact q e
theorem cc_tw : ¬ Emb (cc : 𝔐.N) tw := fun e => (cc_node3 e).elim (cc_at two_ne.1.symm) (cc_at two_ne.1.symm)
/-- The embedding is transitive (as in `RoadWeakBaseKpiMain`, which is not imported here). -/
theorem emb_trans : ∀ r s t : 𝔐.N, Emb s t → Emb t r → Emb s r := by
  refine strong3 (R := fun r s t => Emb s t → Emb t r → Emb s r) (by tdd [sig_emb.ap2]) fun r ih s t h k => ?_
  rcases emb_iff.mp k with ⟨a, e⟩ | ⟨a, k'⟩
  · rwa [e] at h
  have r0 : r ≠ 0 := by rw [a]; exact node_ne _ _ _ _
  rw [a, emb_node]
  rcases k' with k' | k' | k' | ⟨b, k1, k2, k3⟩
  · exact .inl (ih _ (t1_lt r0) _ _ h k')
  · exact .inr (.inl (ih _ (t2_lt r0) _ _ h k'))
  · exact .inr (.inr (.inl (ih _ (t3_lt r0) _ _ h k')))
  · rw [b, emb_node] at h
    rcases h with h | h | h | ⟨x, y, z, e, h1, h2, h3⟩
    · exact .inl (ih _ (t1_lt r0) _ _ h k1)
    · exact .inr (.inl (ih _ (t2_lt r0) _ _ h k2))
    · exact .inr (.inr (.inl (ih _ (t3_lt r0) _ _ h k3)))
    · exact .inr (.inr (.inr ⟨x, y, z, e, ih _ (t1_lt r0) _ _ h1 k1, ih _ (t2_lt r0) _ _ h2 k2, ih _ (t3_lt r0) _ _ h3 k3⟩))
/-- What contains c does not go into what does not. -/
theorem no_emb (h : Emb cc x) (k : ¬ Emb cc y) : ¬ Emb x y := fun e => k (emb_trans _ _ _ h e)

/-! ### Lemma 9 -/

/-- **The trees of the sources Jk make no false embedding.** The second part is for the sum in the tree of h(x,y) and of κ_b(x). -/
theorem Zk_both (v p u : 𝔐.N) : Fk v → Fk u → (Emb (Zk (fst p) u) (Zk (snd p) v) → Exm u v) ∧ ((u = node 0 (t1 u) (t2 u) (t3 u) ∨ u = node 1 (t1 u) (t2 u) (t3 u)) → Emb (t3 (Zk (fst p) u)) (Zk (snd p) v) → Exm u v) := by
  refine strong3 (R := fun v p u => Fk v → Fk u → (Emb (Zk (fst p) u) (Zk (snd p) v) → Exm u v) ∧ ((u = node 0 (t1 u) (t2 u) (t3 u) ∨ u = node 1 (t1 u) (t2 u) (t3 u)) → Emb (t3 (Zk (fst p) u)) (Zk (snd p) v) → Exm u v))
    (by tdd [sig_fk.ap1, sig_emb.ap2, sig_exm.ap2, fn_Zk.app2]) (fun v IH p u hv hu => ?_) v p u
  generalize fst p = n, snd p = m
  have ih {v' : 𝔐.N} (l : v' < v) (k : Fk v') {u' : 𝔐.N} (hu' : Fk u') (n m : 𝔐.N) (h : Emb (Zk n u') (Zk m v')) : Exm u' v' := by
    have := (IH v' l (pair n m) u' k hu').1; rw [fst_pair, snd_pair] at this; exact this h
  have ih2 {v' : 𝔐.N} (l : v' < v) (k : Fk v') (n m : 𝔐.N) (s : u = node 0 (t1 u) (t2 u) (t3 u) ∨ u = node 1 (t1 u) (t2 u) (t3 u)) (h : Emb (t3 (Zk n u)) (Zk m v')) : Exm u v' := by
    have := (IH v' l (pair n m) u k hu).2 s; rw [fst_pair, snd_pair] at this; exact this h
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := lab_ne (𝔐 := 𝔐)
  have cc' : Exm (cc : 𝔐.N) cc := exm_atom.mpr rfl
  -- the sum of h(x,y) and of κ_b(x)
  have sum : (u = node 0 (t1 u) (t2 u) (t3 u) ∨ u = node 1 (t1 u) (t2 u) (t3 u)) → Emb (t3 (Zk n u)) (Zk m v) → Exm u v := by
    intro s h
    have ih2' {v' : 𝔐.N} (l : v' < v) (k : Fk v') (m : 𝔐.N) (h : Emb (t3 (Zk n u)) (Zk m v')) : Exm u v' := ih2 l k n m s h
    -- the root of the sum, and that c goes into it
    have shape : (∃ x y p q, u = hh x y ∧ Fk x ∧ Fk y ∧ (p = x ∧ q = y ∨ p = y ∧ q = x) ∧ t3 (Zk n u) = node 0 (Zk n p) (Zk n q) (atom 0)) ∨
        ∃ b x, u = kk b x ∧ Fb b ∧ Fk x ∧ t3 (Zk n u) = node 1 (node 0 (Zk n x) tw (atom 0)) b (atom 0) := by
      rcases fk_iff.mp hu with e | ⟨x, e, -⟩ | ⟨x, y, e, a, b⟩ | ⟨b, x, e, hb, a⟩ | ⟨x, y, z, e, -⟩
      · rw [e] at s; exact s.elim (fun s => absurd s (atom_ne_node _ _ _ _ _)) fun s => absurd s (atom_ne_node _ _ _ _ _)
      · rw [e] at s; exact s.elim (fun s => absurd (node_inj.mp s).1.symm n3) fun s => absurd (node_inj.mp s).1.symm n5
      · obtain ⟨p, q, pq, eZ⟩ := Zk_hh n x y
        exact .inl ⟨x, y, p, q, e, a, b, pq, by rw [e, eZ, t3_node]⟩
      · exact .inr ⟨b, x, e, hb, a, by rw [e, Zk_kk hb, t3_node]⟩
      · rw [e] at s; exact s.elim (fun s => absurd (node_inj.mp s).1.symm n2) fun s => absurd (node_inj.mp s).1.symm n4
    have hc : Emb cc (t3 (Zk n u)) := by
      rcases shape with ⟨x, y, p, q, -, a, b, pq, e⟩ | ⟨b, x, -, -, a, e⟩ <;> rw [e]
      · refine emb_in (.inl ?_); rcases pq with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [cc_Zk a n, cc_Zk b n]
      · exact emb_in (.inl (emb_in (.inl (cc_Zk a n))))
    have root : ∃ j x y, (j = 0 ∨ j = 1) ∧ t3 (Zk n u) = node j x y (atom 0) := by
      rcases shape with ⟨x, y, p, q, -, -, -, -, e⟩ | ⟨b, x, -, -, -, e⟩
      exacts [⟨_, _, _, .inl rfl, e⟩, ⟨_, _, _, .inr rfl, e⟩]
    have r2 : ∀ {x y z : 𝔐.N}, Emb (t3 (Zk n u)) (node (1 + 1) x y z) → Emb (t3 (Zk n u)) x ∨ Emb (t3 (Zk n u)) y ∨ Emb (t3 (Zk n u)) z := fun h => by
      obtain ⟨j, x, y, hj, e⟩ := root
      rw [e] at h ⊢
      rcases emb_nn.mp h with h | ⟨h, -⟩
      · exact h
      · rcases hj with rfl | rfl; exacts [absurd h n2, absurd h n4]
    have at0 {i : 𝔐.N} : ¬ Emb (t3 (Zk n u)) (atom i) := by obtain ⟨j, x, y, -, e⟩ := root; rw [e]; exact not_atom
    rcases fk_iff.mp hv with rfl | ⟨x', rfl, a'⟩ | ⟨x', y', rfl, a', b'⟩ | ⟨b', x', rfl, hb', a'⟩ | ⟨x', y', z', rfl, a', b', c'⟩
    · rw [Zk_cc] at h
      rcases r2 h with h | h | h <;> exact absurd h at0
    · rw [Zk_gg a'] at h
      obtain ⟨j, x, y, hj, e⟩ := root
      have h2 := ih2' (lt_node _ _ _ _).2.2 a' (m + 1)
      rw [e] at h h2
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · exact exm_in (.inr (.inr (h2 h)))
      · rcases hj with rfl | rfl; exacts [absurd h n3, absurd h n5]
    · obtain ⟨la, lb, -⟩ : x' < hh x' y' ∧ y' < hh x' y' ∧ _ := lt_node _ _ _ _
      obtain ⟨p', q', pq', eZ'⟩ := Zk_hh m x' y'
      rw [eZ'] at h
      rcases r2 h with h | h | h
      · exact absurd h at0
      · exact absurd h at0
      have thr1 (h : Emb (t3 (Zk n u)) (Zk m p') ∨ Emb (t3 (Zk n u)) (Zk m q')) : Exm u (hh x' y') := by
        rcases pq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with h | h
        exacts [exm_in (.inl (ih2' la a' _ h)), exm_in (.inr (.inl (ih2' lb b' _ h))), exm_in (.inr (.inl (ih2' lb b' _ h))), exm_in (.inl (ih2' la a' _ h))]
      rcases shape with ⟨x, y, p, q, e, a, b, pq, eS⟩ | ⟨b, x, e, hb, a, eS⟩
      · rw [eS] at h thr1
        rcases emb_nn.mp h with (h | h | h) | ⟨-, h1, h2, -⟩
        · exact thr1 (.inl h)
        · exact thr1 (.inr h)
        · exact absurd h not_atom
        · rw [e]
          rcases pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases pq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact exm_nn.mpr (.inr (.inl ⟨rfl, ih la a' a _ _ h1, ih lb b' b _ _ h2, cc'⟩))
          · exact exm_nn.mpr (.inr (.inr ⟨rfl, rfl, ih lb b' a _ _ h1, ih la a' b _ _ h2, cc'⟩))
          · exact exm_nn.mpr (.inr (.inr ⟨rfl, rfl, ih lb b' a _ _ h2, ih la a' b _ _ h1, cc'⟩))
          · exact exm_nn.mpr (.inr (.inl ⟨rfl, ih la a' a _ _ h2, ih lb b' b _ _ h1, cc'⟩))
      · rw [eS] at h thr1
        rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
        exacts [thr1 (.inl h), thr1 (.inr h), absurd h not_atom, absurd h.symm n1]
    · -- into κ_b'(x')
      have l' : x' < kk b' x' := (lt_node _ _ _ _).2.1
      rw [Zk_kk hb'] at h
      rcases r2 h with h | h | h
      · exact absurd h at0
      · exact absurd h at0
      have go (h : Emb (t3 (Zk n u)) (Zk m x')) : Exm u (kk b' x') := exm_in (.inr (.inl (ih2' l' a' _ h)))
      have nb : ¬ Emb (t3 (Zk n u)) b' := no_emb hc (cc_lb hb'.1.1)
      have nt : ¬ Emb (t3 (Zk n u)) tw := no_emb hc cc_tw
      rcases shape with ⟨x, y, p, q, e, a, b, pq, eS⟩ | ⟨b, x, e, hb, a, eS⟩
      · rw [eS] at h go nb nt
        rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
        · rcases emb_nn.mp h with (h | h | h) | ⟨-, -, h, -⟩
          · exact go h
          · exact absurd h nt
          · exact absurd h not_atom
          · refine absurd h (no_emb ?_ cc_tw)
            rcases pq with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [cc_Zk b n, cc_Zk a n]
        · exact absurd h nb
        · exact absurd h not_atom
        · exact absurd h n1
      · rw [eS] at h go nb nt
        rcases emb_nn.mp h with (h | h | h) | ⟨-, h1, h2, -⟩
        · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
          exacts [go h, absurd h nt, absurd h not_atom, absurd h.symm n1]
        · exact absurd h nb
        · exact absurd h not_atom
        · have hx : Emb (Zk n x) (Zk m x') := by
            rcases emb_nn.mp h1 with (h | h | h) | ⟨-, h, -⟩
            · exact (emb_sub h).1
            · exact absurd (emb_sub h).1 (no_emb (cc_Zk a n) cc_tw)
            · exact absurd h not_atom
            · exact h
          rw [e]; exact exm_nn.mpr (.inr (.inl ⟨rfl, emb_exm h2, ih l' a' a _ _ hx, cc'⟩))
    · obtain ⟨la, lb, lc⟩ : x' < ff x' y' z' ∧ y' < ff x' y' z' ∧ z' < ff x' y' z' := lt_node _ _ _ _
      rw [Zk_ff] at h
      rcases r2 h with h | h | h
      · exact exm_in (.inl (ih2' la a' _ h))
      · exact exm_in (.inr (.inl (ih2' lb b' _ h)))
      have go := ih2' lc c' m
      rcases shape with ⟨x, y, p, q, e, a, b, pq, eS⟩ | ⟨b, x, e, hb, a, eS⟩
      · rw [eS] at h go
        rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
        exacts [exm_in (.inr (.inr (go h))), absurd h not_atom, absurd h not_atom, absurd h n1]
      · rw [eS] at h go
        rcases emb_nn.mp h with (h | h | h) | ⟨-, -, h, -⟩
        · exact exm_in (.inr (.inr (go h)))
        · exact absurd h not_atom
        · exact absurd h not_atom
        · obtain ⟨P, d, rfl, -⟩ := (lb_cases hb.1.1).resolve_left (fb_ne hb)
          exact absurd h not_atom
  refine ⟨fun h => ?_, sum⟩
  have na := Zk_atom hu n
  have low {j x y : 𝔐.N} := Zk_low (n := n) (j := j) (x := x) (y := y) hu
  have nc {y : 𝔐.N} := no_emb (y := y) (cc_Zk hu n)
  -- the tree of u in the last part of the tree of κ_b'(x')
  have inK {b' x' : 𝔐.N} (hb' : Fb b') (h : Emb (Zk n u) (node 1 (node 0 (Zk m x') tw (atom 0)) b' (atom 0))) : Emb (Zk n u) (Zk m x') :=
    (low (.inl rfl) ((low (.inr rfl) h).resolve_right (nc (cc_lb hb'.1.1)))).resolve_right (nc cc_tw)
  rcases fk_iff.mp hu with e | ⟨x, e, a⟩ | ⟨x, y, e, a, b⟩ | ⟨b, x, e, hb, a⟩ | ⟨x, y, z, e, a, b, c⟩
  · rw [e]; exact cc_fk hv
  · -- g(x)
    have eZ : Zk n u = node (1 + 1 + 1) (atom 0) (atom 0) (Zk (n + 1) x) := by rw [e, Zk_gg a]
    rcases fk_iff.mp hv with rfl | ⟨x', rfl, a'⟩ | ⟨x', y', rfl, a', b'⟩ | ⟨b', x', rfl, hb', a'⟩ | ⟨x', y', z', rfl, a', b', c'⟩
    · rw [Zk_cc, eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h.symm n6]
    · have l : x' < gg x' := (lt_node _ _ _ _).2.2
      rw [Zk_gg a', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, -, -, h⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h; exact exm_in (.inr (.inr (ih l a' hu _ _ h)))
      · rw [e]; exact exm_nn.mpr (.inr (.inl ⟨rfl, exm_atom.mpr rfl, exm_atom.mpr rfl, ih l a' a _ _ h⟩))
    · obtain ⟨la, lb, -⟩ : x' < hh x' y' ∧ y' < hh x' y' ∧ _ := lt_node _ _ _ _
      obtain ⟨p', q', pq', eZ'⟩ := Zk_hh m x' y'
      rw [eZ', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h
        rcases pq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases low (.inl rfl) h with h | h
        exacts [exm_in (.inl (ih la a' hu _ _ h)), exm_in (.inr (.inl (ih lb b' hu _ _ h))), exm_in (.inr (.inl (ih lb b' hu _ _ h))), exm_in (.inl (ih la a' hu _ _ h))]
      · exact absurd h.symm n6
    · rw [Zk_kk hb', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h; exact exm_in (.inr (.inl (ih (lt_node _ _ _ _).2.1 a' hu _ _ (inK hb' h))))
      · exact absurd h.symm n6
    · obtain ⟨la, lb, lc⟩ : x' < ff x' y' z' ∧ y' < ff x' y' z' ∧ z' < ff x' y' z' := lt_node _ _ _ _
      rw [Zk_ff, eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · rw [← eZ] at h; exact exm_in (.inl (ih la a' hu _ _ h))
      · rw [← eZ] at h; exact exm_in (.inr (.inl (ih lb b' hu _ _ h)))
      · rw [← eZ] at h; exact exm_in (.inr (.inr (ih lc c' hu _ _ (Zk_pow hu h))))
      · exact absurd h.symm n6
  · -- h(x,y): through the sum
    obtain ⟨p, q, -, eZ⟩ := Zk_hh n x y
    refine sum (.inl (by rw [e]; simp [hh])) ?_
    rw [e, eZ] at h
    rw [e, eZ, t3_node]
    exact (emb_sub h).2.2
  · -- κ_b(x): through the sum
    refine sum (.inr (by rw [e]; simp [kk])) ?_
    rw [e, Zk_kk hb] at h
    rw [e, Zk_kk hb, t3_node]
    exact (emb_sub h).2.2
  · -- f(x,y,z)
    have eZ : Zk n u = node (1 + 1) (Zk n x) (Zk n y) (node 1 (Zk n z) (atom 1) (atom 0)) := by rw [e, Zk_ff]
    rcases fk_iff.mp hv with rfl | ⟨x', rfl, a'⟩ | ⟨x', y', rfl, a', b'⟩ | ⟨b', x', rfl, hb', a'⟩ | ⟨x', y', z', rfl, a', b', c'⟩
    · rw [Zk_cc, eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
      exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h (Zk_atom a _ _)]
    · have l : x' < gg x' := (lt_node _ _ _ _).2.2
      rw [Zk_gg a', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h; exact exm_in (.inr (.inr (ih l a' hu _ _ h)))
      · exact absurd h n6
    · obtain ⟨la, lb, -⟩ : x' < hh x' y' ∧ y' < hh x' y' ∧ _ := lt_node _ _ _ _
      obtain ⟨p', q', pq', eZ'⟩ := Zk_hh m x' y'
      rw [eZ', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h
        rcases pq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases low (.inl rfl) h with h | h
        exacts [exm_in (.inl (ih la a' hu _ _ h)), exm_in (.inr (.inl (ih lb b' hu _ _ h))), exm_in (.inr (.inl (ih lb b' hu _ _ h))), exm_in (.inl (ih la a' hu _ _ h))]
      · exact absurd h (Zk_atom a _ _)
    · rw [Zk_kk hb', eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
      · exact absurd h not_atom
      · exact absurd h not_atom
      · rw [← eZ] at h; exact exm_in (.inr (.inl (ih (lt_node _ _ _ _).2.1 a' hu _ _ (inK hb' h))))
      · exact absurd h (Zk_atom a _ _)
    · obtain ⟨la, lb, lc⟩ : x' < ff x' y' z' ∧ y' < ff x' y' z' ∧ z' < ff x' y' z' := lt_node _ _ _ _
      rw [Zk_ff, eZ] at h
      rcases emb_nn.mp h with (h | h | h) | ⟨-, h1, h2, h3⟩
      · rw [← eZ] at h; exact exm_in (.inl (ih la a' hu _ _ h))
      · rw [← eZ] at h; exact exm_in (.inr (.inl (ih lb b' hu _ _ h)))
      · rw [← eZ] at h; exact exm_in (.inr (.inr (ih lc c' hu _ _ (Zk_pow hu h))))
      · rw [e]; exact exm_nn.mpr (.inr (.inl ⟨rfl, ih la a' a _ _ h1, ih lb b' b _ _ h2, ih lc c' c _ _ (Zk_pow c (emb_sub h3).1)⟩))
/-- **Lemma 9**: if the tree of Jk n u is embedded in that of Jk m v, then u is embedded in v, with exchange in h. -/
theorem Zk_refl (hu : Fk u) (hv : Fk v) (h : Emb (Zk n u) (Zk m v)) : Exm u v := by
  have := (Zk_both v (pair n m) u hv hu).1; rw [fst_pair, snd_pair] at this; exact this h

/-! ### From canonical codes to terms -/

/-- **If each sequence of canonical codes has a good pair under covering, then each sequence of terms over c, g, h, f and the κ_b has a good pair**, in every model of RCA₀. -/
theorem covc_good_fk (w : GoodPairs {U : 𝔐.N | Cod U} Cov) : GoodPairs {t : 𝔐.N | Fk t} Exm := by
  obtain ⟨H, h, v⟩ := fn_set (𝔐 := 𝔐) (g := fun t => prt (Jk 0 t)) (by rdd [fn_prt.app1, fn_Jk.app2])
  intro F f dom
  obtain ⟨i, j, l, e⟩ := w.pullback h (D := {t : 𝔐.N | Fk t}) (fun t k => by rw [v]; exact Urd.cod_print (Jk_leg k 0)) F f dom
  rw [v, v] at e
  have hi := Jk_leg (dom i) 0
  have hj := Jk_leg (dom j) 0
  have L {p : 𝔐.N} (h : Leg p) : Ls (prt p) := by unfold prt; exact Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (Urd.leg_can h) 0).1.1
  have k := (Rco.cov_rows (Urd.leg_can hi) (Urd.leg_can hj) (Urd.prs_rows (Urd.leg_can hi)).2.symm (Urd.prs_rows (Urd.leg_can hj)).2.symm (L hi) (L hj) (rcg_of_cod (Urd.cod_print hi)) (rcg_of_cod (Urd.cod_print hj))).mp e
  rw [Jk_can (dom i), Jk_can (dom j)] at k
  exact ⟨i, j, l, Zk_refl (dom i) (dom j) k⟩

end LogicUnity.CrossRepo.WeakBase.NxE.Clo
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.Clo.Jk_can
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.Clo.Zk_refl
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.Clo.covc_good_fk
