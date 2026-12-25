import LogicUnity.CrossRepo.RoadWeakBaseCovLowLab

/-!
# WEAK BASE, the well-order for the covering, upper side: the terms behind canonical tapes, part 1: the reading

After `cover-order/PROOF.md`, section 2. **The trees themselves serve as terms.** With b a label (the tree of ω^b, `Lb`):
* **`Cp t`**: t is c = a₂, or b₃(a₀, a₀, x), b₂(x, y, z), b₀(x, y, a₀), or `Kl x b` (x with the factor ω^(ω^b)), with parts x, y, z of the same kind; the third place of b₂ may also be n = a₀.
* `lE e`: the label with the word of the notation e (`ww_lE`), for each notation, by recursion.
* `cp_rd`: over a list of such trees, the word of a sorted sum is read as such a tree.
* **`cp_can`**: the tree of the canonical source of each legal source is in `Cp`.
-/

namespace LogicUnity.CrossRepo.WeakBase.NxE.Clo.Cut
variable {𝔐 : Model.{0}} [RCA0 𝔐] {x y z a b e f r s t u v w n m p q c d i j k P T X : 𝔐.N}
open RCA0 Ktc Skl

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The class of terms -/

open Classical in
theorem cp_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = cc ∨ (t = node (1 + 1 + 1) (atom 0) (atom 0) (t3 t) ∧ F (t3 t) = 1) ∨ (t = node (1 + 1) (t1 t) (t2 t) (t3 t) ∧ F (t1 t) = 1 ∧ F (t2 t) = 1 ∧ (t3 t = atom 0 ∨ F (t3 t) = 1)) ∨
    (t = node 0 (t1 t) (t2 t) (atom 0) ∧ F (t1 t) = 1 ∧ F (t2 t) = 1) ∨ (t = Kl (lP t) (t2 t) ∧ Lb (t2 t) ∧ F (lP t) = 1) then 1 else 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = cc ∨ (t = node (1 + 1 + 1) (atom 0) (atom 0) (t3 t) ∧ ent s (t3 t) = 1) ∨ (t = node (1 + 1) (t1 t) (t2 t) (t3 t) ∧ ent s (t1 t) = 1 ∧ ent s (t2 t) = 1 ∧ (t3 t = atom 0 ∨ ent s (t3 t) = 1)) ∨
    (t = node 0 (t1 t) (t2 t) (atom 0) ∧ ent s (t1 t) = 1 ∧ ent s (t2 t) = 1) ∨ (t = Kl (lP t) (t2 t) ∧ Lb (t2 t) ∧ ent s (lP t) = 1) then 1 else 0) (by unfold cc; tdd [fn_Kl.app2, fn_lP.app1, fn_tb.app1, sig_lb.ap1])
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  by_cases t0 : t = 0
  · have h0 (j x y z : 𝔐.N) : t ≠ node j x y z := fun h => node_ne j x y z (h.symm.trans t0)
    have hk : t ≠ Kl (lP t) (t2 t) := h0 _ _ _ _
    simp only [h0, hk, false_and, or_false]
  · rw [val _ (t1_lt t0), val _ (t2_lt t0), val _ (t3_lt t0)]
    by_cases k : t = Kl (lP t) (t2 t)
    · have l := (lt_Kl (lP t) (t2 t)).1; rw [← k] at l; rw [val _ l]
    · simp only [k, false_and]
/-- **t is a term behind a canonical tape.** -/
def Cp (t : 𝔐.N) : Prop := cp_ex.choose t = 1
theorem sig_cp : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Cp (v 0) := by unfold Cp; rdd [(cp_ex (𝔐 := 𝔐)).choose_spec.1.app1]
theorem cp_def : Cp t ↔ t = cc ∨ (t = node (1 + 1 + 1) (atom 0) (atom 0) (t3 t) ∧ Cp (t3 t)) ∨ (t = node (1 + 1) (t1 t) (t2 t) (t3 t) ∧ Cp (t1 t) ∧ Cp (t2 t) ∧ (t3 t = atom 0 ∨ Cp (t3 t))) ∨
    (t = node 0 (t1 t) (t2 t) (atom 0) ∧ Cp (t1 t) ∧ Cp (t2 t)) ∨ (t = Kl (lP t) (t2 t) ∧ Lb (t2 t) ∧ Cp (lP t)) := by
  conv_lhs => rw [Cp, cp_ex.choose_spec.2]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false one_ne.symm h
theorem cp_cc : Cp (cc : 𝔐.N) := cp_def.mpr (.inl rfl)
theorem cp_g (h : Cp x) : Cp (node (1 + 1 + 1) (atom 0) (atom 0) x) := cp_def.mpr (.inr (.inl (by rw [t3_node]; exact ⟨rfl, h⟩)))
theorem cp_f (h : Cp x) (k : Cp y) (l : z = atom 0 ∨ Cp z) : Cp (node (1 + 1) x y z) := cp_def.mpr (.inr (.inr (.inl (by rw [t1_node, t2_node, t3_node]; exact ⟨rfl, h, k, l⟩))))
theorem cp_h (h : Cp x) (k : Cp y) : Cp (node 0 x y (atom 0)) := cp_def.mpr (.inr (.inr (.inr (.inl (by rw [t1_node, t2_node]; exact ⟨rfl, h, k⟩)))))
theorem cp_k (h : Lb b) (k : Cp x) : Cp (Kl x b) := cp_def.mpr (.inr (.inr (.inr (.inr (by rw [lP_Kl, t2_Kl]; exact ⟨rfl, h, k⟩)))))
/-- **The five kinds of terms.** -/
theorem cp_cases (h : Cp t) : t = cc ∨ (∃ x, t = node (1 + 1 + 1) (atom 0) (atom 0) x ∧ Cp x) ∨ (∃ x y z, t = node (1 + 1) x y z ∧ Cp x ∧ Cp y ∧ (z = atom 0 ∨ Cp z)) ∨ (∃ x y, t = node 0 x y (atom 0) ∧ Cp x ∧ Cp y) ∨
    ∃ x b, t = Kl x b ∧ Lb b ∧ Cp x := by
  rcases cp_def.mp h with h | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a, b⟩
  exacts [.inl h, .inr (.inl ⟨_, h, a⟩), .inr (.inr (.inl ⟨_, _, _, h, a⟩)), .inr (.inr (.inr (.inl ⟨_, _, h, a⟩))), .inr (.inr (.inr (.inr ⟨_, _, h, a, b⟩)))]

/-! ### The label of a notation -/

open Classical in
theorem cat_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ t u, F t u = if u = Kl (lP u) (t2 u) then Kl (F t (lP u)) (t2 u) else t := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun t u s => if u = Kl (lP u) (t2 u) then Kl (ent s (pair t (lP u))) (t2 u) else t) (by tdd [fn_Kl.app2, fn_lP.app1, fn_tb.app1, fn_fp.app2])
  refine ⟨F, hF, fun t u => ?_⟩
  obtain ⟨s, h, val⟩ := e t u
  rw [h]; split_ifs with k
  · have l := (lt_Kl (lP u) (t2 u)).1; rw [← k] at l
    rw [val _ _ (add_lt_add_right l t)]
  · rfl
/-- The label of the sum of two exponents: the terms of u after those of t. -/
noncomputable def cat (t u : 𝔐.N) : 𝔐.N := cat_ex.choose t u
theorem fn_cat : Fn fun v : Fin 2 → 𝔐.N => cat (v 0) (v 1) := cat_ex.choose_spec.1
theorem cat_L0 (t : 𝔐.N) : cat t L0 = t := by rw [cat, cat_ex.choose_spec.2, if_neg L0_lab]
theorem cat_Kl (t P b : 𝔐.N) : cat t (Kl P b) = Kl (cat t P) b := by rw [cat, cat_ex.choose_spec.2, lP_Kl, t2_Kl, if_pos rfl]; rfl
theorem cat_spec (ht : Lb t) (hu : Lb u) : Lb (cat t u) ∧ ww (cat t u) = wjoin thr (ww t) (ww u) := by
  refine strong1 (R := fun u => Lb u → Lb (cat t u) ∧ ww (cat t u) = wjoin thr (ww t) (ww u)) (by rdd [sig_lb.ap1, fn_ww.app1, fn_wjoin.app3, fn_cat.app2]) (fun u ih h => ?_) u hu
  rcases lb_cases h with rfl | ⟨P, b, rfl, hP, hb⟩
  · rw [cat_L0, ww_L0]; exact ⟨ht, by rw [wjoin, wsh_nil]; exact (pu_ww ht).1.symm⟩
  · obtain ⟨a, k⟩ := ih _ (lt_Kl _ _).1 hP
    rw [cat_Kl]
    exact ⟨lb_Kl.mpr ⟨a, hb⟩, by rw [ww_Kl, ww_Kl, k, wjoin_as (pu_ww hP).1 (raise_spec (pu_ww hb)).1.1]⟩
open Classical in
theorem cpk_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ t k, F t k = if k = 0 then L0 else cat (F t (pd k)) t := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun t k s => if k = 0 then L0 else cat (ent s (pair t (pd k))) t) (by unfold L0; tdd [fn_cat.app2])
  refine ⟨F, hF, fun t k => ?_⟩
  obtain ⟨s, h, val⟩ := e t k
  rw [h]; split_ifs with k0
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt k0) t)]
/-- k copies of t. -/
noncomputable def cpk (t k : 𝔐.N) : 𝔐.N := cpk_ex.choose t k
theorem fn_cpk : Fn fun v : Fin 2 → 𝔐.N => cpk (v 0) (v 1) := cpk_ex.choose_spec.1
theorem cpk_spec (ht : Lb t) (k : 𝔐.N) : Lb (cpk t k) ∧ ww (cpk t k) = cps (ww t) k := by
  refine strong1 (R := fun k => Lb (cpk t k) ∧ ww (cpk t k) = cps (ww t) k) (by rdd [sig_lb.ap1, fn_ww.app1, fn_cps.app2, fn_cpk.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [cpk, cpk_ex.choose_spec.2, if_pos rfl, ww_L0, cps_zero]; exact ⟨lb_L0, rfl⟩
  · obtain ⟨a, e⟩ := ih k (lt_succ_self k)
    have d : cpk t (k + 1) = cat (cpk t k) t := by rw [cpk, cpk_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl
    obtain ⟨a', e'⟩ := cat_spec a ht
    rw [d, cps_succ, e', e]; exact ⟨a', rfl⟩
open Classical in
theorem lE_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ e, F e = if e = 0 then L0 else cat (cpk (Kl L0 (F (ex e))) (co e + 1)) (F (re e)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun e s => if e = 0 then L0 else cat (cpk (Kl L0 (ent s (ex e))) (co e + 1)) (ent s (re e))) (by unfold L0; tdd [fn_cat.app2, fn_cpk.app2, fn_Kl.app2, fn_tb.app1, fn_fp.app2, Fn.ex, Fn.co, Fn.re])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; split_ifs with x0
  · rfl
  · rw [val _ (ex_lt x0), val _ (re_lt x0)]
/-- **The label of a notation.** -/
noncomputable def lE (e : 𝔐.N) : 𝔐.N := lE_ex.choose e
theorem fn_lE : Fn fun v : Fin 1 → 𝔐.N => lE (v 0) := lE_ex.choose_spec.1
/-- **Each notation has a label with the same word.** -/
theorem ww_lE (e : 𝔐.N) : Lb (lE e) ∧ ww (lE e) = pwW e := by
  refine strong1 (R := fun e => Lb (lE e) ∧ ww (lE e) = pwW e) (by rdd [sig_lb.ap1, fn_ww.app1, fn_pwW.app1, fn_lE.app1]) (fun e ih => ?_) e
  by_cases e0 : e = 0
  · rw [e0, lE, lE_ex.choose_spec.2, if_pos rfl, ww_L0, pwW_zero]; exact ⟨lb_L0, rfl⟩
  · obtain ⟨a, h⟩ := ih _ (ex_lt e0)
    obtain ⟨a', h'⟩ := ih _ (re_lt e0)
    have d : lE e = cat (cpk (Kl L0 (lE (ex e))) (co e + 1)) (lE (re e)) := by rw [lE, lE_ex.choose_spec.2, if_neg e0]; rfl
    have q := lb_Kl.mpr ⟨lb_L0, a⟩
    have g : ww (Kl L0 (lE (ex e))) = cons 0 (whi (pwW (ex e))) := by
      rw [ww_Kl, ww_L0, wjoin, app_nil, leng_nil, h, wsh_zero (raise_spec (h ▸ pu_ww a)).1.1]
    obtain ⟨b, k⟩ := cpk_spec q (co e + 1)
    obtain ⟨b', k'⟩ := cat_spec b a'
    have q' : pwW e = _ := pwW_ex.choose_spec.2 e
    rw [if_neg e0] at q'
    rw [d, k', k, g, h', q']; exact ⟨b', rfl⟩

/-! ### The reading over a list -/

/-- **Over a list T, a factor in front is a node.** -/
theorem sA_Kl (hP : Lb P) (hb : Lb b) (h : c < d) (T : 𝔐.N) : sA T (rdg d c (Kl P b)) = Kl (sA T (rdg d c P)) b := by
  have l : d < d + 1 + leng (ww P) := (lt_succ_self d).trans_le le_self_add
  have v0 : lv (rdg d c P) ≠ 0 := by have := (rdg_all P d (pair c 0) hP (by rwa [fst_pair])).2.1; rwa [fst_pair] at this
  rw [rdg_Kl hP hb c d h fun T => rdg_all _ _ _, Kl]
  split_ifs with b0
  · rw [sA_loop, if_neg v0, sA_say', b0, fp_L0]; rfl
  · have J := (rdg_all b (d + 1 + leng (ww P)) (pair d T) hb (by rwa [fst_pair])).2.2.2 b0
    rw [fst_pair, snd_pair] at J
    rw [sA_loop, if_neg ((lv_seq (s := rdg d c P) (t := _)).mpr (.inl v0)), sA_seq, J.2.2, rdg_lab hb l, fp_ne b0]
theorem cp_rdg (ht : Lb t) (h : c < d) (l : c < leng T) (hT : Cp (nth T c)) : Cp (sA T (rdg d c t)) := by
  refine strong1 (R := fun t => Lb t → Cp (sA T (rdg d c t))) (by tdd [sig_lb.ap1, sig_cp.ap1, fn_sA.app2, fn_rdg.app3]) (fun t ih h' => ?_) t ht
  rcases lb_cases h' with rfl | ⟨P, b, rfl, hP, hb⟩
  · rw [rdg_L0, sA_say, if_pos l]; exact hT
  · rw [sA_Kl hP hb h]; exact cp_k hb (ih _ (lt_Kl _ _).1 hP)
/-- The reading of a term, appended to a script, is a sequence. -/
theorem sap_rdg (ht : Lb t) (h : c < d) (x : 𝔐.N) : sap x (rdg d c t) = seq x (rdg d c t) := by
  by_cases t0 : t = L0
  · rw [t0, rdg_L0, sap_say]
  · obtain ⟨-, -, -, q⟩ := rdg_all t d (pair c 0) ht (by rwa [fst_pair])
    rw [fst_pair] at q
    obtain ⟨k, l, -⟩ := q t0
    have w := ws_rdg d c t
    rw [k] at w ⊢
    rw [sap_loop (ws_loop.mp w).1 (ws_loop.mp w).2, if_neg l]
/-- The letters of a word over the base d, raised. -/
theorem wsh_wtg (h : Wl w) (d n : 𝔐.N) : wsh d n (wtg d w) = wtg (d + n) w := by
  refine strong1 (R := fun w => Wl w → wsh d n (wtg d w) = wtg (d + n) w) (by rdd [sig_wl.ap1, fn_wtg.app2, fn_wsh.app3]) (fun w ih h => ?_) w h
  by_cases w0 : w = 0
  · rw [w0, wtg_nil, wtg_nil, wsh_nil]
  · obtain ⟨e, h'⟩ := h.eq w0
    rw [e, wtg_cons, wtg_cons, wsh_cons, ih _ (tl_lt w0) h']
    refine congrArg (cons · _) ?_
    split_ifs with a b b
    · exact absurd b (lt_irrefl _)
    · rfl
    · exact absurd b (le_self_add.trans le_self_add).not_gt
    · ac_rfl
theorem digs_ne (h : s ≠ 0) (d i : 𝔐.N) : digs d i s = wjoin d (dig d i (xp s)) (digs d (i + 1) (tl s)) := by rw [digs, digs_ex.choose_spec.2, if_neg h]; rfl
/-- The word of a sorted sum is a word over d. -/
theorem digs_wl (g : Go s) (h : i + leng s ≤ d) : Wl (digs d i s) ∧ Scp d (digs d i s) := by
  refine strong2 (R := fun s i => Go s → i + leng s ≤ d → Wl (digs d i s) ∧ Scp d (digs d i s)) (by unfold Scp; rdd [sig_go.ap1, sig_wl.ap1, fn_leng.app1, fn_nth.app2, fn_digs.app3]) (fun s ih i g h => ?_) s i g h
  by_cases s0 : s = 0
  · rw [s0, digs_nil]; exact ⟨wl_nil, fun _ h => (not_lt_nil h).elim⟩
  · obtain ⟨-, n, -, g'⟩ := (go_iff.mp g).resolve_left s0
    rw [leng_ne s0] at h
    obtain ⟨a, b⟩ := ih _ (tl_lt s0) (i + 1) g' (by rw [show i + 1 + leng (tl s) = i + (leng (tl s) + 1) by ac_rfl]; exact h)
    obtain ⟨a', b'⟩ := dig_spec (d := d) (k := i) n ((lt_add_of_pos_right i (_root_.zero_le.trans_lt (lt_succ_self _))).trans_le h)
    rw [digs_ne s0]; exact ⟨wl_join a _ _, scp_join a b' b⟩

end LogicUnity.CrossRepo.WeakBase.NxE.Clo.Cut
