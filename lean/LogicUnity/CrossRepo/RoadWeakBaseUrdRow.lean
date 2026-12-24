import LogicUnity.CrossRepo.RoadWeakBaseUrdList

/-!
# WEAK BASE, unique reading, part 2: the first entries in the rows of a source, in every model of RCA₀ (section 1 of the proof)

* `leng_Tb`: |T_k(j)| = 6k + 2 (`tbl k`), for every number k of the model.
* `Lb_low`, `Lb_fst`, `Lb_snd`: the first entries in L_{k,P,Q}(j), at the row number |T_a| + 4 for a < k, and in the copies of P and Q (U.1).
* `Fr Z`: Z is a tape of rows, begins with F, and no row after the first has the form (0,·,·,3,…). **`fr_RR`** (U.2): each R_k(p), p legal, has it.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Urd
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {a b c d e i j k l m n o p q r w x y z K L P Q U V W X Y Z xs : 𝔐.N}

/-! ### Lengths -/

theorem nu_mono {i j : ℕ} (h : i ≤ j) : (nu i : 𝔐.N) ≤ nu j := by
  rcases h.lt_or_eq with h | rfl
  · exact (nu_lt h).le
  · exact le_rfl
theorem leng_li4 (a b c d : 𝔐.N) : leng (li [a, b, c, d]) = nu 4 := by simp only [li, leng_cons, leng_nil, nu]
theorem leng_Bl (P j k : 𝔐.N) : leng (Bl P j k) = nu 4 + leng P := by rw [Bl, Skl.leng_app, leng_li4, trel, leng_act]
theorem leng_dbl (V A j : 𝔐.N) : leng (dbl V A j) = leng A + leng V := by rw [dbl, Skl.leng_app, trel, leng_act]
/-- |T_k(j)|. -/
def tbl (k : 𝔐.N) : 𝔐.N := k * nu 6 + nu 2
theorem fn_tbl : Fn fun v : Fin 1 → 𝔐.N => tbl (v 0) := by unfold tbl; rdd
theorem tbl_succ (k : 𝔐.N) : tbl (k + 1) = tbl k + nu 6 := by unfold tbl; ring
theorem tbl_zero : tbl (0 : 𝔐.N) = nu 2 := by unfold tbl; ring
theorem leng_Tb (k j : 𝔐.N) : leng (Tb k j) = tbl k := by
  refine strong1 (R := fun k => leng (Tb k j) = tbl k) (by rdd [fn_leng.app1, fn_Tb.app2, fn_tbl.app1]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero, T0, tup, leng_act, tbl_zero]; simp only [li, leng_cons, leng_nil, nu]
  · rw [Tb_succ, Tn, Skl.leng_app, Skl.leng_app, leng_Bl, ih _ (lt_succ_self _), tbl_succ, leng_nil, nu_add 4 2, RCA0.add_zero]; simp only [li, leng_cons, leng_nil, nu]
theorem tbl_mono (h : a ≤ k) : tbl a ≤ tbl k := by
  rw [← mns_add h, tbl, tbl]
  have : (a + mns k a) * nu 6 + nu 2 = a * nu 6 + nu 2 + mns k a * nu 6 := by ring
  rw [this]; exact le_self_add
theorem tbl_lt (h : a < k) : tbl a + nu 6 ≤ tbl k := by rw [← tbl_succ]; exact tbl_mono ((succ_le _ _).mpr h)
theorem leng_Lb (k P Q j : 𝔐.N) : leng (Lb k P Q j) = tbl k + (nu 4 + (leng P + leng Q)) := by rw [Lb, Skl.leng_app, leng_Tb, leng_dbl, leng_Bl, add_assoc]

/-! ### The fixed rows -/

theorem nu_pos4 (h : nu 4 ≤ j) : j ≠ thr ∧ j ≠ 0 ∧ mns j (nu 3) ≠ 0 ∧ mns j 1 ≠ 0 := by
  have h3 : thr < j := thr_lt4.trans_le h
  have h1 : (1 : 𝔐.N) < j := lt_of_lt_of_le (by have : (1 : 𝔐.N) = nu 1 := by simp [nu]
                                                rw [this]; exact nu_lt (by decide)) h
  refine ⟨h3.ne', (thr_pos.trans h3).ne', fun e => ?_, fun e => ?_⟩
  · have := mns_add (h3.le.trans' thr_nu.ge); rw [e, RCA0.add_zero, ← thr_nu] at this; exact h3.ne this
  · have := mns_add h1.le; rw [e, RCA0.add_zero] at this; exact h1.ne this
theorem gr_nod (h : nu 4 ≤ j) (k : 𝔐.N) : Gr (nod j k) := gr_row (.inr (nu_pos4 h).1) _
theorem gr_thr (a b c : 𝔐.N) (s : List 𝔐.N) (m : 𝔐.N) : Gr (row (nu 3 :: a :: b :: c :: s) m) := gr_row (.inl (nu_ne (j := 0) (by decide))) _
theorem fe_row (a m : 𝔐.N) (s : List 𝔐.N) : fe (row (a :: s) m) = a := by simp only [fe, row, li, hd_cons]
theorem gd_li4 (h : nu 4 ≤ j) (k : 𝔐.N) : Gd (li [row [nu 3, nu 4, j, k, k + 1] (nu 2), nod j (k + 1), row [nu 3, nu 4, j, k, k + nu 2, k + nu 3] (nu 3), nod j (k + nu 3)]) :=
  .cons (gr_thr _ _ _ _ _) (.cons (gr_nod h _) (.cons (gr_thr _ _ _ _ _) (.cons (gr_nod h _) .nil)))
theorem gd_Bl (hP : Wt P) (h : nu 4 ≤ j) (hk : nu 4 ≤ k) : Gd (Bl P j k) := by
  rw [Bl]; exact (gd_li4 h k).app (gd_rel hP (nu_pos4 hk).2.2.2 (nu_pos4 hk).2.1)
theorem gd_Tb (h : nu 4 ≤ j) (k : 𝔐.N) : Gd (Tb k j) := by
  refine strong1 (R := fun k => Gd (Tb k j)) (by rdd [sig_gd.ap1, fn_Tb.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero, T0]
    exact gd_up (.cons (gr_thr _ _ _ _ _) (.cons (gr_nod (nu_mono (by decide)) _) .nil)) (nu_mono (by decide)) _
  · rw [Tb_succ, Tn]
    exact (ih _ (lt_succ_self _)).app ((gd_Bl .nil h (h.trans le_self_add)).app (.cons (gr_thr _ _ _ _ _) (.cons (gr_nod h _) .nil)))
theorem gd_Lb (hP : Wt P) (hQ : Wt Q) (h : nu 4 ≤ j) (k : 𝔐.N) : Gd (Lb k P Q j) := by
  have h' : nu 4 ≤ j + leng (Tb k j) := h.trans le_self_add
  rw [Lb, dbl]
  refine (gd_Tb h k).app ((gd_Bl hP h h').app (gd_rel hQ (nu_pos4 h').2.2.1 fun e => ?_))
  rw [leng_Bl] at e
  exact (nu_ne (𝔐 := 𝔐) (i := 4) (j := 0) (by decide)) (le_antisymm ((le_self_add.trans le_add_self).trans e.le) _root_.zero_le)

/-! ### First entries -/

theorem Tb_first (k j : 𝔐.N) : fe (nth (Tb k j) 0) = thr := by
  refine strong1 (R := fun k => fe (nth (Tb k j) 0) = thr) (by unfold fe; tdd [fn_nth.app2, fn_Tb.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero, T0, tup, nth_act, li, nth_zero, fe_rrow, fe_row, up_low, thr_nu]
    · rw [thr_nu]; exact nu_lt (by decide)
    · exact up_zero (nu_lt (i := 0) (by decide)) _
  · rw [Tb_succ, Tn, nth_app1, ih _ (lt_succ_self _)]
    rw [leng_Tb, tbl]; exact (nu_lt (i := 0) (j := 2) (by decide)).trans_le le_add_self
/-- **U.1 (d)**, first part: the row number |T_a| + 4 of T_k(j), a < k, has the first entry 3. -/
theorem Tb_low (h : a < k) (j : 𝔐.N) : fe (nth (Tb k j) (tbl a + nu 4)) = thr := by
  refine strong1 (R := fun k => a < k → fe (nth (Tb k j) (tbl a + nu 4)) = thr) (by unfold fe; tdd [fn_nth.app2, fn_Tb.app2, fn_tbl.app1]) (fun k ih h => ?_) k h
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · exact absurd h (not_lt_zero _)
  · rw [Tb_succ, Tn]
    rcases ((lt_succ_le _ _).mp h).lt_or_eq with q | rfl
    · rw [nth_app1, ih _ (lt_succ_self _) q]
      rw [leng_Tb]; exact (add_lt_add_right (nu_lt (by decide)) _).trans_le (tbl_lt q)
    · have : tbl a + nu 4 = leng (Tb a j) + (leng (Bl 0 j (j + leng (Tb a j))) + 0) := by rw [leng_Tb, leng_Bl, leng_nil, RCA0.add_zero, RCA0.add_zero]
      rw [this, nth_app2, nth_app2, li, nth_zero, fe_row, thr_nu]
theorem lt_Lb (h : m < tbl k) (P Q j : 𝔐.N) : nth (Lb k P Q j) m = nth (Tb k j) m := by rw [Lb, nth_app1 (by rwa [leng_Tb])]
theorem Lb_first (k P Q j : 𝔐.N) : fe (nth (Lb k P Q j) 0) = thr := by
  rw [lt_Lb, Tb_first k j]
  rw [tbl]; exact (nu_lt (i := 0) (j := 2) (by decide)).trans_le le_add_self
theorem Lb_low (h : a < k) (P Q j : 𝔐.N) : fe (nth (Lb k P Q j) (tbl a + nu 4)) = thr := by
  rw [lt_Lb, Tb_low h]; exact (add_lt_add_right (nu_lt (by decide)) _).trans_le (tbl_lt h)
theorem nth_li4 (a b c d z m : 𝔐.N) : nth (app (li [a, b, c, d]) z) (nu 4 + m) = nth z m := by rw [← leng_li4 a b c d, nth_app2]
/-- In the copy of P the first entry is 0 only where it is 0 in P. -/
theorem Lb_fst (h : m < leng P) (k Q j : 𝔐.N) : fe (nth (Lb k P Q j) (tbl k + (nu 4 + m))) = 0 ↔ fe (nth P m) = 0 := by
  rw [Lb, ← leng_Tb k j, nth_app2, dbl, nth_app1, Bl, nth_li4, trel, nth_act, fe_rrow (rel_zero _ _), rel_eq0]
  rw [leng_Bl]; exact add_lt_add_right h _
/-- The same for the copy of Q. -/
theorem Lb_snd (k P Q j r : 𝔐.N) : fe (nth (Lb k P Q j) (tbl k + (nu 4 + (leng P + r)))) = 0 ↔ fe (nth Q r) = 0 := by
  rw [Lb, ← leng_Tb k j, nth_app2, dbl, ← add_assoc (nu 4), ← leng_Bl P j (j + leng (Tb k j)), nth_app2, trel, nth_act, fe_rrow (rel_zero _ _), rel_eq0]

/-! ### The rows of a word -/

theorem wr_ne0 (h : w ≠ 0) (c xs : 𝔐.N) : wr c xs w = app (pce c xs (hd w)) (wr c (snc xs (leng (pce c xs (hd w)))) (tl w)) := by rw [wr, wr_ex.choose_spec.2, if_neg h]; rfl
theorem pce_kid (h : i < d) (L o K xs : 𝔐.N) : pce (dat L o d K) xs i = tup o (tot xs) (dbl (nth K i) L o) := by
  rw [pce, dat]; simp only [fst_pair, snd_pair]; rw [if_pos h]
theorem pce_link (h : d ≤ i) (L o K xs : 𝔐.N) : pce (dat L o d K) xs i = cons (nod (o + tot (tak xs (mns i d))) (o + tot xs)) 0 := by
  rw [pce, dat]; simp only [fst_pair, snd_pair]; rw [if_neg h.not_gt]
theorem leng_kid (h : i < d) (L o K xs : 𝔐.N) : leng (pce (dat L o d K) xs i) = leng L + leng (nth K i) := by rw [pce_kid h, tup, leng_act, leng_dbl]
theorem leng_link (h : d ≤ i) (L o K xs : 𝔐.N) : leng (pce (dat L o d K) xs i) = 1 := by rw [pce_link h, leng_cons, leng_nil, _root_.zero_add]
theorem gd_pce (hL : Gd L) (L0 : L ≠ 0) (ho : nu 4 ≤ o) (hK : ∀ i, i < d → Wt (nth K i)) (xs i : 𝔐.N) : Gd (pce (dat L o d K) xs i) := by
  rcases lt_or_ge i d with h | h
  · rw [pce_kid h, dbl]
    refine gd_up (hL.app (gd_rel (hK i h) (nu_pos4 ho).2.2.1 fun e => ?_)) ho _
    exact L0 (leng_eq_zero.mp (le_antisymm (le_add_self.trans e.le) _root_.zero_le))
  · rw [pce_link h]; exact .cons (gr_nod (ho.trans le_self_add) _) .nil
theorem gd_wr (hL : Gd L) (L0 : L ≠ 0) (ho : nu 4 ≤ o) (hK : ∀ i, i < d → Wt (nth K i)) (w xs : 𝔐.N) : Gd (wr (dat L o d K) xs w) := by
  refine strong2 (R := fun w xs => Gd (wr (dat L o d K) xs w)) (by rdd [sig_gd.ap1, fn_wr.app3]) (fun w ih xs => ?_) w xs
  by_cases w0 : w = 0
  · rw [w0, wr_nil]; exact .nil
  · rw [wr_ne0 w0]; exact (gd_pce hL L0 ho hK _ _).app (ih _ (tl_lt w0) _)

/-! ### The rows of a source -/

theorem leng_Rl (k K : 𝔐.N) : leng (Rl k K) = leng K := by
  refine strong1 (R := fun K => leng (Rl k K) = leng K) (by rdd [fn_leng.app1, fn_Rl.app2]) (fun K ih => ?_) K
  by_cases h : K = 0
  · rw [h, Rl_nil]
  · rw [Rl, RR_ex.choose_spec.choose_spec.2.2.2, if_neg h, leng_cons, leng_ne h, ← ih _ (tl_lt h)]; rfl
theorem nth_Rl (k K i : 𝔐.N) (h : i < leng K) : nth (Rl k K) i = RR k (nth K i) := by
  refine strong2 (R := fun K i => i < leng K → nth (Rl k K) i = RR k (nth K i)) (by rdd [fn_leng.app1, fn_Rl.app2, fn_nth.app2, fn_RR.app2]) (fun K ih i h => ?_) K i h
  by_cases K0 : K = 0
  · rw [K0, leng_nil] at h; exact absurd h (not_lt_zero _)
  have e : Rl k K = cons (RR k (hd K)) (Rl k (tl K)) := by conv_lhs => rw [Rl, RR_ex.choose_spec.choose_spec.2.2.2, if_neg K0]
                                                           rfl
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [e, nth_zero, Skl.nth_hd K0]
  · rw [e, nth_succ, nth_ne K0]; rw [leng_ne K0] at h; exact ih _ (tl_lt K0) _ (lt_of_add_lt_add_right h)

/-- Z is a tape of rows, begins with F, and only its first row has the form (0,·,·,3,…). -/
def Fr (Z : 𝔐.N) : Prop := Wt Z ∧ Gd (tl Z) ∧ tak Z (nu 5) = fac ∧ nu 5 ≤ leng Z
theorem sig_fr : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fr (v 0) := by unfold Fr; tdd [sig_wt.ap1, sig_gd.ap1, fn_tak.app2, fn_leng.app1]
theorem leng_fac : leng (fac : 𝔐.N) = nu 5 := by simp only [fac, li, leng_cons, leng_nil, nu]
theorem fr_fac : Fr (fac : 𝔐.N) := by
  have w : Wt (fac : 𝔐.N) := .cons (wr_row _ _) (.cons (wr_row _ _) (.cons (wr_row _ _) (.cons (wr_row _ _) (.cons (wr_row _ _) .nil))))
  refine ⟨w, ?_, ?_, leng_fac.ge⟩
  · rw [fac, li, tl_cons]
    refine .cons (gr_thr _ _ _ _ _) (.cons (gr_thr _ _ _ _ _) (.cons (gr_row (.inl (nu_ne (j := 0) (by decide))) _) (.cons (gr_row (.inr ?_) _) .nil)))
    rw [thr_nu]; exact nu_ne (by decide)
  · have := tak_leng w.1 (0 : 𝔐.N); rwa [app_zero w.1, leng_fac] at this
theorem Fr.ne (h : Fr Z) : Z ≠ 0 := fun k => by have := h.2.2.2; rw [k, leng_nil] at this; exact (nu_lt (𝔐 := 𝔐) (i := 0) (j := 5) (by decide)).not_ge this
theorem tak_app_le (h : n ≤ leng a) (b : 𝔐.N) : tak (app a b) n = tak a n := by
  refine strong2 (R := fun a n => n ≤ leng a → tak (app a b) n = tak a n) (by rdd [fn_tak.app2, fn_app.app2, fn_leng.app1]) (fun a ih n h => ?_) a n h
  by_cases a0 : a = 0
  · rw [a0, leng_nil] at h; rw [le_antisymm h _root_.zero_le, tak_zero, tak_zero]
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [tak_zero, tak_zero]
  · rw [app_cs a0, tak_cons, tak_ne a0, ih _ (tl_lt a0) _ (by rw [leng_ne a0] at h; exact le_of_add_le_add_right h)]
theorem Fr.app (h : Fr P) (k : Gd X) : Fr (app P X) := by
  refine ⟨h.1.app k.wt, ?_, by rw [tak_app_le h.2.2.2, h.2.2.1], h.2.2.2.trans (by rw [Skl.leng_app]; exact le_self_add)⟩
  rw [app_cs h.ne, tl_cons]; exact h.2.1.app k
theorem Fr.first (h : Fr Z) : fe (nth Z 0) = 0 := by
  have e := h.2.2.1
  rw [show (nu 5 : 𝔐.N) = nu 4 + 1 from rfl, tak_ne h.ne] at e
  rw [Skl.nth_hd h.ne, ← hd_cons (hd Z) (tak (tl Z) (nu 4)), e, fac, li, hd_cons, fe_row]
/-- **U.2**: no row after the first is of the form (0,·,·,3,…). -/
theorem Fr.later (h : Fr Z) (n0 : n ≠ 0) (l : n < leng Z) (a : fe (nth Z n) = 0) (b : ff (nth Z n) = thr) : False := by
  obtain ⟨n, rfl⟩ := (zero_or_succ n).resolve_left n0
  rw [nth_ne h.ne] at a b
  rw [leng_ne h.ne] at l
  exact (h.2.1.2 n (lt_of_add_lt_add_right l)).2 ⟨a, b⟩
theorem slo_ge (U : 𝔐.N) : nu 4 ≤ slo U := by rw [slo]; exact le_add_self
theorem Lb_ne0 (k P Q j : 𝔐.N) : Lb k P Q j ≠ 0 := Lb_ne k P Q j

/-- The rows of the blocks of a move. -/
noncomputable def blk (k P Q K w : 𝔐.N) : 𝔐.N := wr (dat (Lb k P Q (slo (frs k P Q))) (slo (frs k P Q)) (leng K) (Rl k K)) 0 w
theorem fn_blk : Fn fun v : Fin 5 → 𝔐.N => blk (v 0) (v 1) (v 2) (v 3) (v 4) := by unfold blk; rdd [fn_wr.app3, fn_dat.app4, fn_Lb.app4, fn_slo.app1, fn_frs.app3, fn_leng.app1, fn_Rl.app2]
theorem RR_blk (k p q K w : 𝔐.N) : RR k (mov p q K w) = app (RR k p) (app (Lb k (RR k p) (RR k q) (slo (RR k p))) (blk k (RR k p) (RR k q) K w)) := by
  rw [RR_mov, mvR, ← app_as]; congr 1

theorem fr_RR (p : 𝔐.N) (h : Leg p) (k : 𝔐.N) : Fr (RR k p) := by
  refine strong2 (R := fun p k => Leg p → Fr (RR k p)) (by rdd [sig_leg.ap1, sig_fr.ap1, fn_RR.app2]) (fun p ih k h => ?_) p k h
  rcases leg_iff.mp h with rfl | ⟨e, l⟩ | ⟨e, l1, l2, ⟨-, l3⟩, -⟩
  · rw [RR_seed]; exact fr_fac
  · have : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
    rw [e, RR_rai]; exact ih _ (tl_lt this) _ l
  · have p0 : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
    obtain ⟨a, b, c, -⟩ := mp_lt p0
    rw [e, RR_blk]
    have h1 := ih _ a k l1
    have h2 := ih _ b k l2
    refine h1.app ((gd_Lb h1.1 h2.1 (slo_ge _) k).app (gd_wr (gd_Lb h1.1 h2.1 (slo_ge _) k) (Lb_ne0 _ _ _ _) (slo_ge _) (fun i hi => ?_) _ _))
    rw [nth_Rl _ _ _ hi]; exact (ih _ ((nth_le _ i).trans_lt c) k (l3 i hi)).1
end

end LogicUnity.CrossRepo.WeakBase.Urd
