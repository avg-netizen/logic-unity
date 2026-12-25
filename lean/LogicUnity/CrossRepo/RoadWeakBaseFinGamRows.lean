import LogicUnity.CrossRepo.RoadWeakBaseFinTapSize
import LogicUnity.CrossRepo.RoadWeakBaseRcoCov
import LogicUnity.CrossRepo.RoadWeakBaseKtcUp

/-!
# WEAK BASE: the term of a recognized tape is not much larger than the tape, in every model of RCA₀

`Ktc.D (sh (srcT U))` is the term in `Nt` that stands for the tape U (`Ktc.good_cov`).
* `vz T s`: the weight of the script s over the list T of trees: a letter p counts the nodes of the term of the tree number p, each node of the script counts 4. `wt_sA`: the term of the tree of a script has at most `vz` nodes.
* `vz_proc`, **`vz_rd`**: the script of a word w weighs at most 2^(4ρ + 4), ρ the number of rows of the word.
* **`wt_ts`**: for a legal source p the term of its tree has at most 2^(4r) nodes, r the number of rows of p at any stage k. **`wt_rcg`**: for a recognized tape U the term has at most 2^(4·leng U) nodes.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_add pw_le lt_pw)
open LogicUnity.CrossRepo.WeakBase.Ktc (cc gg hh kk ff D fn_D D_def D_a0 D_a2 D_n0 D_n1 D_n2 D_n3 K fn_K K_a0 K_a1 K_n0 K_n1)
open LogicUnity.CrossRepo.WeakBase.Feq (wn fn_wn wn_kid wn_link wn_nil lb_eq le_wit nu2 nu5)
open LogicUnity.CrossRepo.WeakBase.Rco (ts tsl fn_ts fn_tsl ts_seed ts_rai ts_mov tsl_nth ts_srcT rcg_rows)

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {d i j k p q r s t u w x y z L P Q T U : 𝔐.N}

/-! ### The weight of a script -/

theorem scr3 (h : t ≠ 0) : (∀ z a b c : 𝔐.N, scr t z a b c = a) ∨ (∀ z a b c : 𝔐.N, scr t z a b c = b) ∨ ∀ z a b c : 𝔐.N, scr t z a b c = c := by
  classical
  by_cases h0 : hd t = 0
  · exact .inl fun z a b c => by rw [scr, if_neg h, if_pos h0]
  by_cases h1 : hd t = 1
  · exact .inr (.inl fun z a b c => by rw [scr, if_neg h, if_neg h0, if_pos h1])
  · exact .inr (.inr fun z a b c => by rw [scr, if_neg h, if_neg h0, if_neg h1])
open Classical in
theorem vz_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧
    ∀ T t, F T t = scr t 4 (if tl t < leng T then wt (D (nth T (tl t))) + 4 else 4) (F T (pa t) + F T (pb t) + 4) (F T (pa t) + F 0 (pb t) + 4) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun T t s => scr t 4 (if tl t < leng T then wt (D (nth T (tl t))) + 4 else 4) (ent s (pair T (pa t)) + ent s (pair T (pb t)) + 4)
    (ent s (pair T (pa t)) + ent s (pair 0 (pb t)) + 4)) (by sdd [fn_leng.app1, fn_nth.app2, fn_wt.app1, fn_D.app1])
  refine ⟨F, hF, fun i t => ?_⟩
  obtain ⟨s, h, val⟩ := e i t
  rw [h]
  exact scr_congr (fun h => by rw [val _ _ (add_lt_add_right (pa_lt h) i), val _ _ (add_lt_add_right (pb_lt h) i)])
    fun h => by rw [val _ _ (add_lt_add_right (pa_lt h) i), val 0 _ (add_lt_add_of_le_of_lt (_root_.zero_le (a := i)) (pb_lt h))]
/-- **The weight of a script.** -/
noncomputable def vz (T s : 𝔐.N) : 𝔐.N := vz_ex.choose T s
theorem fn_vz : Fn fun v : Fin 2 → 𝔐.N => vz (v 0) (v 1) := vz_ex.choose_spec.1
theorem vz_def (T t : 𝔐.N) : open Classical in vz T t = scr t 4 (if tl t < leng T then wt (D (nth T (tl t))) + 4 else 4) (vz T (pa t) + vz T (pb t) + 4) (vz T (pa t) + vz 0 (pb t) + 4) := vz_ex.choose_spec.2 T t
theorem vz_nil (T : 𝔐.N) : vz T 0 = 4 := by classical rw [vz_def, scr_nil]
open Classical in
theorem vz_say (T p : 𝔐.N) : vz T (say p) = if p < leng T then wt (D (nth T p)) + 4 else 4 := by rw [vz_def, scr_say, tl_say]
theorem vz_seq (T s t : 𝔐.N) : vz T (seq s t) = vz T s + vz T t + 4 := by classical rw [vz_def, scr_seq, pa_seq, pb_seq]
theorem vz_loop (T s t : 𝔐.N) : vz T (loop s t) = vz T s + vz 0 t + 4 := by classical rw [vz_def, scr_loop, pa_loop, pb_loop]
theorem vz_four (T s : 𝔐.N) : 4 ≤ vz T s := by
  classical
  rw [vz_def]; unfold scr; split_ifs
  exacts [le_rfl, le_add_self, le_rfl, le_add_self, le_add_self]
/-- Without trees a script weighs less. -/
theorem vz_none (T s : 𝔐.N) : vz 0 s ≤ vz T s := by
  classical
  refine strong1 (R := fun s => vz 0 s ≤ vz T s) (by rdd [fn_vz.app2]) (fun s ih => ?_) s
  by_cases h : s = 0
  · rw [h, vz_nil, vz_nil]
  rw [vz_def 0, vz_def T]
  rcases scr3 h with e | e | e <;> rw [e, e]
  · rw [leng_nil, if_neg (not_lt_zero _)]; split_ifs
    exacts [le_add_self, le_rfl]
  · exact add_le_add_left (add_le_add (ih _ (pa_lt h)) (ih _ (pb_lt h))) _
  · exact add_le_add_left (add_le_add_left (ih _ (pa_lt h)) _) _
theorem wt_D1 : wt (D (atom 1 : 𝔐.N)) = 4 := by
  classical
  rw [D_def, if_neg fun h => one_ne (atom_inj.mp h), if_neg (atom_ne_node _ _ _ _ _), if_neg (atom_ne_node _ _ _ _ _), if_neg (atom_ne_node _ _ _ _ _), if_neg (atom_ne_node _ _ _ _ _), wt_ff, wt_cc]; ring
theorem wt_D0 : wt (D (atom 0 : 𝔐.N)) = 4 := by rw [D_a0, wt_gg, wt_cc]; ring
/-- **The term of the tree of a script**, and the label of an exponent. -/
theorem wt_sA (T s : 𝔐.N) : wt (D (sA T s)) ≤ vz T s ∧ wt (K (sA 0 s)) ≤ vz 0 s := by
  classical
  have hE := (sA_ex (𝔐 := 𝔐)).choose_spec.2
  refine strong1 (R := fun s => wt (D (sA T s)) ≤ vz T s ∧ wt (K (sA 0 s)) ≤ vz 0 s) (by rdd [fn_vz.app2, fn_wt.app1, fn_D.app1, fn_K.app1, fn_sA.app2]) (fun s ih => ?_) s
  have a0 : wt (K (atom 0 : 𝔐.N)) = 4 := by rw [K_a0, wt_hh, wt_cc]; ring
  have a1 : wt (K (atom 1 : 𝔐.N)) = 4 := by rw [K_a1, wt_kk, wt_cc]; ring
  by_cases h : s = 0
  · rw [h, sA_nil, sA_nil, vz_nil, vz_nil, wt_D0, a0]; exact ⟨le_rfl, le_rfl⟩
  have f1 := vz_four T s
  have f2 := vz_four 0 s
  have ea := ih _ (pa_lt h)
  have eb := ih _ (pb_lt h)
  constructor
  · rw [vz_def] at f1 ⊢
    rw [sA, hE]
    rcases scr3 h with e | e | e <;> rw [e] at f1 ⊢ <;> rw [e]
    · split_ifs with c
      · exact le_self_add
      · exact wt_D1.le
    · rw [D_n0, wt_hh]
      exact (add_le_add_left (add_le_add ea.1 eb.1) _).trans (add_le_add_right (le_wit 2 (by ring)) _)
    · split_ifs with c
      · exact wt_D0.le.trans f1
      · rw [D_n1, wt_kk]
        exact (add_le_add_left (add_le_add ea.1 eb.2) _).trans (add_le_add_right (le_wit 2 (by ring)) _)
  · rw [vz_def] at f2 ⊢
    rw [sA, hE]
    rcases scr3 h with e | e | e <;> rw [e] at f2 ⊢ <;> rw [e]
    · rw [leng_nil, if_neg (not_lt_zero _), if_neg (not_lt_zero _)]; exact a1.le
    · rw [K_n0, wt_hh]
      exact (add_le_add_left (add_le_add ea.2 eb.2) _).trans (add_le_add_right (le_wit 2 (by ring)) _)
    · split_ifs with c
      · exact a0.le.trans f2
      · rw [K_n1, wt_kk]
        exact (add_le_add_left (add_le_add ea.2 eb.2) _).trans (add_le_add_right (le_wit 2 (by ring)) _)

/-! ### The script of a word -/

theorem vz_sel (T j t : 𝔐.N) : vz T (sl_ex.choose j t) ≤ vz T t := by
  classical
  have hE := (sl_ex (𝔐 := 𝔐)).choose_spec.2
  have hF := (sl_ex (𝔐 := 𝔐)).choose_spec.1
  refine strong1 (R := fun t => vz T (sl_ex.choose j t) ≤ vz T t) (by rdd [fn_vz.app2, hF.app2]) (fun t ih => ?_) t
  rw [hE]
  by_cases h : t = 0
  · rw [h, scr_nil]
  rcases scr3 h with e | e | e <;> rw [e]
  · split_ifs
    · exact le_rfl
    · rw [vz_nil]; exact vz_four _ _
  · rw [vz_seq, vz_def T t, e]; exact add_le_add_left (add_le_add (ih _ (pa_lt h)) (ih _ (pb_lt h))) _
  · rw [vz_loop, vz_def T t, e]; exact add_le_add_left (add_le_add_left (ih _ (pa_lt h)) _) _
theorem vz_fold (T i t x : 𝔐.N) : vz T (fold i x (items t)) ≤ vz T x + 3 * vz T t := by
  classical
  have hE := (items_ex (𝔐 := 𝔐)).choose_spec.2 0
  refine strong2 (R := fun t x => vz T (fold i x (items t)) ≤ vz T x + 3 * vz T t) (by rdd [fn_vz.app2, fn_fold.app3, fn_items.app1]) (fun t ih x => ?_) t x
  by_cases h : t = 0
  · rw [h, items_nil, fold_nil]; exact le_self_add
  have f := vz_four T t
  have sL (s : 𝔐.N) : vz T (sl i s) ≤ vz T s := vz_sel _ _ _
  have sN (s : 𝔐.N) : vz T (sn i s) ≤ vz T s := vz_sel _ _ _
  have sL0 (s : 𝔐.N) : vz 0 (sl i s) ≤ vz T s := (vz_none T _).trans (sL s)
  have it : items t = items_ex.choose 0 t := rfl
  rw [it, hE]
  rcases scr3 h with e | e | e
  · rw [e, fold_cons, fold_nil, stp, e]
    split_ifs
    · rw [vz_loop, vz_say, leng_nil, if_neg (not_lt_zero _)]
      exact (le_wit 4 (by ring) : vz T x + 4 + 4 ≤ vz T x + 3 * 4).trans (add_le_add_right (mul_le _ _ _ _ le_rfl f) _)
    · rw [vz_seq]
      exact (add_le_add_right f _).trans (le_wit (vz T t) (by ring))
  · have q : vz T t = vz T (pa t) + vz T (pb t) + 4 := by rw [vz_def, e]
    rw [e, fold_app, q]
    refine (ih _ (pb_lt h) _).trans ((add_le_add_left (ih _ (pa_lt h) _) _).trans (le_wit 12 (by ring)))
  · have q : vz T t = vz T (pa t) + vz 0 (pb t) + 4 := by rw [vz_def, e]
    rw [e, q]
    split_ifs with c
    · exact (ih _ (pa_lt h) _).trans (le_wit (3 * vz 0 (pb t) + 12) (by ring))
    · rw [fold_cons, fold_nil, stp, e]
      split_ifs
      · rw [vz_seq, vz_loop]
        exact (add_le_add_left (add_le_add_right (add_le_add_left (add_le_add_left (sN _) _) _) _) _).trans (le_wit (2 * vz T (pa t) + 2 * vz 0 (pb t) + 4) (by ring))
      · rw [vz_loop, vz_loop, vz_seq]
        exact (add_le_add_left (add_le_add (add_le_add_left (add_le_add_right (sN _) _) _) (add_le_add_left (add_le_add_left (sL0 _) _) _)) _).trans (le_wit (vz T (pa t) + 2 * vz 0 (pb t)) (by ring))
/-- **The script of a word** weighs at most 2^(4ρ + 4), ρ the number of rows of the word. -/
theorem vz_rd {o N : 𝔐.N} (l1 : 1 ≤ leng L) (hd' : leng T = d) (hT : ∀ p, p < d → wt (D (nth T p)) + 4 ≤ E2 (4 * (leng L + leng (nth N p)))) (hw : Ls w) (i : 𝔐.N) :
    vz T (rd i w) ≤ E2 (4 * wn (dat L o d N) w + 4) := by
  classical
  revert hw
  refine strong2 (R := fun w i => Ls w → vz T (rd i w) ≤ E2 (4 * wn (dat L o d N) w + 4)) (by rdd [sig_ls.ap1, fn_vz.app2, fn_rd.app2, fn_wn.app2, fn_pw.app2]) (fun w ih i h => ?_) w i
  have e4 (x : 𝔐.N) : 4 + 1 ≤ E2 (x + 4) := (add_le_add_left le_add_self 1).trans (lt_pw le_rfl _)
  by_cases w0 : w = 0
  · rw [w0, rd_nil, vz_nil]; exact le_self_add.trans (e4 _)
  obtain ⟨p, w, rfl⟩ : ∃ i v, w = cons i v := ⟨_, _, (Urd.ls_ne h w0).1⟩
  have a := ih w (by have := tl_lt (cons_ne p w); rwa [tl_cons] at this) (i + 1) (ls_cons.mp h)
  obtain ⟨m, hm, q, o1⟩ : ∃ m, wn (dat L o d N) (cons p w) = m + wn (dat L o d N) w ∧ vz T (say p) ≤ E2 (4 * m) ∧ 1 ≤ m := by
    rcases lt_or_ge p d with l | l
    · exact ⟨_, wn_kid l _ _ _ _, by rw [vz_say, hd', if_pos l]; exact hT p l, l1.trans le_self_add⟩
    · refine ⟨1, wn_link l _ _ _ _, ?_, le_rfl⟩
      rw [vz_say, hd', if_neg (not_lt.mpr l)]; exact le_self_add.trans ((e4 0).trans (e2_le (le_of_eq (by ring))))
  rw [rd_cons, proc]
  refine (vz_fold _ _ _ _).trans ((add_le_add q (mul_le _ _ _ _ le_rfl a)).trans ?_)
  rw [hm, show 4 * (m + wn (dat L o d N) w) + 4 = 4 * m + (4 * wn (dat L o d N) w + 4) by ring, E2, E2, E2, pw_add _ (4 * m)]
  obtain ⟨m', rfl⟩ := exists_add_of_le o1
  obtain ⟨A, hA⟩ := exists_add_of_le (le_self_add.trans ((e4 (4 * m')).trans (e2_le (le_of_eq (by ring : 4 * m' + 4 = 4 * (1 + m'))))))
  obtain ⟨B, hB⟩ := exists_add_of_le (le_self_add.trans (e4 (4 * wn (dat L o d N) w)))
  rw [E2] at hA hB
  rw [hA, hB]; exact le_wit (A * B + 3 * A + B) (by ring)

/-! ### The term of a source -/

theorem rows_five (h : Leg p) (k : 𝔐.N) : 1 ≤ leng (RR k p) := by
  rcases Urd.RR_long p k h with e | l
  · rw [e, Urd.leng_fac, nu5]; exact le_wit 4 (by ring)
  · refine le_trans ?_ l
    rw [Urd.tbl]; exact le_trans (le_wit (k * nu 6 + 1) (by rw [nu2]; ring)) le_self_add
/-- **The term of the tree of a legal source** has at most 2^(4r) nodes, r the number of its rows at the stage k. -/
theorem wt_ts (p k : 𝔐.N) (h : Leg p) : wt (D (ts p)) ≤ E2 (4 * leng (RR k p)) := by
  classical
  have wt2 : wt (D (atom (1 + 1) : 𝔐.N)) = 4 := by rw [D_a2, wt_ff, wt_cc]; ring
  have small {p : 𝔐.N} (h : Leg p) (k : 𝔐.N) (e : ts p = atom (1 + 1)) : wt (D (ts p)) ≤ E2 (4 * leng (RR k p)) := by
    rw [e, wt2]
    exact le_self_add.trans ((lt_pw le_rfl 4).trans (e2_le (by calc (4 : 𝔐.N) = 4 * 1 := by ring
                                                              _ ≤ _ := mul_le _ _ _ _ le_rfl (rows_five h k))))
  have key : Leg p → ts p = atom (1 + 1) ∨ wt (D (ts p)) + 3 * k ≤ E2 (4 * leng (RR k p)) := by
    refine strong2 (R := fun p k => Leg p → ts p = atom (1 + 1) ∨ wt (D (ts p)) + 3 * k ≤ E2 (4 * leng (RR k p))) (by unfold atom; rdd [sig_leg.ap1, fn_ts.app1, fn_wt.app1, fn_D.app1, fn_leng.app1, fn_RR.app2, fn_pw.app2]) (fun p ih k h => ?_) p k
    have al {y : 𝔐.N} (l : y < p) (hy : Leg y) (k : 𝔐.N) : wt (D (ts y)) ≤ E2 (4 * leng (RR k y)) := (ih y l k hy).elim (small hy k) le_self_add.trans
    rcases leg_iff.mp h with rfl | ⟨e, l⟩ | ⟨e, l1, l2, ⟨-, l3⟩, l4, -⟩
    · exact .inl ts_seed
    · have lt : tl p < p := tl_lt (by rw [e]; exact cons_ne _ _)
      have i := ih _ lt (k + 1) l
      rw [e, ts_rai, RR_rai]
      by_cases c : ts (tl p) = atom (1 + 1)
      · exact .inl (if_pos c)
      · rw [if_neg c, D_n3, wt_gg]
        exact .inr ((le_of_eq (by ring)).trans (i.resolve_left c))
    · have p0 : p ≠ 0 := by rw [e]; exact cons_ne _ _
      obtain ⟨a, b, c, -⟩ := mp_lt p0
      have q1 := al a l1 k
      have q2 := al b l2 k
      have q3 (j : 𝔐.N) (hj : j < leng (mpk p)) : wt (D (ts (nth (mpk p) j))) ≤ E2 (4 * leng (RR k (nth (mpk p) j))) := al ((nth_le _ _).trans_lt c) (l3 j hj) k
      right
      generalize mp1 p = p1 at *
      generalize mp2 p = p2 at *
      generalize mpk p = N at *
      generalize mpw p = w at *
      rw [e, ts_mov, D_n2, wt_ff, Urd.RR_blk, Skl.leng_app, Skl.leng_app, Urd.leng_Lb, Urd.blk]
      change _ ≤ E2 (4 * (_ + (_ + wn _ _)))
      have q4 := vz_rd (L := Lb k (RR k p1) (RR k p2) (slo (frs k (RR k p1) (RR k p2)))) (T := tsl N) (d := leng N) (N := Rl k N) (o := slo (frs k (RR k p1) (RR k p2)))
        (by rw [Urd.leng_Lb, Urd.tbl]; exact le_trans (le_wit (k * nu 6 + 1) (by rw [nu2]; ring)) le_self_add) (tsl_nth N 0).1 (fun j hj => by
          rw [(tsl_nth N j).2 hj, Urd.nth_Rl _ _ _ hj]
          refine (add_le_add (q3 j hj) ((le_of_eq (by ring) : (4 : 𝔐.N) ≤ 4 * 1).trans (mul_le _ _ _ _ le_rfl (e2_pos (4 * leng (RR k (nth N j))))))).trans ?_
          refine (le_of_eq (by ring)).trans (e2_fac (a := 4 * leng (RR k (nth N j))) (m := 5) 4 ?_ (le_of_eq (by ring)))
          rw [Urd.leng_Lb]; change _ ≤ 4 * (Feq.lb k _ _ + _); rw [lb_eq]
          exact le_wit (24 * k + 20 + 4 * leng (RR k p1) + 4 * leng (RR k p2)) (by ring)) l4 (leng N)
      have q4 := (wt_sA (tsl N) (rd (leng N) w)).1.trans q4
      generalize wn _ w = W at *
      change _ ≤ E2 (4 * (_ + (Feq.lb k _ _ + W)))
      rw [lb_eq]
      generalize leng (RR k p1) = P at *
      generalize leng (RR k p2) = Q at *
      have r := e2_fac (a := 4 * P + 4 * Q + 4 * W + 4) (n := 4 * (P + (k * 6 + 2 + (4 + (P + Q)) + W))) (m := 4 + 3 * k) (24 * k + 20) (le_wit (4 * P) (by ring)) (le_wit (21 * k + 17) (by ring))
      refine le_trans ?_ r
      have q1 := q1.trans (e2_le (le_wit (4 * Q + 4 * W + 4) (by ring) : 4 * P ≤ 4 * P + 4 * Q + 4 * W + 4))
      have q2 := q2.trans (e2_le (le_wit (4 * P + 4 * W + 4) (by ring) : 4 * Q ≤ 4 * P + 4 * Q + 4 * W + 4))
      have q4 := q4.trans (e2_le (le_wit (4 * P + 4 * Q) (by ring) : 4 * W + 4 ≤ 4 * P + 4 * Q + 4 * W + 4))
      have o := e2_pos (4 * P + 4 * Q + 4 * W + 4)
      generalize E2 (4 * P + 4 * Q + 4 * W + 4) = M at *
      calc _ ≤ M + M + M + 1 + 3 * k := add_le_add_left (add_le_add_left (add_le_add (add_le_add q1 q2) q4) _) _
        _ = 3 * M + (1 + 3 * k) * 1 := by ring
        _ ≤ 3 * M + (1 + 3 * k) * M := add_le_add_right (mul_le _ _ _ _ le_rfl o) _
        _ = _ := by ring
  exact (key h).elim (small h k) le_self_add.trans
/-- **The term of a recognized tape** has at most 2^(4·leng U) nodes. -/
theorem wt_rcg (lU : Ls U) (h : Rcg U) : wt (D (sh (srcT U))) ≤ E2 (4 * leng U) := by
  rw [← ts_srcT lU h]
  refine (wt_ts _ 0 (srcT_leg U)).trans (e2_le (mul_le _ _ _ _ le_rfl ?_))
  conv_rhs => rw [← (rcg_rows lU h).1, Skl.leng_app]
  exact le_add_self
end
#print axioms wt_rcg
end LogicUnity.CrossRepo.WeakBase.FinTap
