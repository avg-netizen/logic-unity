import LogicUnity.CrossRepo.RoadWeakBaseUrdCode

/-!
# WEAK BASE, tapes over any base step without a condition on the rows, part 1: the rows of a source, in every model of RCA₀

`lanes/main/agents-2026-12-23/any-base/PROOF.md`, sections 3 and 4. The modules `RoadWeakBaseBas*` have the condition (S3) on a base step: no row (0,·,·,3,…). Here it is left out.

* `Base 𝔐`: a base step of the model, a function T of the model whose values are tapes of one length, not empty, that begin with a row (3,…); for j ≥ 4 the members of T(j) are rows. `Base.of B`: the step given by one tape B, the rows at the place 5. `eps`: the step ε.
* `RR S k p`, `prt S p`: the rows of a source, and the printed tape, over the step S. `prt_eps`: over ε this is `prt` of `RoadWeakBaseTapRow`.
* `Bad r`: the row r has the form (0,·,·,3,…). `Gt t Z`: the row numbers ≥ t of Z are not bad. **`gt_Tb`, `gt_Lb`**: in T_k(j) and in L(j) only the first |T(j)| rows can be bad.
* **`bad_wr`, `cut`** (B.1): if the row number n ≥ 1 of R_k(p) is bad, then R_k(p) has a beginning R_l(u), u legal, that ends at a row number s with s < n < s + |T|, and the row number s begins with 3. In the induction l and u are bounded by k and p, so the statement is Π⁰₁.

The proofs that do not concern (S3) are those of `RoadWeakBaseBasRow`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Bat
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **A base step of the model.** T(j) are the rows for the place j. -/
structure Base (𝔐 : Model.{u}) [RCA0 𝔐] where
  T : 𝔐.N → 𝔐.N
  fn : Fn fun v : Fin 1 → 𝔐.N => T (v 0)
  len : ∀ j, leng (T j) = leng (T 0)
  ne : leng (T 0) ≠ 0
  fst : ∀ j, fe (nth (T j) 0) = thr
  wt : ∀ j, nu 4 ≤ j → Wt (T j)

/-- The step given by the rows B at the place 5: at the place j the entries ≥ 5 are raised by j − 5. -/
noncomputable def Base.of (B : 𝔐.N) (h0 : B ≠ 0) (h1 : fe (nth B 0) = thr) (h2 : Wt B) : Base 𝔐 where
  T j := tup (nu 5) (mns j (nu 5)) B
  fn := by rdd [fn_tup.app3, fn_mns.app2]
  len j := by rw [tup, tup, leng_act, leng_act]
  ne := by rw [tup, leng_act]; exact mt leng_eq_zero.mp h0
  fst j := by
    rw [tup, nth_act, fe_rrow (up_zero (nu_lt (i := 0) (by decide)) _), h1, up_low]
    rw [thr_nu]; exact nu_lt (by decide)
  wt j _ := wt_up h2 _ _
/-- The step ε: the rows (3,4,5,6;1), (0,1,2,5,6,7;3) at the place 5. -/
noncomputable def eps (𝔐 : Model.{u}) [RCA0 𝔐] : Base 𝔐 :=
  .of (li [row [nu 3, nu 4, nu 5, nu 6] 1, nod (nu 5) (nu 6)]) (cons_ne _ _) (by rw [li, nth_zero, fe_row, thr_nu]) (.cons (gr_thr _ _ _ _ _).1 (.cons (gr_nod (nu_mono (by decide)) _).1 .nil))

section
variable {a b c d e i j k l m n o p q r w x y z t K L P Q U V W X Y Z xs : 𝔐.N} {S : Base 𝔐}

/-! ### The rows of a source over the step S -/

attribute [local irreducible] T0 Tn trel tunr tup tdn nod slo Bl dbl snc dat pce
open Classical in
theorem Tb_ex (S : Base 𝔐) : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ j k, A j k = if k = 0 then S.T j else Tn j (A j (pd k)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun j k s => if k = 0 then S.T j else Tn j (ent s (pair j (pd k)))) (by tdd [S.fn.app1, fn_Tn.app2])
  refine ⟨F, hF, fun j k => ?_⟩
  obtain ⟨s, h, val⟩ := e j k
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) j)]
/-- **The base T_k(j).** -/
noncomputable def Tb (S : Base 𝔐) (k j : 𝔐.N) : 𝔐.N := (Tb_ex S).choose j k
theorem fn_Tb (S : Base 𝔐) : Fn fun v : Fin 2 → 𝔐.N => Tb S (v 0) (v 1) := (Tb_ex S).choose_spec.1.app2 (.var 1) (.var 0)
@[simp] theorem Tb_zero (j : 𝔐.N) : Tb S 0 j = S.T j := by rw [Tb, (Tb_ex S).choose_spec.2, if_pos rfl]
@[simp] theorem Tb_succ (k j : 𝔐.N) : Tb S (k + 1) j = Tn j (Tb S k j) := by rw [Tb, (Tb_ex S).choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl
/-- L(j): the base at j, then Bl_P, then Q at the next place. -/
noncomputable def Lb (S : Base 𝔐) (k P Q j : 𝔐.N) : 𝔐.N := app (Tb S k j) (dbl Q (Bl P j (j + leng (Tb S k j))) (j + leng (Tb S k j)))
theorem fn_Lb (S : Base 𝔐) : Fn fun v : Fin 4 → 𝔐.N => Lb S (v 0) (v 1) (v 2) (v 3) := by unfold Lb; rdd [fn_app.app2, (fn_Tb S).app2, fn_dbl.app3, fn_Bl.app3, fn_leng.app1]
attribute [local irreducible] Lb
/-- P, then L(slot P). -/
noncomputable def frs (S : Base 𝔐) (k P Q : 𝔐.N) : 𝔐.N := app P (Lb S k P Q (slo P))
theorem fn_frs (S : Base 𝔐) : Fn fun v : Fin 3 → 𝔐.N => frs S (v 0) (v 1) (v 2) := by unfold frs; rdd [fn_app.app2, (fn_Lb S).app4, fn_slo.app1]
attribute [local irreducible] frs
/-- The rows of a move, from the rows P, Q of its operands and the list K of the rows of its d kids. -/
noncomputable def mvR (S : Base 𝔐) (k P Q d K w : 𝔐.N) : 𝔐.N := app (frs S k P Q) (wr (dat (Lb S k P Q (slo (frs S k P Q))) (slo (frs S k P Q)) d K) 0 w)
theorem fn_mvR (S : Base 𝔐) : Fn fun v : Fin 6 → 𝔐.N => mvR S (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by unfold mvR; rdd [fn_app.app2, (fn_frs S).app3, fn_wr.app3, fn_dat.app4, (fn_Lb S).app4, fn_slo.app1]
attribute [local irreducible] mvR
open Classical in
theorem RR_ex (S : Base 𝔐) : ∃ C L : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => C (v 0) (v 1)) ∧ Fn (fun v : Fin 2 → 𝔐.N => L (v 0) (v 1)) ∧
    (∀ k x, C k x = src x fac (C (k + 1) (tl x)) (mvR S k (C k (mp1 x)) (C k (mp2 x)) (leng (mpk x)) (L k (mpk x)) (mpw x))) ∧ ∀ k l, L k l = if l = 0 then 0 else cons (C k (hd l)) (L k (tl l)) := by
  obtain ⟨F, hF, e⟩ := rec_shift (𝔐 := 𝔐) (H := fun k x s => pair
      (src x fac (fst (ent s (pair (k + 1) (tl x)))) (mvR S k (fst (ent s (pair k (mp1 x)))) (fst (ent s (pair k (mp2 x)))) (leng (mpk x)) (snd (ent s (pair k (mpk x)))) (mpw x)))
      (if x = 0 then 0 else cons (fst (ent s (pair k (hd x)))) (snd (ent s (pair k (tl x))))))
    (by tdd [Fn.src, Fn.mp1, Fn.mp2, Fn.mpk, Fn.mpw, (fn_mvR S).app6, fn_leng.app1])
  refine ⟨fun n x => fst (F n x), fun n x => snd (F n x), by rdd [hF.app2], by rdd [hF.app2], fun n x => ?_, fun n l => ?_⟩
  · obtain ⟨s, h, val⟩ := e n x
    beta_reduce
    rw [h, fst_pair]
    refine src_congr (fun h => by rw [val _ _ le_rfl (tl_lt h)]) fun h => ?_
    obtain ⟨a, b, c, -⟩ := mp_lt h
    rw [val _ _ le_self_add a, val _ _ le_self_add b, val _ _ le_self_add c]
  · obtain ⟨s, h, val⟩ := e n l
    beta_reduce
    rw [h, snd_pair]
    split_ifs with h
    · rfl
    · rw [val _ _ le_self_add (hd_lt h), val _ _ le_self_add (tl_lt h)]
/-- **The rows R_k(p) of the source p.** -/
noncomputable def RR (S : Base 𝔐) (k p : 𝔐.N) : 𝔐.N := (RR_ex S).choose k p
/-- The list of the rows of a list of sources. -/
noncomputable def Rl (S : Base 𝔐) (k l : 𝔐.N) : 𝔐.N := (RR_ex S).choose_spec.choose k l
theorem fn_RR (S : Base 𝔐) : Fn fun v : Fin 2 → 𝔐.N => RR S (v 0) (v 1) := (RR_ex S).choose_spec.choose_spec.1
theorem fn_Rl (S : Base 𝔐) : Fn fun v : Fin 2 → 𝔐.N => Rl S (v 0) (v 1) := (RR_ex S).choose_spec.choose_spec.2.1
@[simp] theorem RR_seed : RR S k 0 = fac := by rw [RR, (RR_ex S).choose_spec.choose_spec.2.2.1, src_seed]
/-- The clause in which the base changes. -/
@[simp] theorem RR_rai : RR S k (rai t) = RR S (k + 1) t := by rw [RR, (RR_ex S).choose_spec.choose_spec.2.2.1, src_rai, tl_rai]; rfl
@[simp] theorem RR_mov : RR S k (mov p q K w) = mvR S k (RR S k p) (RR S k q) (leng K) (Rl S k K) w := by
  rw [RR, (RR_ex S).choose_spec.choose_spec.2.2.1, src_mov, mp1_mov, mp2_mov, mpk_mov, mpw_mov]; rfl
@[simp] theorem Rl_nil : Rl S k 0 = 0 := by rw [Rl, (RR_ex S).choose_spec.choose_spec.2.2.2, if_pos rfl]
@[simp] theorem Rl_cons : Rl S k (cons a l) = cons (RR S k a) (Rl S k l) := by rw [Rl, (RR_ex S).choose_spec.choose_spec.2.2.2, if_neg (cons_ne _ _), hd_cons, tl_cons]; rfl
/-- **print p**: the stem, then the rows of the canonical source. -/
noncomputable def prt (S : Base 𝔐) (p : 𝔐.N) : 𝔐.N := app stm (RR S 0 (can p))
theorem fn_prt (S : Base 𝔐) : Fn fun v : Fin 1 → 𝔐.N => prt S (v 0) := by unfold prt; rdd [fn_app.app2, (fn_RR S).app2, fn_can.app1]
/-- print p depends only on the canonical source of p. This is the only law of print that the paper proof uses, besides the definition of a canonical code. -/
theorem prt_congr {p q : 𝔐.N} (h : can p = can q) : prt S p = prt S q := by rw [prt, prt, h]

/-! ### What the reading uses of the step -/

/-- |T_k(j)|. -/
noncomputable def tbl (S : Base 𝔐) (k : 𝔐.N) : 𝔐.N := k * nu 6 + leng (S.T 0)
theorem fn_tbl (S : Base 𝔐) : Fn fun v : Fin 1 → 𝔐.N => tbl S (v 0) := by unfold tbl; rdd
theorem tbl_succ (k : 𝔐.N) : tbl S (k + 1) = tbl S k + nu 6 := by unfold tbl; ring
theorem tbl_zero : tbl S (0 : 𝔐.N) = leng (S.T 0) := by unfold tbl; ring
theorem tbl_pos (k : 𝔐.N) : 0 < tbl S k := (pos_iff_ne_zero.mpr S.ne).trans_le le_add_self
theorem leng_Tb (k j : 𝔐.N) : leng (Tb S k j) = tbl S k := by
  refine strong1 (R := fun k => leng (Tb S k j) = tbl S k) (by rdd [fn_leng.app1, (fn_Tb S).app2, (fn_tbl S).app1]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero, tbl_zero, S.len]
  · rw [Tb_succ, Tn, Skl.leng_app, Skl.leng_app, leng_Bl, ih _ (lt_succ_self _), tbl_succ, leng_nil, nu_add 4 2, RCA0.add_zero]; simp only [li, leng_cons, leng_nil, nu]
theorem tbl_mono (h : a ≤ k) : tbl S a ≤ tbl S k := by
  rw [← mns_add h, tbl, tbl]
  have : (a + mns k a) * nu 6 + leng (S.T 0) = a * nu 6 + leng (S.T 0) + mns k a * nu 6 := by ring
  rw [this]; exact le_self_add
theorem tbl_lt (h : a < k) : tbl S a + nu 6 ≤ tbl S k := by rw [← tbl_succ]; exact tbl_mono ((succ_le _ _).mpr h)
theorem leng_Lb (k P Q j : 𝔐.N) : leng (Lb S k P Q j) = tbl S k + (nu 4 + (leng P + leng Q)) := by rw [Lb, Skl.leng_app, leng_Tb, leng_dbl, leng_Bl, add_assoc]
/-- The row r has the form (0,·,·,3,…). -/
def Bad (r : 𝔐.N) : Prop := fe r = 0 ∧ ff r = thr
theorem sig_bad : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Bad (v 0) := by unfold Bad fe ff; tdd
/-- Z is a tape of rows, and the rows with a number ≥ t are not bad. -/
def Gt (t Z : 𝔐.N) : Prop := Wt Z ∧ ∀ m, m < leng Z → t ≤ m → ¬ Bad (nth Z m)
theorem sig_gt : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Gt (v 0) (v 1) := by unfold Gt; rdd [sig_wt.ap1, sig_bad.ap1, fn_leng.app1, fn_nth.app2]
theorem Gt.app (h : Gt t a) (l : t ≤ leng a) (k : Gd b) : Gt t (app a b) := ⟨h.1.app k.wt, fun m hm tm => by
  rcases lt_app hm with q | ⟨r, q, rfl⟩
  · rw [nth_app1 q]; exact h.2 m q tm
  · rw [nth_app2]; exact (k.2 r q).2⟩
theorem Gt.up (h : Gt t V) (ho : nu 4 ≤ o) (W : 𝔐.N) : Gt t (tup o W V) := ⟨wt_up h.1 _ _, fun m hm tm e => by
  have o1 : thr < o := thr_lt4.trans_le ho
  rw [tup, leng_act] at hm
  unfold Bad at e
  rw [tup, nth_act, fe_rrow (up_zero (thr_pos.trans o1) _), ff_rrow (up_zero (thr_pos.trans o1) _), up_low (thr_pos.trans o1), up_low o1] at e
  exact h.2 m hm tm e⟩
/-- **Only the first |T(j)| rows of T_k(j) can be bad.** -/
theorem gt_Tb (h : nu 4 ≤ j) (k : 𝔐.N) : Gt (leng (S.T 0)) (Tb S k j) := by
  refine strong1 (R := fun k => Gt (leng (S.T 0)) (Tb S k j)) (by rdd [sig_gt.ap2, (fn_Tb S).app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero]; exact ⟨S.wt _ h, fun m hm tm => absurd (hm.trans_le ((S.len j).le.trans tm)) (lt_irrefl _)⟩
  · rw [Tb_succ, Tn]
    exact (ih _ (lt_succ_self _)).app (by rw [leng_Tb]; exact le_add_self) ((gd_Bl .nil h (h.trans le_self_add)).app (.cons (gr_thr _ _ _ _ _) (.cons (gr_nod h _) .nil)))
/-- The same for L(j). -/
theorem gt_Lb (hP : Wt P) (hQ : Wt Q) (h : nu 4 ≤ j) (k : 𝔐.N) : Gt (leng (S.T 0)) (Lb S k P Q j) := by
  have h' : nu 4 ≤ j + leng (Tb S k j) := h.trans le_self_add
  rw [Lb, dbl]
  refine (gt_Tb h k).app (by rw [leng_Tb]; exact le_add_self) ((gd_Bl hP h h').app (gd_rel hQ (nu_pos4 h').2.2.1 fun e => ?_))
  rw [leng_Bl] at e
  exact (nu_ne (𝔐 := 𝔐) (i := 4) (j := 0) (by decide)) (le_antisymm ((le_self_add.trans le_add_self).trans e.le) _root_.zero_le)
theorem Tb_first (k j : 𝔐.N) : fe (nth (Tb S k j) 0) = thr := by
  refine strong1 (R := fun k => fe (nth (Tb S k j) 0) = thr) (by unfold fe; tdd [fn_nth.app2, (fn_Tb S).app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero]; exact S.fst _
  · rw [Tb_succ, Tn, nth_app1, ih _ (lt_succ_self _)]
    rw [leng_Tb]; exact tbl_pos k
/-- **U.1 (d)**, first part: the row number |T_a| + 4 of T_k(j), a < k, has the first entry 3. -/
theorem Tb_low (h : a < k) (j : 𝔐.N) : fe (nth (Tb S k j) (tbl S a + nu 4)) = thr := by
  refine strong1 (R := fun k => a < k → fe (nth (Tb S k j) (tbl S a + nu 4)) = thr) (by unfold fe; tdd [fn_nth.app2, (fn_Tb S).app2, (fn_tbl S).app1]) (fun k ih h => ?_) k h
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · exact absurd h (not_lt_zero _)
  · rw [Tb_succ, Tn]
    rcases ((lt_succ_le _ _).mp h).lt_or_eq with q | rfl
    · rw [nth_app1, ih _ (lt_succ_self _) q]
      rw [leng_Tb]; exact (add_lt_add_right (nu_lt (by decide)) _).trans_le (tbl_lt q)
    · have : tbl S a + nu 4 = leng (Tb S a j) + (leng (Bl 0 j (j + leng (Tb S a j))) + 0) := by rw [leng_Tb, leng_Bl, leng_nil, RCA0.add_zero, RCA0.add_zero]
      rw [this, nth_app2, nth_app2, li, nth_zero, fe_row, thr_nu]
theorem lt_Lb (h : m < tbl S k) (P Q j : 𝔐.N) : nth (Lb S k P Q j) m = nth (Tb S k j) m := by rw [Lb, nth_app1 (by rwa [leng_Tb])]
theorem Lb_first (k P Q j : 𝔐.N) : fe (nth (Lb S k P Q j) 0) = thr := by
  rw [lt_Lb, Tb_first k j]
  exact tbl_pos k
theorem Lb_low (h : a < k) (P Q j : 𝔐.N) : fe (nth (Lb S k P Q j) (tbl S a + nu 4)) = thr := by
  rw [lt_Lb, Tb_low h]; exact (add_lt_add_right (nu_lt (by decide)) _).trans_le (tbl_lt h)
/-- In the copy of P the first entry is 0 only where it is 0 in P. -/
theorem Lb_fst (h : m < leng P) (k Q j : 𝔐.N) : fe (nth (Lb S k P Q j) (tbl S k + (nu 4 + m))) = 0 ↔ fe (nth P m) = 0 := by
  rw [Lb, ← leng_Tb k j, nth_app2, dbl, nth_app1, Bl, nth_li4, trel, nth_act, fe_rrow (rel_zero _ _), rel_eq0]
  rw [leng_Bl]; exact add_lt_add_right h _
/-- The same for the copy of Q. -/
theorem Lb_snd (k P Q j r : 𝔐.N) : fe (nth (Lb S k P Q j) (tbl S k + (nu 4 + (leng P + r)))) = 0 ↔ fe (nth Q r) = 0 := by
  rw [Lb, ← leng_Tb k j, nth_app2, dbl, ← add_assoc (nu 4), ← leng_Bl P j (j + leng (Tb S k j)), nth_app2, trel, nth_act, fe_rrow (rel_zero _ _), rel_eq0]
theorem leng_Rl (k K : 𝔐.N) : leng (Rl S k K) = leng K := by
  refine strong1 (R := fun K => leng (Rl S k K) = leng K) (by rdd [fn_leng.app1, (fn_Rl S).app2]) (fun K ih => ?_) K
  by_cases h : K = 0
  · rw [h, Rl_nil]
  · rw [Rl, (RR_ex S).choose_spec.choose_spec.2.2.2, if_neg h, leng_cons, leng_ne h, ← ih _ (tl_lt h)]; rfl
theorem nth_Rl (k K i : 𝔐.N) (h : i < leng K) : nth (Rl S k K) i = RR S k (nth K i) := by
  refine strong2 (R := fun K i => i < leng K → nth (Rl S k K) i = RR S k (nth K i)) (by rdd [fn_leng.app1, (fn_Rl S).app2, fn_nth.app2, (fn_RR S).app2]) (fun K ih i h => ?_) K i h
  by_cases K0 : K = 0
  · rw [K0, leng_nil] at h; exact absurd h (not_lt_zero _)
  have e : Rl S k K = cons (RR S k (hd K)) (Rl S k (tl K)) := by
    conv_lhs => rw [Rl, (RR_ex S).choose_spec.choose_spec.2.2.2, if_neg K0]
    rfl
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [e, nth_zero, Skl.nth_hd K0]
  · rw [e, nth_succ, nth_ne K0]; rw [leng_ne K0] at h; exact ih _ (tl_lt K0) _ (lt_of_add_lt_add_right h)
theorem Lb_ne0 (k P Q j : 𝔐.N) : Lb S k P Q j ≠ 0 := by
  rw [Lb]; exact app_ne0 (fun e => (tbl_pos (S := S) k).ne' (by rw [← leng_Tb k j, e, leng_nil])) _
/-- The rows of the blocks of a move. -/
noncomputable def blk (S : Base 𝔐) (k P Q K w : 𝔐.N) : 𝔐.N := wr (dat (Lb S k P Q (slo (frs S k P Q))) (slo (frs S k P Q)) (leng K) (Rl S k K)) 0 w
theorem fn_blk (S : Base 𝔐) : Fn fun v : Fin 5 → 𝔐.N => blk S (v 0) (v 1) (v 2) (v 3) (v 4) := by unfold blk; rdd [fn_wr.app3, fn_dat.app4, (fn_Lb S).app4, fn_slo.app1, (fn_frs S).app3, fn_leng.app1, (fn_Rl S).app2]
theorem RR_blk (k p q K w : 𝔐.N) : RR S k (mov p q K w) = app (RR S k p) (app (Lb S k (RR S k p) (RR S k q) (slo (RR S k p))) (blk S k (RR S k p) (RR S k q) K w)) := by
  rw [RR_mov, mvR, ← app_as]; congr 1; rw [frs]
/-- Z is a tape of rows and begins with F. -/
def Fr (Z : 𝔐.N) : Prop := Wt Z ∧ tak Z (nu 5) = fac ∧ nu 5 ≤ leng Z
theorem sig_fr : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Fr (v 0) := by unfold Fr; tdd [sig_wt.ap1, fn_tak.app2, fn_leng.app1]
theorem Fr.ne (h : Fr Z) : Z ≠ 0 := fun k => by have := h.2.2; rw [k, leng_nil] at this; exact (nu_lt (𝔐 := 𝔐) (i := 0) (j := 5) (by decide)).not_ge this
theorem Fr.app (h : Fr P) (k : Wt X) : Fr (app P X) :=
  ⟨All.app h.1 k, by rw [tak_app_le h.2.2, h.2.1], h.2.2.trans (by rw [Skl.leng_app]; exact le_self_add)⟩
theorem Fr.first (h : Fr Z) : fe (nth Z 0) = 0 := by
  have e := h.2.1
  rw [show (nu 5 : 𝔐.N) = nu 4 + 1 from rfl, tak_ne h.ne] at e
  rw [Skl.nth_hd h.ne, ← hd_cons (hd Z) (tak (tl Z) (nu 4)), e, fac, li, hd_cons, fe_row]
theorem wt_pce (hL : Wt L) (hK : ∀ i, i < d → Wt (nth K i)) (xs i : 𝔐.N) : Wt (pce (dat L o d K) xs i) := by
  rcases lt_or_ge i d with h | h
  · rw [pce_kid h, dbl]; exact wt_up (All.app hL (wt_rel (hK i h) _ _)) _ _
  · rw [pce_link h, nod]; exact .cons (wr_row _ _) .nil
theorem wt_wr (hL : Wt L) (hK : ∀ i, i < d → Wt (nth K i)) (w xs : 𝔐.N) : Wt (wr (dat L o d K) xs w) := by
  refine strong2 (R := fun w xs => Wt (wr (dat L o d K) xs w)) (by rdd [sig_wt.ap1, fn_wr.app3]) (fun w ih xs => ?_) w xs
  by_cases w0 : w = 0
  · rw [w0, wr_nil]; exact .nil
  · rw [wr_ne0 w0]; exact All.app (wt_pce hL hK _ _) (ih _ (tl_lt w0) _)
theorem fr_RR (p : 𝔐.N) (h : Leg p) (k : 𝔐.N) : Fr (RR S k p) := by
  refine strong2 (R := fun p k => Leg p → Fr (RR S k p)) (by rdd [sig_leg.ap1, sig_fr.ap1, (fn_RR S).app2]) (fun p ih k h => ?_) p k h
  rcases leg_iff.mp h with rfl | ⟨e, l⟩ | ⟨e, l1, l2, ⟨-, l3⟩, -⟩
  · rw [RR_seed]; exact ⟨Urd.fr_fac.1, Urd.fr_fac.2.2.1, Urd.fr_fac.2.2.2⟩
  · have : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
    rw [e, RR_rai]; exact ih _ (tl_lt this) _ l
  · have p0 : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
    obtain ⟨a, b, c, -⟩ := mp_lt p0
    rw [e, RR_blk]
    have h1 := ih _ a k l1
    have h2 := ih _ b k l2
    refine h1.app (All.app (gt_Lb h1.1 h2.1 (slo_ge _) k).1 (wt_wr (gt_Lb h1.1 h2.1 (slo_ge _) k).1 (fun i hi => ?_) _ _))
    rw [nth_Rl _ _ _ hi]; exact (ih _ ((nth_le _ i).trans_lt c) k (l3 i hi)).1

/-! ### Where the bad rows are (B.1) -/

theorem tak_le (w r : 𝔐.N) (h : Ls w) : tak w r ≤ w := by
  refine strong2 (R := fun w r => Ls w → tak w r ≤ w) (by rdd [fn_tak.app2, sig_ls.ap1]) (fun w ih r h => ?_) w r h
  by_cases w0 : w = 0
  · rw [w0, tak_nil]
  rcases zero_or_succ r with rfl | ⟨r, rfl⟩
  · rw [tak_zero]; exact _root_.zero_le
  · rw [tak_ne w0]; conv_rhs => rw [(ls_ne h w0).1]
    exact cons_mono le_rfl (ih _ (tl_lt w0) r (ls_ne h w0).2)
/-- A bad row in the blocks of a word is one of the first t rows of the block of a kid. -/
theorem bad_wr (hB : L ≠ 0 ∧ fe (nth L 0) = thr ∧ nu 4 ≤ o) (hL : Gt t L) (ht : t ≤ leng L) (hK : ∀ i, i < d → Wt (nth K i)) : ∀ w xs m : 𝔐.N, m < leng (wr (dat L o d K) xs w) → Bad (nth (wr (dat L o d K) xs w) m) →
    ∃ r, r < leng w ∧ (leng (wr (dat L o d K) xs (tak w r)) ≤ m ∧ m < leng (wr (dat L o d K) xs (tak w r)) + t ∧ tak (wr (dat L o d K) xs w) (leng (wr (dat L o d K) xs (tak w r))) = wr (dat L o d K) xs (tak w r) ∧
      fe (nth (wr (dat L o d K) xs w) (leng (wr (dat L o d K) xs (tak w r)))) = thr) := by
  refine strong3 (by unfold Bad fe ff; tdd [fn_leng.app1, fn_nth.app2, fn_wr.app3, fn_tak.app2]) fun w ih xs m hm hb => ?_
  have o1 : thr < o := thr_lt4.trans_le hB.2.2
  by_cases w0 : w = 0
  · rw [w0, wr_nil, leng_nil] at hm; exact absurd hm (not_lt_zero _)
  rw [wr_ne0 w0] at hm hb ⊢
  rcases lt_app hm with q | ⟨m, q, rfl⟩
  · refine ⟨0, Skl.zero_lt_leng w0, ?_⟩
    rw [tak_zero, wr_nil, leng_nil, _root_.zero_add, tak_zero]
    rw [nth_app1 q] at hb
    rcases lt_or_ge (hd w) d with h | h
    · rw [pce_kid h] at q hb ⊢
      have g : Gt t (tup o (tot xs) (dbl (nth K (hd w)) L o)) := by
        rw [dbl]
        refine (hL.app ht (gd_rel (hK _ h) (nu_pos4 hB.2.2).2.2.1 fun e => ?_)).up hB.2.2 _
        exact hB.1 (leng_eq_zero.mp (le_antisymm (le_add_self.trans e.le) _root_.zero_le))
      refine ⟨_root_.zero_le, not_le.mp fun c => g.2 m q c hb, rfl, ?_⟩
      have l : 0 < leng L := Skl.zero_lt_leng hB.1
      rw [nth_app1 (by rw [tup, leng_act, leng_dbl]; exact l.trans_le le_self_add), tup, nth_act, fe_rrow (up_zero (thr_pos.trans o1) _), up_low o1, dbl, nth_app1 l]
      exact hB.2.1
    · rw [pce_link h] at q hb
      exact absurd hb ((All.cons (gr_nod (hB.2.2.trans le_self_add) _) .nil : Gd _).2 m q).2
  · rw [nth_app2] at hb
    obtain ⟨r, r1, r2, r3, r4, r5⟩ := ih _ (tl_lt w0) _ m q hb
    refine ⟨r + 1, (Skl.succ_lt_leng w0).mpr r1, ?_⟩
    rw [tak_ne w0, wr_ne0 (cons_ne _ _), hd_cons, tl_cons, Skl.leng_app]
    refine ⟨add_le_add_right r2 _, by rw [add_assoc]; exact add_lt_add_right r3 _, by rw [tak_app, r4], by rw [nth_app2]; exact r5⟩
/-- **B.1**: a bad row of R_k(p), not the first, comes less than |T| rows after a beginning R_l(u) of R_k(p) with u legal, and there a row (3,…) stands. -/
theorem cut (h : Leg p) (hn : n < leng (RR S k p)) (n0 : n ≠ 0) (hb : Bad (nth (RR S k p) n)) :
    ∃ l u, Leg u ∧ tak (RR S k p) (leng (RR S l u)) = RR S l u ∧ leng (RR S l u) < n ∧ n < leng (RR S l u) + leng (S.T 0) ∧ fe (nth (RR S k p) (leng (RR S l u))) = thr := by
  have : ∃ l, l < p + k + p + 1 ∧ ∃ u, u < p + 1 ∧ (Leg u ∧ tak (RR S k p) (leng (RR S l u)) = RR S l u ∧ leng (RR S l u) < n ∧ n < leng (RR S l u) + leng (S.T 0) ∧ fe (nth (RR S k p) (leng (RR S l u))) = thr) := by
    refine strong3 (R := fun p k n => Leg p → n < leng (RR S k p) → n ≠ 0 → Bad (nth (RR S k p) n) → ∃ l, l < p + k + p + 1 ∧ ∃ u, u < p + 1 ∧ (Leg u ∧ tak (RR S k p) (leng (RR S l u)) = RR S l u ∧ leng (RR S l u) < n ∧
      n < leng (RR S l u) + leng (S.T 0) ∧ fe (nth (RR S k p) (leng (RR S l u))) = thr)) (by unfold Bad fe ff; tdd [sig_leg.ap1, (fn_RR S).app2, fn_leng.app1, fn_nth.app2, fn_tak.app2]) (fun p ih k n h hn n0 hb => ?_) p k n h hn n0 hb
    have kb {a : 𝔐.N} : k < a + k + a + 1 := by rw [add_comm a k, add_assoc, add_assoc]; exact lt_add_of_pos_right _ ((lt_succ_self a).trans_le' _root_.zero_le |>.trans_le le_add_self)
    have small {a : 𝔐.N} (ha : a < p) : a + k + a + 1 ≤ p + k + p + 1 := add_le_add_left (add_le_add (add_le_add_left ha.le k) ha.le) 1
    rcases leg_iff.mp h with rfl | ⟨e, l⟩ | ⟨e, l1, l2, ⟨lK, l3⟩, lw, l4⟩
    · rw [RR_seed] at hn hb; exact (Urd.fr_fac.later n0 hn hb.1 hb.2).elim
    · have p0 : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
      have E : RR S k p = RR S (k + 1) (tl p) := by conv_lhs => rw [e, RR_rai]
      rw [E] at hn hb ⊢
      obtain ⟨q, hq, u, hu, r⟩ := ih _ (tl_lt p0) (k + 1) n l hn n0 hb
      have t : tl p + 1 ≤ p := (succ_le _ _).mpr (tl_lt p0)
      refine ⟨q, hq.trans_le ?_, u, hu.trans_le (add_le_add_left (tl_le p) 1), r⟩
      have : tl p + (k + 1) + tl p + 1 = (tl p + 1) + k + (tl p + 1) := by ring
      rw [this]; exact (add_le_add (add_le_add_left t k) t).trans le_self_add
    · have p0 : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
      obtain ⟨a, b, c, -⟩ := mp_lt p0
      have f1 := fr_RR (S := S) _ l1 k
      have f2 := fr_RR (S := S) _ l2 k
      have E : RR S k p = app (RR S k (mp1 p)) (app (Lb S k (RR S k (mp1 p)) (RR S k (mp2 p)) (slo (RR S k (mp1 p)))) (blk S k (RR S k (mp1 p)) (RR S k (mp2 p)) (mpk p) (mpw p))) := by
        conv_lhs => rw [e, RR_blk]
      have L0 := Lb_ne0 (S := S) k (RR S k (mp1 p)) (RR S k (mp2 p)) (slo (RR S k (mp1 p)))
      rw [E] at hn hb ⊢
      rcases lt_app hn with q | ⟨m, q, rfl⟩
      · rw [nth_app1 q] at hb
        obtain ⟨l, hl, u, hu, u1, u2, u3, u4, u5⟩ := ih _ a k n l1 q n0 hb
        exact ⟨l, hl.trans_le (small a), u, hu.trans_le (add_le_add_left a.le 1), u1, by rw [tak_app_le (u3.trans q).le]; exact u2, u3, u4, by rw [nth_app1 (u3.trans q)]; exact u5⟩
      rw [nth_app2] at hb
      rcases lt_app q with q | ⟨m, q', rfl⟩
      · have F : fe (nth (app (Lb S k (RR S k (mp1 p)) (RR S k (mp2 p)) (slo (RR S k (mp1 p)))) (blk S k (RR S k (mp1 p)) (RR S k (mp2 p)) (mpk p) (mpw p))) 0) = thr := by
          rw [nth_app1 (Skl.zero_lt_leng L0), Lb_first]
        have m0 : m ≠ 0 := fun z => by rw [z] at hb; exact thr_ne (hb.1.symm.trans F).symm
        rw [nth_app1 q] at hb
        refine ⟨k, kb, mp1 p, a.trans (lt_succ_self _), l1, tak_leng f1.1.1 _, lt_add_of_pos_right _ (pos_iff_ne_zero.mpr m0), add_lt_add_right (not_le.mp fun c => (gt_Lb f1.1 f2.1 (slo_ge _) k).2 m q c hb) _, ?_⟩
        rw [← RCA0.add_zero (leng (RR S k (mp1 p))), nth_app2]; exact F
      · rw [nth_app2] at hb
        have wK : ∀ i, i < leng (mpk p) → Wt (nth (Rl S k (mpk p)) i) := fun i hi => by rw [nth_Rl _ _ _ hi]; exact (fr_RR _ (l3 i hi) k).1
        obtain ⟨r, r1, r2, r3, r4, r5⟩ := bad_wr ⟨Lb_ne0 _ _ _ _, Lb_first _ _ _ _, slo_ge _⟩ (gt_Lb f1.1 f2.1 (slo_ge _) k) (by rw [leng_Lb, tbl]; exact le_add_self.trans le_self_add) wK (mpw p) 0 m q' hb
        have B (w : 𝔐.N) : wr (dat (Lb S k (RR S k (mp1 p)) (RR S k (mp2 p)) (slo (frs S k (RR S k (mp1 p)) (RR S k (mp2 p))))) (slo (frs S k (RR S k (mp1 p)) (RR S k (mp2 p)))) (leng (mpk p)) (Rl S k (mpk p))) 0 w = blk S k (RR S k (mp1 p)) (RR S k (mp2 p)) (mpk p) w := rfl
        simp only [B] at r2 r3 r4 r5
        have E2 := RR_blk (S := S) k (mp1 p) (mp2 p) (mpk p) (tak (mpw p) r)
        have lt : leng (tak (mpw p) r) = r := by
          have e := congrArg leng (tak_drp lw r)
          rw [Skl.leng_app, ← leng_drp (mpw p) r r1.le, add_comm] at e; exact add_left_cancel e
        have m0 : leng (blk S k (RR S k (mp1 p)) (RR S k (mp2 p)) (mpk p) (tak (mpw p) r)) ≠ m := fun z => by
          rw [z] at r5; exact thr_ne (hb.1.symm.trans r5).symm
        refine ⟨k, kb, mov (mp1 p) (mp2 p) (mpk p) (tak (mpw p) r), ?_, leg_mov.mpr ⟨l1, l2, ⟨lK, l3⟩, ls_tak lw r, fun i hi => ?_⟩, ?_⟩
        · rw [lt_succ_le]; conv_rhs => rw [e]
          exact cons_mono le_rfl (cons_mono le_rfl (cons_mono le_rfl (cons_mono le_rfl (tak_le _ _ lw))))
        · have ir : i < r := lt ▸ hi
          have : nth (mpw p) i = nth (tak (mpw p) r) i := by conv_lhs => rw [← tak_drp lw r, nth_app1 hi]
          rw [← this]; exact l4 i (ir.trans r1)
        · rw [E2, Skl.leng_app, Skl.leng_app]
          refine ⟨by rw [tak_app, tak_app, r4], add_lt_add_right (add_lt_add_right (lt_of_le_of_ne r2 m0) _) _, ?_, by rw [nth_app2, nth_app2]; exact r5⟩
          rw [add_assoc, add_assoc]; exact add_lt_add_right (add_lt_add_right r3 _) _
  obtain ⟨l, -, u, -, h⟩ := this
  exact ⟨l, u, h⟩

/-! ### More steps -/

/-- A step with more rows at the end: X(j), of constant length. -/
noncomputable def Base.add (S : Base 𝔐) (X : 𝔐.N → 𝔐.N) (hX : Fn fun v : Fin 1 → 𝔐.N => X (v 0)) (l : ∀ j, leng (X j) = leng (X 0)) (g : ∀ j, nu 4 ≤ j → Wt (X j)) : Base 𝔐 where
  T j := app (S.T j) (X j)
  fn := by rdd [fn_app.app2, S.fn.app1, hX.app1]
  len j := by rw [Skl.leng_app, Skl.leng_app, S.len j, l j]
  ne := by rw [Skl.leng_app]; exact fun e => S.ne (le_antisymm (le_self_add.trans e.le) _root_.zero_le)
  fst j := by rw [nth_app1 (by rw [S.len j]; exact pos_iff_ne_zero.mpr S.ne)]; exact S.fst j
  wt j h := All.app (S.wt j h) (g j h)
/-- One more row node(j, j + |T(j)|): the library's `capStep`. -/
noncomputable def Base.cap (S : Base 𝔐) : Base 𝔐 := S.add (fun j => cons (nod j (j + leng (S.T j))) 0) (by rdd [fn_nod.app2, fn_leng.app1, S.fn.app1]) (fun j => by rw [leng_cons, leng_cons])
  fun j h => .cons (gr_nod h _).1 .nil
/-- One more row (3, 4, j, k, k+1; 2), k = j + |T(j)|: the library's `feed`. -/
noncomputable def Base.feed (S : Base 𝔐) : Base 𝔐 := S.add (fun j => cons (row [nu 3, nu 4, j, j + leng (S.T j), j + leng (S.T j) + 1] (nu 2)) 0) (by simp only [row, li]; rdd [fn_leng.app1, S.fn.app1])
  (fun j => by rw [leng_cons, leng_cons]) fun j _ => .cons (gr_thr _ _ _ _ _).1 .nil
/-- The step T_k that is used below k raises: for k = 1 the library's `largeRows`. -/
noncomputable def Base.up (S : Base 𝔐) (k : 𝔐.N) : Base 𝔐 where
  T := Tb S k
  fn := by rdd [(fn_Tb S).app2]
  len j := by rw [leng_Tb, leng_Tb]
  ne := by rw [leng_Tb]; exact (tbl_pos k).ne'
  fst := Tb_first k
  wt _ h := (gt_Tb h k).1
/-- T_{k+n} over S is T_n over the step T_k. -/
theorem Tb_up (k n j : 𝔐.N) : Tb (S.up k) n j = Tb S (k + n) j := by
  refine strong1 (R := fun n => Tb (S.up k) n j = Tb S (k + n) j) (by rdd [(fn_Tb (S.up k)).app2, (fn_Tb S).app2]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [Tb_zero, RCA0.add_zero]; rfl
  · rw [Tb_succ, ih _ (lt_succ_self _), ← add_assoc, Tb_succ]
/-! ### The step ε -/

theorem Tb_eps (k j : 𝔐.N) : Tb (eps 𝔐) k j = WeakBase.Tb k j := by
  refine strong1 (R := fun k => Tb (eps 𝔐) k j = WeakBase.Tb k j) (by rdd [(fn_Tb (eps 𝔐)).app2, WeakBase.fn_Tb.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero, WeakBase.Tb_zero, T0]; rfl
  · rw [Tb_succ, WeakBase.Tb_succ, ih _ (lt_succ_self _)]
theorem Lb_eps (k P Q j : 𝔐.N) : Lb (eps 𝔐) k P Q j = WeakBase.Lb k P Q j := by rw [Lb, WeakBase.Lb, Tb_eps]
theorem mvR_eps (k P Q d K w : 𝔐.N) : mvR (eps 𝔐) k P Q d K w = WeakBase.mvR k P Q d K w := by rw [mvR, WeakBase.mvR, frs, WeakBase.frs, Lb_eps, Lb_eps]
/-- **Over the step ε the rows are those of `RoadWeakBaseTapRow`.** -/
theorem RR_eps (p k : 𝔐.N) : RR (eps 𝔐) k p = WeakBase.RR k p ∧ Rl (eps 𝔐) k p = WeakBase.Rl k p := by
  refine strong2 (R := fun p k => RR (eps 𝔐) k p = WeakBase.RR k p ∧ Rl (eps 𝔐) k p = WeakBase.Rl k p) (by rdd [(fn_RR (eps 𝔐)).app2, (fn_Rl (eps 𝔐)).app2, WeakBase.fn_RR.app2, WeakBase.fn_Rl.app2]) (fun p ih k => ⟨?_, ?_⟩) p k
  · rw [RR, (RR_ex _).choose_spec.choose_spec.2.2.1, WeakBase.RR, WeakBase.RR_ex.choose_spec.choose_spec.2.2.1]
    refine src_congr (fun h => (ih _ (tl_lt h) _).1) fun h => ?_
    obtain ⟨a, b, c, -⟩ := mp_lt h
    rw [mvR_eps]
    exact congr (congr (congrArg₂ (fun x y => WeakBase.mvR k x y (leng (mpk p))) (ih _ a k).1 (ih _ b k).1) (ih _ c k).2) rfl
  · by_cases h : p = 0
    · rw [h, Rl_nil, WeakBase.Rl_nil]
    · rw [Rl, (RR_ex _).choose_spec.choose_spec.2.2.2, WeakBase.Rl, WeakBase.RR_ex.choose_spec.choose_spec.2.2.2, if_neg h, if_neg h]
      exact congrArg₂ cons (ih _ (hd_lt h) k).1 (ih _ (tl_lt h) k).2
theorem prt_eps (p : 𝔐.N) : prt (eps 𝔐) p = WeakBase.prt p := by rw [prt, WeakBase.prt, (RR_eps _ _).1]
end

end LogicUnity.CrossRepo.WeakBase.Bat
