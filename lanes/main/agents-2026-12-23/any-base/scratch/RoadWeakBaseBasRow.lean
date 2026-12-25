import LogicUnity.CrossRepo.RoadWeakBaseUrdCode

/-!
# WEAK BASE, tapes over any base step, part 1: the rows of a source, in every model of RCA₀

`lanes/main/agents-2026-12-23/any-base/PROOF.md`. The modules `RoadWeakBaseTap*` and `RoadWeakBaseUrd*` print sources over one base step, the step ε: two rows T₀(j) at each place j.
Here the step is an argument.

* `Stp 𝔐`: a base step of the model, a function T of the model whose values are tapes of one length, not empty, that begin with a row (3,…), and have no row (0,·,·,3,…) at the places j ≥ 4. `Stp.of B`: the step that is given by one tape B, the rows at the place 5. `eps`: the step ε.
* `RR S k p`, `prt S p`: the rows of a source, and the printed tape, over the step S. Only the clause for T₀ is changed.
* `prt_eps`: over ε this is the function `prt` of `RoadWeakBaseTapRow`.
* `leng_Tb`, `Tb_first`, `Tb_low`, `gd_Tb`, `fr_RR`: what the reading of tapes uses of the step (section 2 of the paper proof).

The proofs are those of `RoadWeakBaseTapRow` and `RoadWeakBaseUrdRow`; the lemmas in which no step occurs are used from there.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Bas
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **A base step of the model.** T(j) are the rows for the place j. -/
structure Stp (𝔐 : Model.{u}) [RCA0 𝔐] where
  T : 𝔐.N → 𝔐.N
  fn : Fn fun v : Fin 1 → 𝔐.N => T (v 0)
  len : ∀ j, leng (T j) = leng (T 0)
  ne : leng (T 0) ≠ 0
  fst : ∀ j, fe (nth (T j) 0) = thr
  gd : ∀ j, nu 4 ≤ j → Gd (T j)

/-- The step given by the rows B at the place 5: at the place j the entries ≥ 5 are raised by j − 5. -/
noncomputable def Stp.of (B : 𝔐.N) (h0 : B ≠ 0) (h1 : fe (nth B 0) = thr) (h2 : Gd B) : Stp 𝔐 where
  T j := tup (nu 5) (mns j (nu 5)) B
  fn := by rdd [fn_tup.app3, fn_mns.app2]
  len j := by rw [tup, tup, leng_act, leng_act]
  ne := by rw [tup, leng_act]; exact mt leng_eq_zero.mp h0
  fst j := by
    rw [tup, nth_act, fe_rrow (up_zero (nu_lt (i := 0) (by decide)) _), h1, up_low]
    rw [thr_nu]; exact nu_lt (by decide)
  gd j _ := gd_up h2 (nu_mono (by decide)) _
/-- The step ε: the rows (3,4,5,6;1), (0,1,2,5,6,7;3) at the place 5. -/
noncomputable def eps (𝔐 : Model.{u}) [RCA0 𝔐] : Stp 𝔐 :=
  .of (li [row [nu 3, nu 4, nu 5, nu 6] 1, nod (nu 5) (nu 6)]) (cons_ne _ _) (by rw [li, nth_zero, fe_row, thr_nu]) (.cons (gr_thr _ _ _ _ _) (.cons (gr_nod (nu_mono (by decide)) _) .nil))

section
variable {a b c d e i j k l m n o p q r w x y z t K L P Q U V W X Y Z xs : 𝔐.N} {S : Stp 𝔐}

/-! ### The rows of a source over the step S -/

attribute [local irreducible] T0 Tn trel tunr tup tdn nod slo Bl dbl snc dat pce
open Classical in
theorem Tb_ex (S : Stp 𝔐) : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ j k, A j k = if k = 0 then S.T j else Tn j (A j (pd k)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun j k s => if k = 0 then S.T j else Tn j (ent s (pair j (pd k)))) (by tdd [S.fn.app1, fn_Tn.app2])
  refine ⟨F, hF, fun j k => ?_⟩
  obtain ⟨s, h, val⟩ := e j k
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) j)]
/-- **The base T_k(j).** -/
noncomputable def Tb (S : Stp 𝔐) (k j : 𝔐.N) : 𝔐.N := (Tb_ex S).choose j k
theorem fn_Tb (S : Stp 𝔐) : Fn fun v : Fin 2 → 𝔐.N => Tb S (v 0) (v 1) := (Tb_ex S).choose_spec.1.app2 (.var 1) (.var 0)
@[simp] theorem Tb_zero (j : 𝔐.N) : Tb S 0 j = S.T j := by rw [Tb, (Tb_ex S).choose_spec.2, if_pos rfl]
@[simp] theorem Tb_succ (k j : 𝔐.N) : Tb S (k + 1) j = Tn j (Tb S k j) := by rw [Tb, (Tb_ex S).choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl
/-- L(j): the base at j, then Bl_P, then Q at the next place. -/
noncomputable def Lb (S : Stp 𝔐) (k P Q j : 𝔐.N) : 𝔐.N := app (Tb S k j) (dbl Q (Bl P j (j + leng (Tb S k j))) (j + leng (Tb S k j)))
theorem fn_Lb (S : Stp 𝔐) : Fn fun v : Fin 4 → 𝔐.N => Lb S (v 0) (v 1) (v 2) (v 3) := by unfold Lb; rdd [fn_app.app2, (fn_Tb S).app2, fn_dbl.app3, fn_Bl.app3, fn_leng.app1]
attribute [local irreducible] Lb
/-- P, then L(slot P). -/
noncomputable def frs (S : Stp 𝔐) (k P Q : 𝔐.N) : 𝔐.N := app P (Lb S k P Q (slo P))
theorem fn_frs (S : Stp 𝔐) : Fn fun v : Fin 3 → 𝔐.N => frs S (v 0) (v 1) (v 2) := by unfold frs; rdd [fn_app.app2, (fn_Lb S).app4, fn_slo.app1]
attribute [local irreducible] frs
/-- The rows of a move, from the rows P, Q of its operands and the list K of the rows of its d kids. -/
noncomputable def mvR (S : Stp 𝔐) (k P Q d K w : 𝔐.N) : 𝔐.N := app (frs S k P Q) (wr (dat (Lb S k P Q (slo (frs S k P Q))) (slo (frs S k P Q)) d K) 0 w)
theorem fn_mvR (S : Stp 𝔐) : Fn fun v : Fin 6 → 𝔐.N => mvR S (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by unfold mvR; rdd [fn_app.app2, (fn_frs S).app3, fn_wr.app3, fn_dat.app4, (fn_Lb S).app4, fn_slo.app1]
attribute [local irreducible] mvR
open Classical in
theorem RR_ex (S : Stp 𝔐) : ∃ C L : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => C (v 0) (v 1)) ∧ Fn (fun v : Fin 2 → 𝔐.N => L (v 0) (v 1)) ∧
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
noncomputable def RR (S : Stp 𝔐) (k p : 𝔐.N) : 𝔐.N := (RR_ex S).choose k p
/-- The list of the rows of a list of sources. -/
noncomputable def Rl (S : Stp 𝔐) (k l : 𝔐.N) : 𝔐.N := (RR_ex S).choose_spec.choose k l
theorem fn_RR (S : Stp 𝔐) : Fn fun v : Fin 2 → 𝔐.N => RR S (v 0) (v 1) := (RR_ex S).choose_spec.choose_spec.1
theorem fn_Rl (S : Stp 𝔐) : Fn fun v : Fin 2 → 𝔐.N => Rl S (v 0) (v 1) := (RR_ex S).choose_spec.choose_spec.2.1
@[simp] theorem RR_seed : RR S k 0 = fac := by rw [RR, (RR_ex S).choose_spec.choose_spec.2.2.1, src_seed]
/-- The clause in which the base changes. -/
@[simp] theorem RR_rai : RR S k (rai t) = RR S (k + 1) t := by rw [RR, (RR_ex S).choose_spec.choose_spec.2.2.1, src_rai, tl_rai]; rfl
@[simp] theorem RR_mov : RR S k (mov p q K w) = mvR S k (RR S k p) (RR S k q) (leng K) (Rl S k K) w := by
  rw [RR, (RR_ex S).choose_spec.choose_spec.2.2.1, src_mov, mp1_mov, mp2_mov, mpk_mov, mpw_mov]; rfl
@[simp] theorem Rl_nil : Rl S k 0 = 0 := by rw [Rl, (RR_ex S).choose_spec.choose_spec.2.2.2, if_pos rfl]
@[simp] theorem Rl_cons : Rl S k (cons a l) = cons (RR S k a) (Rl S k l) := by rw [Rl, (RR_ex S).choose_spec.choose_spec.2.2.2, if_neg (cons_ne _ _), hd_cons, tl_cons]; rfl
/-- **print p**: the stem, then the rows of the canonical source. -/
noncomputable def prt (S : Stp 𝔐) (p : 𝔐.N) : 𝔐.N := app stm (RR S 0 (can p))
theorem fn_prt (S : Stp 𝔐) : Fn fun v : Fin 1 → 𝔐.N => prt S (v 0) := by unfold prt; rdd [fn_app.app2, (fn_RR S).app2, fn_can.app1]
/-- print p depends only on the canonical source of p. This is the only law of print that the paper proof uses, besides the definition of a canonical code. -/
theorem prt_congr {p q : 𝔐.N} (h : can p = can q) : prt S p = prt S q := by rw [prt, prt, h]

/-! ### What the reading uses of the step -/

/-- |T_k(j)|. -/
noncomputable def tbl (S : Stp 𝔐) (k : 𝔐.N) : 𝔐.N := k * nu 6 + leng (S.T 0)
theorem fn_tbl (S : Stp 𝔐) : Fn fun v : Fin 1 → 𝔐.N => tbl S (v 0) := by unfold tbl; rdd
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
theorem gd_Tb (h : nu 4 ≤ j) (k : 𝔐.N) : Gd (Tb S k j) := by
  refine strong1 (R := fun k => Gd (Tb S k j)) (by rdd [sig_gd.ap1, (fn_Tb S).app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero]; exact S.gd _ h
  · rw [Tb_succ, Tn]
    exact (ih _ (lt_succ_self _)).app ((gd_Bl .nil h (h.trans le_self_add)).app (.cons (gr_thr _ _ _ _ _) (.cons (gr_nod h _) .nil)))
theorem gd_Lb (hP : Wt P) (hQ : Wt Q) (h : nu 4 ≤ j) (k : 𝔐.N) : Gd (Lb S k P Q j) := by
  have h' : nu 4 ≤ j + leng (Tb S k j) := h.trans le_self_add
  rw [Lb, dbl]
  refine (gd_Tb h k).app ((gd_Bl hP h h').app (gd_rel hQ (nu_pos4 h').2.2.1 fun e => ?_))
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
noncomputable def blk (S : Stp 𝔐) (k P Q K w : 𝔐.N) : 𝔐.N := wr (dat (Lb S k P Q (slo (frs S k P Q))) (slo (frs S k P Q)) (leng K) (Rl S k K)) 0 w
theorem fn_blk (S : Stp 𝔐) : Fn fun v : Fin 5 → 𝔐.N => blk S (v 0) (v 1) (v 2) (v 3) (v 4) := by unfold blk; rdd [fn_wr.app3, fn_dat.app4, (fn_Lb S).app4, fn_slo.app1, (fn_frs S).app3, fn_leng.app1, (fn_Rl S).app2]
theorem RR_blk (k p q K w : 𝔐.N) : RR S k (mov p q K w) = app (RR S k p) (app (Lb S k (RR S k p) (RR S k q) (slo (RR S k p))) (blk S k (RR S k p) (RR S k q) K w)) := by
  rw [RR_mov, mvR, ← app_as]; congr 1; rw [frs]
theorem fr_RR (p : 𝔐.N) (h : Leg p) (k : 𝔐.N) : Fr (RR S k p) := by
  refine strong2 (R := fun p k => Leg p → Fr (RR S k p)) (by rdd [sig_leg.ap1, sig_fr.ap1, (fn_RR S).app2]) (fun p ih k h => ?_) p k h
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

/-! ### More steps -/

/-- A step with more rows at the end: X(j), of constant length, without a row (0,·,·,3,…). -/
noncomputable def Stp.add (S : Stp 𝔐) (X : 𝔐.N → 𝔐.N) (hX : Fn fun v : Fin 1 → 𝔐.N => X (v 0)) (l : ∀ j, leng (X j) = leng (X 0)) (g : ∀ j, nu 4 ≤ j → Gd (X j)) : Stp 𝔐 where
  T j := app (S.T j) (X j)
  fn := by rdd [fn_app.app2, S.fn.app1, hX.app1]
  len j := by rw [Skl.leng_app, Skl.leng_app, S.len j, l j]
  ne := by rw [Skl.leng_app]; exact fun e => S.ne (le_antisymm (le_self_add.trans e.le) _root_.zero_le)
  fst j := by rw [nth_app1 (by rw [S.len j]; exact pos_iff_ne_zero.mpr S.ne)]; exact S.fst j
  gd j h := (S.gd j h).app (g j h)
/-- One more row node(j, j + |T(j)|): the library's `capStep`. -/
noncomputable def Stp.cap (S : Stp 𝔐) : Stp 𝔐 := S.add (fun j => cons (nod j (j + leng (S.T j))) 0) (by rdd [fn_nod.app2, fn_leng.app1, S.fn.app1]) (fun j => by rw [leng_cons, leng_cons])
  fun j h => .cons (gr_nod h _) .nil
/-- One more row (3, 4, j, k, k+1; 2), k = j + |T(j)|: the library's `feed`. -/
noncomputable def Stp.feed (S : Stp 𝔐) : Stp 𝔐 := S.add (fun j => cons (row [nu 3, nu 4, j, j + leng (S.T j), j + leng (S.T j) + 1] (nu 2)) 0) (by simp only [row, li]; rdd [fn_leng.app1, S.fn.app1])
  (fun j => by rw [leng_cons, leng_cons]) fun j _ => .cons (gr_thr _ _ _ _ _) .nil
/-- The step T_k that is used below k raises: for k = 1 the library's `largeRows`. -/
noncomputable def Stp.up (S : Stp 𝔐) (k : 𝔐.N) : Stp 𝔐 where
  T := Tb S k
  fn := by rdd [(fn_Tb S).app2]
  len j := by rw [leng_Tb, leng_Tb]
  ne := by rw [leng_Tb]; exact (tbl_pos k).ne'
  fst := Tb_first k
  gd _ h := gd_Tb h k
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

end LogicUnity.CrossRepo.WeakBase.Bas
