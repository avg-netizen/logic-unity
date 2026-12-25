import LogicUnity.CrossRepo.RoadWeakBaseBatOrd

/-!
# WEAK BASE, tapes over any base step of constant nonzero length (dropping `fst`), in every model of RCA₀

This module resolves Row 23 of `BLOCKED-OPUS56.md`: the hypothesis
`S.fst : ∀ j, fe (nth (S.T j) 0) = thr` ("the first row begins with 3") in
`LogicUnity.CrossRepo.WeakBase.Bat.Base` is **not needed** for unique reading,
nor for its order and well-order consequences (`prt_iff`, `tLt_prt`, `tp_lin`,
`tp_wo`, `change`, `carry`, `tp_eps`).

## Key ingredients (all Π⁰₁ / Σ⁰₀ inductions inside RCA₀)
* `Base0 𝔐`: a base step of the model — a function `T` of the model whose values
  have constant nonzero length `m₀ = leng (T 0)` and are tapes of rows for `j ≥ 4`,
  with **no** restriction on row 0 or any other row of `T j`.
* `Lb_anchor`, `Lb_after_m0`: in `Lb S k P Q j`, row `m₀` is always
  `(3, 4, j, j + m₀, j + m₀ + 1; 2)` (so `fe = 3`, 3rd entry `th = j`), and every
  row at index `t ≥ m₀` with `fe = 3` has 3rd entry `th = j`.
* `GoodSuf S s X c`: explicit cutpoint-length list `c` decomposing `X` into blocks
  of length `> m₀`, each anchored at offset `m₀` with `fe = 3` and `th = s + p`,
  and every `fe = 3` row in `[p + m₀, p + b)` carrying `th = s + p`.
* `no_shift`: a nonempty `GoodSuf S s X c` cannot also be a `GoodSuf S (s + δ) (drp X δ) c'`
  for `0 < δ ≤ m₀`.
* `bad_anchor`: every `Bad` row at index `n > 0` in `RR S k p` (`Leg p`) is followed
  within `m₀` rows by a row with `fe = 3`. This eliminates `cut` and `nb_all`.
* `bas0`: when `l = c` in `no_other_n`, the 4th entry (`ff`) at index
  `tbl S c + 4 + leng P` equals `k' = (o + W) + tbl S c` in `tup o W (Lb S c P Q o)`
  but never equals `k'` in `Lb S c P' Q' (o + W)`.
* `unique_reading`, `prt_iff`, `tLt_prt`, `tp_lin`, `tp_wo`, `change`, `carry`,
  `tp_eps`, `prt_ofBase`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.AnyStep
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Base steps without the first-row condition -/

/-- **A base step of the model without `fst`.** `T j` are the rows for the place `j`,
of constant nonzero length, and tapes of rows for `j ≥ 4`. -/
structure Base0 (𝔐 : Model.{u}) [RCA0 𝔐] where
  T : 𝔐.N → 𝔐.N
  fn : Fn fun v : Fin 1 → 𝔐.N => T (v 0)
  len : ∀ j, leng (T j) = leng (T 0)
  ne : leng (T 0) ≠ 0
  wt : ∀ j, nu 4 ≤ j → Wt (T j)

/-- Any `Bat.Base` (with `fst`) is a `Base0`. -/
def Base0.ofBase (S : Bat.Base 𝔐) : Base0 𝔐 := ⟨S.T, S.fn, S.len, S.ne, S.wt⟩

/-- The step given by any nonempty tape of rows `B` at the place 5 (no condition on row 0). -/
noncomputable def Base0.of (B : 𝔐.N) (h0 : B ≠ 0) (h2 : Wt B) : Base0 𝔐 where
  T j := tup (nu 5) (mns j (nu 5)) B
  fn := by rdd [fn_tup.app3, fn_mns.app2]
  len j := by rw [tup, tup, leng_act, leng_act]
  ne := by rw [tup, leng_act]; exact mt leng_eq_zero.mp h0
  wt j _ := wt_up h2 _ _

/-- The step `ε` as a `Base0`. -/
noncomputable def eps (𝔐 : Model.{u}) [RCA0 𝔐] : Base0 𝔐 := Base0.ofBase (Bat.eps 𝔐)

/-! ### Auxiliary list, entry, and arithmetic helpers -/

/-- The third entry of a row. -/
noncomputable def th (r : 𝔐.N) : 𝔐.N := hd (tl (tl (hd r)))
theorem fn_th : Fn fun v : Fin 1 → 𝔐.N => th (v 0) := by unfold th; tdd

section
variable {a b c d d' e i i' j j' k k' l m n o p q r s t w w' x y z A A' K K' L P P' Q Q' R R' U V W X X' Y Z xs : 𝔐.N}

theorem th_rrow (e : eact p 0 = 0) (r : 𝔐.N) : th (rrow p r) = eact p (th r) := by
  rw [th, hd_rrow, tl_ract, tl_ract, hd_ract e]; rfl
theorem th_row (a b c m : 𝔐.N) (s : List 𝔐.N) : th (row (a :: b :: c :: s) m) = c := by
  simp only [th, row, li, hd_cons, tl_cons]
theorem ff_row (a b c d m : 𝔐.N) (s : List 𝔐.N) : ff (row (a :: b :: c :: d :: s) m) = d := by
  simp only [ff, row, li, hd_cons, tl_cons]

theorem ls_drp (h : Ls l) (i : 𝔐.N) : Ls (drp l i) := by
  refine strong2 (R := fun l i => Ls l → Ls (drp l i)) (by rdd [fn_drp.app2, sig_ls.ap1]) (fun l ih i h => ?_) l i h
  by_cases l0 : l = 0
  · rw [l0, drp_nil]; exact ls_nil
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rwa [drp_zero]
  · rw [drp_ne l0]; exact ih _ (tl_lt l0) _ (ls_ne h l0).2

theorem nth_drp (l i k : 𝔐.N) : nth (drp l i) k = nth l (i + k) := by
  refine strong2 (R := fun l i => nth (drp l i) k = nth l (i + k)) (by rdd [fn_nth.app2, fn_drp.app2]) (fun l ih i => ?_) l i
  by_cases l0 : l = 0
  · rw [l0, drp_nil, nth_def, if_pos rfl, nth_def, if_pos rfl]
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [drp_zero, _root_.zero_add]
  · rw [drp_ne l0, add_right_comm, nth_ne l0]; exact ih _ (tl_lt l0) _

theorem drp_drp (l i j : 𝔐.N) : drp (drp l i) j = drp l (i + j) := by
  refine strong2 (R := fun l i => drp (drp l i) j = drp l (i + j)) (by rdd [fn_drp.app2]) (fun l ih i => ?_) l i
  by_cases l0 : l = 0
  · rw [l0, drp_nil, drp_nil, drp_nil]
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [drp_zero, _root_.zero_add]
  · rw [drp_ne l0, add_right_comm, drp_ne l0]; exact ih _ (tl_lt l0) _

theorem drp_app_le (h : i ≤ leng a) (b : 𝔐.N) : drp (app a b) i = app (drp a i) b := by
  refine strong2 (R := fun a i => i ≤ leng a → drp (app a b) i = app (drp a i) b) (by rdd [fn_leng.app1, fn_drp.app2, fn_app.app2]) (fun a ih i h => ?_) a i h
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [drp_zero, drp_zero]
  · have a0 : a ≠ 0 := fun k => by rw [k, leng_nil] at h; exact succ_ne_zero i (le_antisymm h _root_.zero_le)
    rw [app_cs a0, drp_cons, drp_ne a0]
    rw [leng_ne a0] at h
    exact ih _ (tl_lt a0) _ (le_of_add_le_add_right h)

theorem leng_drp_eq (h : i ≤ leng l) : leng (drp l i) = mns (leng l) i := by
  have e := leng_drp l i h
  exact add_left_cancel (a := i) (by rw [add_comm, e, mns_add h])

theorem tot_snc (xs n : 𝔐.N) : tot (snc xs n) = tot xs + n := by
  refine strong1 (R := fun xs => tot (snc xs n) = tot xs + n) (by rdd [fn_tot.app1, fn_snc.app2]) (fun xs ih => ?_) xs
  by_cases x0 : xs = 0
  · rw [x0, snc, app_nil, tot_cons, tot_nil, _root_.zero_add, RCA0.add_zero]
  · rw [snc, app_cs x0, tot_cons, tot_ne x0, add_assoc]
    exact congrArg (hd xs + ·) (ih _ (tl_lt x0))

theorem tot_tak_lt (h : Pos xs) (hs : s < leng xs) : tot (tak xs s) < tot xs := by
  refine strong2 (R := fun xs s => Pos xs → s < leng xs → tot (tak xs s) < tot xs) (by rdd [sig_pos.ap1, fn_leng.app1, fn_tot.app1, fn_tak.app2]) (fun xs ih s h hs => ?_) xs s h hs
  have x0 : xs ≠ 0 := fun k => by rw [k, leng_nil] at hs; exact not_lt_zero _ hs
  have h0 : 0 < hd xs := pos_iff_ne_zero.mpr (by have := h 0 (Skl.zero_lt_leng x0); rwa [Skl.nth_hd x0] at this)
  have h' : Pos (tl xs) := fun i hi => by have := h (i + 1) ((Skl.succ_lt_leng x0).mpr hi); rwa [nth_ne x0] at this
  rcases zero_or_succ s with rfl | ⟨s, rfl⟩
  · rw [tak_zero, tot_nil, tot_ne x0]; exact h0.trans_le le_self_add
  · rw [tak_ne x0, tot_cons, tot_ne x0]
    exact add_lt_add_right (ih _ (tl_lt x0) _ h' ((Skl.succ_lt_leng x0).mp hs)) _

theorem eact_up_not_between (h1 : o ≤ eact (pair 1 (pair o W)) x) (h2 : eact (pair 1 (pair o W)) x < o + W) : False := by
  rw [eact_up] at h1 h2
  split_ifs at h1 h2 with c
  · exact c.not_ge h1
  · exact (add_le_add_left (not_lt.mp c) W).not_gt h2

theorem up_ge (h : o ≤ x) (W : 𝔐.N) : eact (pair 1 (pair o W)) x = x + W := by
  rw [eact_up, if_neg h.not_gt]

theorem rel_ne_self_hi (hk : nu 4 ≤ k) (x : 𝔐.N) : eact (pair 0 (pair (mns k 1) k)) x ≠ k := by
  rw [eact_rel]
  have h3k : thr < k := thr_lt4.trans_le hk
  have h1k : (1 : 𝔐.N) ≤ k := by
    rw [show (1 : 𝔐.N) = nu 1 by simp [nu]]
    exact (nu_lt (i := 1) (j := 4) (by decide)).le.trans hk
  split_ifs with a b
  · exact (a.trans h3k).ne
  · have hmin : min (mns k 1) k = mns k 1 := min_eq_left (mns_le k 1)
    rw [hmin]
    have hge : k + nu 2 = thr + mns k 1 := by
      have : (thr : 𝔐.N) = 1 + nu 2 := by simp only [thr, nu]; ring
      rw [this, add_right_comm, mns_add h1k]
    rw [← hge]
    exact (lt_add_of_pos_right k (nu_lt (i := 0) (j := 2) (by decide))).ne'
  · exact (lt_add_of_pos_left k (thr_pos.trans_le (not_lt.mp a))).ne'

theorem strong4 {R : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    (h : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => R (v 0) (v 1) (v 2) (v 3))
    (s : ∀ x, (∀ y, y < x → ∀ a b c, R y a b c) → ∀ a b c, R x a b c) :
    ∀ x a b c, R x a b c := by
  intro x a b c
  have := strong2 (R := fun x p => R x (fst p) (fst (snd p)) (snd (snd p)))
    (h.fn (σ := ![fun v => v 0, fun v => fst (v 1), fun v => fst (snd (v 1)), fun v => snd (snd (v 1))]) (by intro i; fin_cases i <;> simp <;> rdd))
    (fun x ih p => s x (fun y hy a b c => by have := ih y hy (pair a (pair b c)); simpa only [fst_pair, snd_pair] using this) _ _ _) x (pair a (pair b c))
  simpa only [fst_pair, snd_pair] using this

theorem strong6 {R : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    (h : Sig0 𝔐 fun v : Fin 6 → 𝔐.N => R (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
    (s : ∀ x, (∀ y, y < x → ∀ a b c d e, R y a b c d e) → ∀ a b c d e, R x a b c d e) :
    ∀ x a b c d e, R x a b c d e := by
  intro x a b c d e
  have := strong2 (R := fun x p => R x (fst p) (fst (snd p)) (fst (snd (snd p))) (fst (snd (snd (snd p)))) (snd (snd (snd (snd p)))))
    (h.fn (σ := ![fun v => v 0, fun v => fst (v 1), fun v => fst (snd (v 1)), fun v => fst (snd (snd (v 1))), fun v => fst (snd (snd (snd (v 1)))), fun v => snd (snd (snd (snd (v 1))))]) (by intro i; fin_cases i <;> simp <;> rdd))
    (fun x ih p => s x (fun y hy a b c d e => by have := ih y hy (pair a (pair b (pair c (pair d e)))); simpa only [fst_pair, snd_pair] using this) _ _ _ _ _) x (pair a (pair b (pair c (pair d e))))
  simpa only [fst_pair, snd_pair] using this

theorem strong7 {R : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    (h : Sig0 𝔐 fun v : Fin 7 → 𝔐.N => R (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    (s : ∀ x, (∀ y, y < x → ∀ a b c d e f, R y a b c d e f) → ∀ a b c d e f, R x a b c d e f) :
    ∀ x a b c d e f, R x a b c d e f := by
  intro x a b c d e f
  have := strong2 (R := fun x p => R x (fst p) (fst (snd p)) (fst (snd (snd p))) (fst (snd (snd (snd p)))) (fst (snd (snd (snd (snd p))))) (snd (snd (snd (snd (snd p))))))
    (h.fn (σ := ![fun v => v 0, fun v => fst (v 1), fun v => fst (snd (v 1)), fun v => fst (snd (snd (v 1))), fun v => fst (snd (snd (snd (v 1)))), fun v => fst (snd (snd (snd (snd (v 1))))), fun v => snd (snd (snd (snd (snd (v 1)))))]) (by intro i; fin_cases i <;> simp <;> rdd))
    (fun x ih p => s x (fun y hy a b c d e f => by have := ih y hy (pair a (pair b (pair c (pair d (pair e f))))); simpa only [fst_pair, snd_pair] using this) _ _ _ _ _ _) x (pair a (pair b (pair c (pair d (pair e f)))))
  simpa only [fst_pair, snd_pair] using this
end

section
variable {a b c d d' e i i' j j' k k' l m n o p q r r' s sR t w w' x y z A A' B K K' L P P' Q Q' R R' U V W X X' Y Z xs cX cX' cY cR cR' : 𝔐.N} {S : Base0 𝔐}

/-! ### The rows of a source over a `Base0` step -/

attribute [local irreducible] T0 Tn trel tunr tup tdn nod slo Bl dbl snc dat pce

open Classical in
theorem Tb_ex (S : Base0 𝔐) : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ j k, A j k = if k = 0 then S.T j else Tn j (A j (pd k)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun j k s => if k = 0 then S.T j else Tn j (ent s (pair j (pd k)))) (by tdd [S.fn.app1, fn_Tn.app2])
  refine ⟨F, hF, fun j k => ?_⟩
  obtain ⟨s, h, val⟩ := e j k
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) j)]

/-- **The base `T_k(j)`.** -/
noncomputable def Tb (S : Base0 𝔐) (k j : 𝔐.N) : 𝔐.N := (Tb_ex S).choose j k
theorem fn_Tb (S : Base0 𝔐) : Fn fun v : Fin 2 → 𝔐.N => Tb S (v 0) (v 1) := (Tb_ex S).choose_spec.1.app2 (.var 1) (.var 0)
@[simp] theorem Tb_zero (j : 𝔐.N) : Tb S 0 j = S.T j := by rw [Tb, (Tb_ex S).choose_spec.2, if_pos rfl]
@[simp] theorem Tb_succ (k j : 𝔐.N) : Tb S (k + 1) j = Tn j (Tb S k j) := by rw [Tb, (Tb_ex S).choose_spec.2, if_neg (succ_ne_zero _), pd_succ]; rfl

/-- `L(j)`: the base at `j`, then `Bl_P`, then `Q` at the next place. -/
noncomputable def Lb (S : Base0 𝔐) (k P Q j : 𝔐.N) : 𝔐.N := app (Tb S k j) (dbl Q (Bl P j (j + leng (Tb S k j))) (j + leng (Tb S k j)))
theorem fn_Lb (S : Base0 𝔐) : Fn fun v : Fin 4 → 𝔐.N => Lb S (v 0) (v 1) (v 2) (v 3) := by unfold Lb; rdd [fn_app.app2, (fn_Tb S).app2, fn_dbl.app3, fn_Bl.app3, fn_leng.app1]
attribute [local irreducible] Lb

/-- `P`, then `L(slot P)`. -/
noncomputable def frs (S : Base0 𝔐) (k P Q : 𝔐.N) : 𝔐.N := app P (Lb S k P Q (slo P))
theorem fn_frs (S : Base0 𝔐) : Fn fun v : Fin 3 → 𝔐.N => frs S (v 0) (v 1) (v 2) := by unfold frs; rdd [fn_app.app2, (fn_Lb S).app4, fn_slo.app1]
attribute [local irreducible] frs

/-- The rows of a move, from the rows `P, Q` of its operands and the list `K` of the rows of its `d` kids. -/
noncomputable def mvR (S : Base0 𝔐) (k P Q d K w : 𝔐.N) : 𝔐.N := app (frs S k P Q) (wr (dat (Lb S k P Q (slo (frs S k P Q))) (slo (frs S k P Q)) d K) 0 w)
theorem fn_mvR (S : Base0 𝔐) : Fn fun v : Fin 6 → 𝔐.N => mvR S (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by unfold mvR; rdd [fn_app.app2, (fn_frs S).app3, fn_wr.app3, fn_dat.app4, (fn_Lb S).app4, fn_slo.app1]
attribute [local irreducible] mvR

open Classical in
theorem RR_ex (S : Base0 𝔐) : ∃ C L : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => C (v 0) (v 1)) ∧ Fn (fun v : Fin 2 → 𝔐.N => L (v 0) (v 1)) ∧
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

/-- **The rows `R_k(p)` of the source `p`.** -/
noncomputable def RR (S : Base0 𝔐) (k p : 𝔐.N) : 𝔐.N := (RR_ex S).choose k p
/-- The list of the rows of a list of sources. -/
noncomputable def Rl (S : Base0 𝔐) (k l : 𝔐.N) : 𝔐.N := (RR_ex S).choose_spec.choose k l
theorem fn_RR (S : Base0 𝔐) : Fn fun v : Fin 2 → 𝔐.N => RR S (v 0) (v 1) := (RR_ex S).choose_spec.choose_spec.1
theorem fn_Rl (S : Base0 𝔐) : Fn fun v : Fin 2 → 𝔐.N => Rl S (v 0) (v 1) := (RR_ex S).choose_spec.choose_spec.2.1
@[simp] theorem RR_seed : RR S k 0 = fac := by rw [RR, (RR_ex S).choose_spec.choose_spec.2.2.1, src_seed]
@[simp] theorem RR_rai : RR S k (rai t) = RR S (k + 1) t := by rw [RR, (RR_ex S).choose_spec.choose_spec.2.2.1, src_rai, tl_rai]; rfl
@[simp] theorem RR_mov : RR S k (mov p q K w) = mvR S k (RR S k p) (RR S k q) (leng K) (Rl S k K) w := by
  rw [RR, (RR_ex S).choose_spec.choose_spec.2.2.1, src_mov, mp1_mov, mp2_mov, mpk_mov, mpw_mov]; rfl
@[simp] theorem Rl_nil : Rl S k 0 = 0 := by rw [Rl, (RR_ex S).choose_spec.choose_spec.2.2.2, if_pos rfl]
@[simp] theorem Rl_cons : Rl S k (cons a l) = cons (RR S k a) (Rl S k l) := by rw [Rl, (RR_ex S).choose_spec.choose_spec.2.2.2, if_neg (cons_ne _ _), hd_cons, tl_cons]; rfl

/-- **`print p`**: the stem, then the rows of the canonical source. -/
noncomputable def prt (S : Base0 𝔐) (p : 𝔐.N) : 𝔐.N := app stm (RR S 0 (can p))
theorem fn_prt (S : Base0 𝔐) : Fn fun v : Fin 1 → 𝔐.N => prt S (v 0) := by unfold prt; rdd [fn_app.app2, (fn_RR S).app2, fn_can.app1]
theorem prt_congr {p q : 𝔐.N} (h : can p = can q) : prt S p = prt S q := by rw [prt, prt, h]

/-! ### Lengths, well-typedness, and `Gt` -/

/-- `|T_k(j)|`. -/
noncomputable def tbl (S : Base0 𝔐) (k : 𝔐.N) : 𝔐.N := k * nu 6 + leng (S.T 0)
theorem fn_tbl (S : Base0 𝔐) : Fn fun v : Fin 1 → 𝔐.N => tbl S (v 0) := by unfold tbl; rdd
theorem tbl_succ (k : 𝔐.N) : tbl S (k + 1) = tbl S k + nu 6 := by unfold tbl; ring
theorem tbl_zero : tbl S (0 : 𝔐.N) = leng (S.T 0) := by unfold tbl; ring
theorem tbl_pos (k : 𝔐.N) : 0 < tbl S k := (pos_iff_ne_zero.mpr S.ne).trans_le le_add_self
theorem m0_le_tbl (k : 𝔐.N) : leng (S.T 0) ≤ tbl S k := le_add_self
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
theorem m0_lt_leng_Lb (k P Q j : 𝔐.N) : leng (S.T 0) < leng (Lb S k P Q j) := by
  rw [leng_Lb]; exact (m0_le_tbl k).trans_lt (lt_add_of_pos_right _ ((nu_lt (i := 0) (j := 4) (by decide)).trans_le le_self_add))
theorem Lb_ne0 (k P Q j : 𝔐.N) : Lb S k P Q j ≠ 0 := by
  rw [Lb]; exact app_ne0 (fun e => (tbl_pos (S := S) k).ne' (by rw [← leng_Tb k j, e, leng_nil])) _

theorem gt_Tb (h : nu 4 ≤ j) (k : 𝔐.N) : Bat.Gt (leng (S.T 0)) (Tb S k j) := by
  refine strong1 (R := fun k => Bat.Gt (leng (S.T 0)) (Tb S k j)) (by rdd [Bat.sig_gt.ap2, (fn_Tb S).app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero]; exact ⟨S.wt _ h, fun m hm tm => absurd (hm.trans_le ((S.len j).le.trans tm)) (lt_irrefl _)⟩
  · rw [Tb_succ, Tn]
    exact (ih _ (lt_succ_self _)).app (by rw [leng_Tb]; exact le_add_self) ((gd_Bl .nil h (h.trans le_self_add)).app (.cons (gr_thr _ _ _ _ _) (.cons (gr_nod h _) .nil)))

theorem gt_Lb (hP : Wt P) (hQ : Wt Q) (h : nu 4 ≤ j) (k : 𝔐.N) : Bat.Gt (leng (S.T 0)) (Lb S k P Q j) := by
  have h' : nu 4 ≤ j + leng (Tb S k j) := h.trans le_self_add
  rw [Lb, dbl]
  refine (gt_Tb h k).app (by rw [leng_Tb]; exact le_add_self) ((gd_Bl hP h h').app (gd_rel hQ (nu_pos4 h').2.2.1 fun e => ?_))
  rw [leng_Bl] at e
  exact (nu_ne (𝔐 := 𝔐) (i := 4) (j := 0) (by decide)) (le_antisymm ((le_self_add.trans le_add_self).trans e.le) _root_.zero_le)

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
theorem Lb_low (h : a < k) (P Q j : 𝔐.N) : fe (nth (Lb S k P Q j) (tbl S a + nu 4)) = thr := by
  rw [lt_Lb, Tb_low h]; exact (add_lt_add_right (nu_lt (by decide)) _).trans_le (tbl_lt h)
theorem Lb_fst (h : m < leng P) (k Q j : 𝔐.N) : fe (nth (Lb S k P Q j) (tbl S k + (nu 4 + m))) = 0 ↔ fe (nth P m) = 0 := by
  rw [Lb, ← leng_Tb k j, nth_app2, dbl, nth_app1, Bl, nth_li4, trel, nth_act, fe_rrow (rel_zero _ _), rel_eq0]
  rw [leng_Bl]; exact add_lt_add_right h _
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

/-- The rows of the blocks of a move. -/
noncomputable def blk (S : Base0 𝔐) (k P Q K w : 𝔐.N) : 𝔐.N := wr (dat (Lb S k P Q (slo (frs S k P Q))) (slo (frs S k P Q)) (leng K) (Rl S k K)) 0 w
theorem fn_blk (S : Base0 𝔐) : Fn fun v : Fin 5 → 𝔐.N => blk S (v 0) (v 1) (v 2) (v 3) (v 4) := by unfold blk; rdd [fn_wr.app3, fn_dat.app4, (fn_Lb S).app4, fn_slo.app1, (fn_frs S).app3, fn_leng.app1, (fn_Rl S).app2]
theorem RR_blk (k p q K w : 𝔐.N) : RR S k (mov p q K w) = app (RR S k p) (app (Lb S k (RR S k p) (RR S k q) (slo (RR S k p))) (blk S k (RR S k p) (RR S k q) K w)) := by
  rw [RR_mov, mvR, ← app_as]; congr 1; rw [frs]

theorem fr_RR (p : 𝔐.N) (h : Leg p) (k : 𝔐.N) : Bat.Fr (RR S k p) := by
  refine strong2 (R := fun p k => Leg p → Bat.Fr (RR S k p)) (by rdd [sig_leg.ap1, Bat.sig_fr.ap1, (fn_RR S).app2]) (fun p ih k h => ?_) p k h
  rcases leg_iff.mp h with rfl | ⟨e, l⟩ | ⟨e, l1, l2, ⟨-, l3⟩, -⟩
  · rw [RR_seed]; exact ⟨Urd.fr_fac.1, Urd.fr_fac.2.2.1, Urd.fr_fac.2.2.2⟩
  · have : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
    rw [e, RR_rai]; exact ih _ (tl_lt this) _ l
  · have p0 : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
    obtain ⟨a, b, c, -⟩ := mp_lt p0
    rw [e, RR_blk]
    have h1 := ih _ a k l1
    have h2 := ih _ b k l2
    refine h1.app (All.app (gt_Lb h1.1 h2.1 (slo_ge _) k).1 (Bat.wt_wr (gt_Lb h1.1 h2.1 (slo_ge _) k).1 (fun i hi => ?_) _ _))
    rw [nth_Rl _ _ _ hi]; exact (ih _ ((nth_le _ i).trans_lt c) k (l3 i hi)).1

/-! ### The anchor at row `m₀ = |T(0)|`, and `fe = 3 → th = j` at rows `≥ m₀` -/

theorem Bl_first (P j k : 𝔐.N) : nth (Bl P j k) 0 = row [nu 3, nu 4, j, k, k + 1] (nu 2) := by
  rw [Bl, nth_app1 (by rw [leng_li4]; exact nu_lt (i := 0) (j := 4) (by decide)), li, nth_zero]

theorem Bl_thr_th (hj : nu 4 ≤ k) (t : 𝔐.N) (ht : t < leng (Bl P j k)) (hf : fe (nth (Bl P j k) t) = thr) :
    th (nth (Bl P j k) t) = j := by
  rw [Bl] at ht hf ⊢
  rcases lt_app ht with q | ⟨r, q, rfl⟩
  · rw [nth_app1 q] at hf ⊢
    rw [leng_li4] at q
    rcases zero_or_succ t with rfl | ⟨t, rfl⟩
    · simp only [li, nth_zero, th_row]
    rcases zero_or_succ t with rfl | ⟨t, rfl⟩
    · simp only [li, nth_succ, nth_zero, nod, fe_row] at hf
      exact absurd hf.symm thr_ne
    rcases zero_or_succ t with rfl | ⟨t, rfl⟩
    · simp only [li, nth_succ, nth_zero, th_row]
    rcases zero_or_succ t with rfl | ⟨t, rfl⟩
    · simp only [li, nth_succ, nth_zero, nod, fe_row] at hf
      exact absurd hf.symm thr_ne
    · have h4 : nu 4 ≤ t + 1 + 1 + 1 + 1 := by
        rw [show (nu 4 : 𝔐.N) = 0 + 1 + 1 + 1 + 1 from rfl]
        exact add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left _root_.zero_le 1) 1) 1) 1
      exact absurd q h4.not_gt
  · rw [nth_app2, trel, nth_act, fe_rrow (rel_zero _ _)] at hf
    exact absurd hf (rel_thr (nu_pos4 hj).2.2.2 (nu_pos4 hj).2.1 _)

theorem Tb_anchor (k j : 𝔐.N) (hk : 0 < k) :
    nth (Tb S k j) (leng (S.T 0)) = row [nu 3, nu 4, j, j + leng (S.T 0), j + leng (S.T 0) + 1] (nu 2) := by
  refine strong1 (R := fun k => 0 < k → nth (Tb S k j) (leng (S.T 0)) = row [nu 3, nu 4, j, j + leng (S.T 0), j + leng (S.T 0) + 1] (nu 2))
    (by rdd [fn_nth.app2, (fn_Tb S).app2, fn_leng.app1]) (fun k ih hk => ?_) k hk
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · exact absurd hk (lt_irrefl _)
  · rw [Tb_succ, Tn]
    rcases zero_or_succ k with rfl | ⟨k, rfl⟩
    · have hlen : leng (Tb S 0 j) = leng (S.T 0) := by rw [leng_Tb, tbl_zero]
      rw [← hlen, ← RCA0.add_zero (leng (Tb S 0 j)), nth_app2, nth_app1 (by rw [leng_Bl]; exact (nu_lt (i := 0) (j := 4) (by decide)).trans_le le_self_add), Bl_first, hlen]
    · have hlt : leng (S.T 0) < leng (Tb S (k + 1) j) := by
        rw [leng_Tb, tbl_succ]
        exact (m0_le_tbl k).trans_lt (lt_add_of_pos_right _ (nu_lt (i := 0) (j := 6) (by decide)))
      rw [nth_app1 hlt]
      exact ih (k + 1) (lt_succ_self _) (pos_iff_ne_zero.mpr (succ_ne_zero _))

theorem Lb_anchor (k P Q j : 𝔐.N) :
    nth (Lb S k P Q j) (leng (S.T 0)) = row [nu 3, nu 4, j, j + leng (S.T 0), j + leng (S.T 0) + 1] (nu 2) := by
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · have hlen : leng (Tb S 0 j) = leng (S.T 0) := by rw [leng_Tb, tbl_zero]
    rw [Lb, ← hlen, ← RCA0.add_zero (leng (Tb S 0 j)), nth_app2, dbl, nth_app1 (by rw [leng_Bl]; exact (nu_lt (i := 0) (j := 4) (by decide)).trans_le le_self_add), Bl_first, hlen]
  · have hlt : leng (S.T 0) < tbl S (k + 1) := by
      rw [tbl_succ]; exact (m0_le_tbl k).trans_lt (lt_add_of_pos_right _ (nu_lt (i := 0) (j := 6) (by decide)))
    rw [lt_Lb hlt, Tb_anchor _ _ (pos_iff_ne_zero.mpr (succ_ne_zero _))]

theorem Lb_anchor_fe (k P Q j : 𝔐.N) : fe (nth (Lb S k P Q j) (leng (S.T 0))) = thr := by
  rw [Lb_anchor, fe_row, thr_nu]

theorem Lb_anchor_th (k P Q j : 𝔐.N) : th (nth (Lb S k P Q j) (leng (S.T 0))) = j := by
  rw [Lb_anchor, th_row]

theorem Tb_after_m0 (hj : nu 4 ≤ j) (k : 𝔐.N) :
    ∀ t, leng (S.T 0) ≤ t → t < leng (Tb S k j) → fe (nth (Tb S k j) t) = thr → th (nth (Tb S k j) t) = j := by
  refine strong1 (R := fun k => ∀ t, t < leng (Tb S k j) → leng (S.T 0) ≤ t → fe (nth (Tb S k j) t) = thr → th (nth (Tb S k j) t) = j)
    (by unfold fe th; tdd [fn_leng.app1, (fn_Tb S).app2, fn_nth.app2]) (fun k ih t ht hmt hf => ?_) k |> fun H t hmt ht hf => H t ht hmt hf
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [leng_Tb, tbl_zero] at ht; exact absurd ht hmt.not_gt
  · rw [Tb_succ, Tn] at ht hf ⊢
    rcases lt_app ht with q | ⟨r, q, rfl⟩
    · rw [nth_app1 q] at hf ⊢; exact ih _ (lt_succ_self _) _ q hmt hf
    · rw [nth_app2] at hf ⊢
      rcases lt_app q with q1 | ⟨u, q1, rfl⟩
      · rw [nth_app1 q1] at hf ⊢
        exact Bl_thr_th (hj.trans le_self_add) _ q1 hf
      · rw [nth_app2] at hf ⊢
        rcases zero_or_succ u with rfl | ⟨u, rfl⟩
        · simp only [li, nth_zero, th_row]
        rcases zero_or_succ u with rfl | ⟨u, rfl⟩
        · simp only [li, nth_succ, nth_zero, nod, fe_row] at hf
          exact absurd hf.symm thr_ne
        · have h2 : leng (li [row [nu 3, nu 4, j, j + leng (Tb S k j) + nu 2, j + leng (Tb S k j) + nu 4, j + leng (Tb S k j) + nu 5] (nu 3), nod j (j + leng (Tb S k j) + nu 5)]) = nu 2 := by
            simp only [li, leng_cons, leng_nil, nu]
          rw [h2] at q1
          have hge : nu 2 ≤ u + 1 + 1 := by
            rw [show (nu 2 : 𝔐.N) = 0 + 1 + 1 from rfl]
            exact add_le_add_left (add_le_add_left _root_.zero_le 1) 1
          exact absurd q1 hge.not_gt

theorem Lb_after_m0 (hj : nu 4 ≤ j) (k P Q : 𝔐.N) (t : 𝔐.N) (hmt : leng (S.T 0) ≤ t) (ht : t < leng (Lb S k P Q j)) (hf : fe (nth (Lb S k P Q j) t) = thr) :
    th (nth (Lb S k P Q j) t) = j := by
  rw [Lb] at ht hf ⊢
  rcases lt_app ht with q | ⟨r, q, rfl⟩
  · rw [nth_app1 q] at hf ⊢; exact Tb_after_m0 hj k _ hmt q hf
  · rw [nth_app2] at hf ⊢
    rw [dbl] at q hf ⊢
    rcases lt_app q with q1 | ⟨u, q1, rfl⟩
    · rw [nth_app1 q1] at hf ⊢
      exact Bl_thr_th (hj.trans le_self_add) _ q1 hf
    · rw [nth_app2, trel, nth_act, fe_rrow (rel_zero _ _)] at hf
      have h' : nu 4 ≤ j + leng (Tb S k j) := hj.trans le_self_add
      have d0 : mns (j + leng (Tb S k j)) (nu 4) + leng (Bl P j (j + leng (Tb S k j))) ≠ 0 := fun e => by
        rw [leng_Bl] at e
        exact (nu_ne (𝔐 := 𝔐) (i := 4) (j := 0) (by decide)) (le_antisymm ((le_self_add.trans le_add_self).trans e.le) _root_.zero_le)
      exact absurd hf (rel_thr (nu_pos4 h').2.2.1 d0 _)

/-! ### `bad_anchor`: every `Bad` row after row 0 is followed within `m₀` rows by `fe = 3` -/

theorem bad_wr_anchor (hL0 : leng (S.T 0) < leng L) (hLm : fe (nth L (leng (S.T 0))) = thr) (ho : nu 4 ≤ o)
    (hL : Bat.Gt (leng (S.T 0)) L) (hK : Bat.Ks d K) :
    ∀ w xs m : 𝔐.N, m < leng (wr (dat L o d K) xs w) → Bat.Bad (nth (wr (dat L o d K) xs w) m) →
      ∃ t₀, t₀ < leng (S.T 0) + 1 ∧ 0 < t₀ ∧ m + t₀ < leng (wr (dat L o d K) xs w) ∧ fe (nth (wr (dat L o d K) xs w) (m + t₀)) = thr := by
  refine strong3 (by unfold Bat.Bad fe ff; tdd [fn_leng.app1, fn_nth.app2, fn_wr.app3]) fun w ih xs m hm hb => ?_
  have o1 : thr < o := thr_lt4.trans_le ho
  by_cases w0 : w = 0
  · rw [w0, wr_nil, leng_nil] at hm; exact absurd hm (not_lt_zero _)
  rw [wr_ne0 w0] at hm hb ⊢
  rcases lt_app hm with q | ⟨m', q, rfl⟩
  · rw [nth_app1 q] at hb
    rcases lt_or_ge (hd w) d with h | h
    · rw [pce_kid h] at q hb ⊢
      have g : Bat.Gt (leng (S.T 0)) (tup o (tot xs) (dbl (nth K (hd w)) L o)) := by
        rw [dbl]
        refine (hL.app hL0.le (gd_rel (hK _ h) (nu_pos4 ho).2.2.1 fun e => ?_)).up ho _
        exact (pos_iff_ne_zero.mpr S.ne).ne' (le_antisymm (hL0.le.trans (le_add_self.trans e.le)) _root_.zero_le)
      have hm0 : m < leng (S.T 0) := not_le.mp fun c => g.2 m q c hb
      refine ⟨mns (leng (S.T 0)) m, (lt_succ_le _ _).mpr (mns_le _ _), ?_, ?_, ?_⟩
      · exact pos_iff_ne_zero.mpr fun e => by have := mns_add hm0.le; rw [e, RCA0.add_zero] at this; exact hm0.ne this
      · rw [mns_add hm0.le, Skl.leng_app, tup, leng_act, leng_dbl]
        exact (hL0.trans_le le_self_add).trans_le le_self_add
      · rw [mns_add hm0.le, nth_app1 (by rw [tup, leng_act, leng_dbl]; exact hL0.trans_le le_self_add),
            tup, nth_act, fe_rrow (up_zero (thr_pos.trans o1) _), up_low o1, dbl, nth_app1 hL0]
        exact hLm
    · rw [pce_link h] at q hb
      exact absurd hb ((All.cons (gr_nod (ho.trans le_self_add) _) .nil : Gd _).2 m q).2
  · rw [nth_app2] at hb
    obtain ⟨t₀, ht1, ht2, ht3, ht4⟩ := ih _ (tl_lt w0) _ m' q hb
    refine ⟨t₀, ht1, ht2, ?_, ?_⟩
    · rw [Skl.leng_app, add_assoc]; exact add_lt_add_right ht3 _
    · rw [add_assoc, nth_app2]; exact ht4

theorem bad_anchor (h : Leg p) (hn : n < leng (RR S k p)) (n0 : n ≠ 0) (hb : Bat.Bad (nth (RR S k p) n)) :
    ∃ t₀, 0 < t₀ ∧ t₀ ≤ leng (S.T 0) ∧ n + t₀ < leng (RR S k p) ∧ fe (nth (RR S k p) (n + t₀)) = thr := by
  have key : ∀ p k n, Leg p → n < leng (RR S k p) → n ≠ 0 → Bat.Bad (nth (RR S k p) n) →
      ∃ t₀, t₀ < leng (S.T 0) + 1 ∧ 0 < t₀ ∧ n + t₀ < leng (RR S k p) ∧ fe (nth (RR S k p) (n + t₀)) = thr := by
    refine strong3 (by unfold Bat.Bad fe ff; tdd [sig_leg.ap1, (fn_RR S).app2, fn_leng.app1, fn_nth.app2]) fun p ih k n h hn n0 hb => ?_
    rcases leg_iff.mp h with rfl | ⟨e, l⟩ | ⟨e, l1, l2, ⟨-, l3⟩, -⟩
    · rw [RR_seed] at hn hb; exact (Urd.fr_fac.later n0 hn hb.1 hb.2).elim
    · have p0 : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
      rw [e, RR_rai] at hn hb ⊢
      exact ih _ (tl_lt p0) (k + 1) n l hn n0 hb
    · have p0 : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
      obtain ⟨a, b, c, -⟩ := mp_lt p0
      have f1 := fr_RR (S := S) _ l1 k
      have f2 := fr_RR (S := S) _ l2 k
      have E : RR S k p = app (RR S k (mp1 p)) (app (Lb S k (RR S k (mp1 p)) (RR S k (mp2 p)) (slo (RR S k (mp1 p)))) (blk S k (RR S k (mp1 p)) (RR S k (mp2 p)) (mpk p) (mpw p))) := by
        conv_lhs => rw [e, RR_blk]
      rw [E] at hn hb ⊢
      rcases lt_app hn with q | ⟨m, q, rfl⟩
      · rw [nth_app1 q] at hb
        obtain ⟨t₀, ht1, ht2, ht3, ht4⟩ := ih _ a k n l1 q n0 hb
        exact ⟨t₀, ht1, ht2, by rw [Skl.leng_app]; exact ht3.trans_le le_self_add, by rw [nth_app1 ht3]; exact ht4⟩
      rw [nth_app2] at hb
      rcases lt_app q with q1 | ⟨m', q1, rfl⟩
      · rw [nth_app1 q1] at hb
        have hm0 : m < leng (S.T 0) := not_le.mp fun c => (gt_Lb f1.1 f2.1 (slo_ge _) k).2 m q1 c hb
        refine ⟨mns (leng (S.T 0)) m, (lt_succ_le _ _).mpr (mns_le _ _), ?_, ?_, ?_⟩
        · exact pos_iff_ne_zero.mpr fun z => by have := mns_add hm0.le; rw [z, RCA0.add_zero] at this; exact hm0.ne this
        · rw [add_assoc, mns_add hm0.le, Skl.leng_app, Skl.leng_app]
          exact add_lt_add_right ((m0_lt_leng_Lb _ _ _ _).trans_le le_self_add) _
        · rw [add_assoc, mns_add hm0.le, nth_app2, nth_app1 (m0_lt_leng_Lb _ _ _ _), Lb_anchor_fe]
      · rw [nth_app2] at hb
        have wK : Bat.Ks (leng (mpk p)) (Rl S k (mpk p)) := fun i hi => by rw [nth_Rl _ _ _ hi]; exact (fr_RR _ (l3 i hi) k).1
        obtain ⟨t₀, ht1, ht2, ht3, ht4⟩ := bad_wr_anchor (m0_lt_leng_Lb _ _ _ _) (Lb_anchor_fe _ _ _ _) (slo_ge _) (gt_Lb f1.1 f2.1 (slo_ge _) k) wK (mpw p) 0 m' q1 hb
        refine ⟨t₀, ht1, ht2, ?_, ?_⟩
        · rw [Skl.leng_app, Skl.leng_app, add_assoc, add_assoc]; exact add_lt_add_right (add_lt_add_right ht3 _) _
        · rw [add_assoc, add_assoc, nth_app2, nth_app2]; exact ht4
  obtain ⟨t₀, ht1, ht2, ht3, ht4⟩ := key p k n h hn n0 hb
  exact ⟨t₀, ht2, (lt_succ_le _ _).mp ht1, ht3, ht4⟩

/-! ### `GoodSuf` and `no_shift`: replacing `Cs` without `S.fst` -/

/-- `X` starts at slot `s` and is partitioned by the list of block lengths `c`,
where each block has length `> m₀`, has `fe = 3` and `th = s + p` at offset `m₀`,
and every `fe = 3` row in `[p + m₀, p + b)` has `th = s + p`. -/
def GoodSuf (S : Base0 𝔐) (s X c : 𝔐.N) : Prop :=
  Ls X ∧ Ls c ∧ tot c = leng X ∧
  ∀ i, i < leng c →
    leng (S.T 0) < nth c i ∧
    fe (nth X (tot (tak c i) + leng (S.T 0))) = thr ∧
    th (nth X (tot (tak c i) + leng (S.T 0))) = s + tot (tak c i) ∧
    ∀ t, t < tot (tak c i) + nth c i → tot (tak c i) + leng (S.T 0) ≤ t →
      fe (nth X t) = thr → th (nth X t) = s + tot (tak c i)

theorem sig_good (S : Base0 𝔐) : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => GoodSuf S (v 0) (v 1) (v 2) := by
  unfold GoodSuf fe th
  tdd [sig_ls.ap1, fn_tot.app1, fn_leng.app1, fn_nth.app2, fn_tak.app2]

theorem good_nil (S : Base0 𝔐) (s : 𝔐.N) : GoodSuf S s 0 0 :=
  ⟨ls_nil, ls_nil, by rw [tot_nil, leng_nil], fun _ h => absurd (leng_nil (𝔐 := 𝔐) ▸ h) (not_lt_zero _)⟩

theorem good_app (hB : Ls B) (hBm : leng (S.T 0) < leng B)
    (hBfe : fe (nth B (leng (S.T 0))) = thr) (hBth : th (nth B (leng (S.T 0))) = s)
    (hBall : ∀ t, leng (S.T 0) ≤ t → t < leng B → fe (nth B t) = thr → th (nth B t) = s)
    (hX : GoodSuf S (s + leng B) X c) :
    GoodSuf S s (app B X) (cons (leng B) c) := by
  refine ⟨ls_app hB hX.1, ls_cons.mpr hX.2.1, by rw [tot_cons, hX.2.2.1, Skl.leng_app], fun i hi => ?_⟩
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [tak_zero, tot_nil, nth_zero, _root_.zero_add, RCA0.add_zero, nth_app1 hBm]
    refine ⟨hBm, hBfe, hBth, fun t ht hmt hf => ?_⟩
    rw [_root_.zero_add] at ht
    rw [nth_app1 ht] at hf ⊢
    exact hBall t hmt ht hf
  · rw [leng_cons] at hi
    have hi' : i < leng c := lt_of_add_lt_add_right hi
    obtain ⟨g1, g2, g3, g4⟩ := hX.2.2.2 i hi'
    rw [tak_cons, tot_cons, nth_succ]
    refine ⟨g1, ?_, ?_, fun t ht hmt hf => ?_⟩
    · rw [add_assoc, nth_app2]; exact g2
    · rw [add_assoc, nth_app2, ← add_assoc]; exact g3
    · have hle : leng B ≤ t := (le_self_add.trans le_self_add : leng B ≤ leng B + tot (tak c i) + leng (S.T 0)).trans hmt
      rw [← mns_add hle] at ht hmt hf ⊢
      rw [nth_app2] at hf ⊢
      rw [add_assoc] at ht hmt
      rw [← add_assoc]
      exact g4 (mns t (leng B)) (lt_of_add_lt_add_left ht) (le_of_add_le_add_left hmt) hf

theorem good_hd (hG : GoodSuf S s X c) (hX : X ≠ 0) :
    c ≠ 0 ∧ leng (S.T 0) < hd c ∧ hd c ≤ leng X ∧
    fe (nth X (leng (S.T 0))) = thr ∧ th (nth X (leng (S.T 0))) = s ∧
    ∀ t, leng (S.T 0) ≤ t → t < hd c → fe (nth X t) = thr → th (nth X t) = s := by
  have c0 : c ≠ 0 := fun k => hX (leng_eq_zero.mp (by rw [← hG.2.2.1, k, tot_nil]))
  obtain ⟨g1, g2, g3, g4⟩ := hG.2.2.2 0 (Skl.zero_lt_leng c0)
  simp only [tak_zero, tot_nil, _root_.zero_add, RCA0.add_zero] at g2 g3 g4
  rw [Skl.nth_hd c0] at g1 g4
  have hle : hd c ≤ leng X := by rw [← hG.2.2.1, tot_ne c0]; exact le_self_add
  exact ⟨c0, g1, hle, g2, g3, fun t hmt ht hf => g4 t ht hmt hf⟩

theorem good_drp (hG : GoodSuf S s X c) (hX : X ≠ 0) :
    GoodSuf S (s + hd c) (drp X (hd c)) (tl c) := by
  obtain ⟨c0, -, hle, -, -, -⟩ := good_hd hG hX
  refine ⟨ls_drp hG.1 _, (ls_ne hG.2.1 c0).2, ?_, fun i hi => ?_⟩
  · rw [leng_drp_eq hle, ← hG.2.2.1, tot_ne c0, add_comm, mns_ad]
  · obtain ⟨g1, g2, g3, g4⟩ := hG.2.2.2 (i + 1) ((Skl.succ_lt_leng c0).mpr hi)
    rw [tak_ne c0, tot_cons] at g2 g3 g4
    rw [nth_ne c0] at g1 g4
    refine ⟨g1, ?_, ?_, fun t ht hmt hf => ?_⟩
    · rw [nth_drp, ← add_assoc]; exact g2
    · rw [nth_drp, ← add_assoc, add_assoc s]; exact g3
    · rw [nth_drp] at hf ⊢
      rw [add_assoc s]
      exact g4 (hd c + t) (by rw [add_assoc]; exact add_lt_add_right ht _) (by rw [add_assoc]; exact add_le_add_right hmt _) hf

/-- **No-shift lemma**: a nonempty `GoodSuf` cannot also be a `GoodSuf` shifted by `0 < δ ≤ m₀`. -/
theorem no_shift : ∀ n X s c X' c' δ,
    leng X = n → X ≠ 0 → GoodSuf S s X c → GoodSuf S (s + δ) X' c' →
    0 < δ → δ ≤ leng (S.T 0) → X' = drp X δ → False := by
  refine strong7 (by rdd [fn_leng.app1, (sig_good S).ap3, fn_drp.app2]) fun n ih X s c X' c' δ hn hX hG hG' hδ0 hδm hE => ?_
  obtain ⟨c0, hb0, hble, -, -, hBall⟩ := good_hd hG hX
  have hδlt : δ < leng X := (hδm.trans_lt hb0).trans_le hble
  have hX'0 : X' ≠ 0 := by
    intro k
    have e := leng_drp X δ hδlt.le
    rw [← hE, k, leng_nil, _root_.zero_add] at e
    exact hδlt.ne e
  have hX'lt : leng X' < n := by
    rw [← hn, hE, leng_drp_eq hδlt.le]
    have e := mns_add hδlt.le
    conv_rhs => rw [← e]
    exact lt_add_of_pos_left (mns (leng X) δ) hδ0
  obtain ⟨-, -, -, hfe', hth', -⟩ := good_hd hG' hX'0
  rw [hE, nth_drp] at hfe' hth'
  rcases lt_or_ge (δ + leng (S.T 0)) (hd c) with hlt | hge
  · have hEq := hBall (δ + leng (S.T 0)) le_add_self hlt hfe'
    rw [hEq] at hth'
    exact hδ0.ne' (add_left_cancel (a := s) (by rw [RCA0.add_zero]; exact hth'.symm))
  · let δ₁ := mns (hd c) δ
    have hδb : δ < hd c := hδm.trans_lt hb0
    have hδ1pos : 0 < δ₁ := pos_iff_ne_zero.mpr fun z => by
      have hma := mns_add hδb.le; rw [show mns (hd c) δ = δ₁ from rfl, z, RCA0.add_zero] at hma; exact hδb.ne hma
    have hδ1le : δ₁ ≤ leng (S.T 0) := le_of_add_le_add_left (a := δ) (by rw [mns_add hδb.le]; exact hge)
    have hG1 : GoodSuf S ((s + δ) + δ₁) (drp X (hd c)) (tl c) := by
      rw [add_assoc, mns_add hδb.le]; exact good_drp hG hX
    have hE1 : drp X (hd c) = drp X' δ₁ := by
      rw [hE, drp_drp, mns_add hδb.le]
    exact ih (leng X') hX'lt X' (s + δ) c' (drp X (hd c)) (tl c) δ₁ rfl hX'0 hG' hG1 hδ1pos hδ1le hE1

/-! ### Splitting leading links and building cutpoint lists for `wr` -/

open Classical in
theorem mkC_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N,
    Fn (fun v : Fin 4 → 𝔐.N => A (v 0) (v 1) (v 2) (v 3)) ∧
    ∀ c xs w cX, A c xs w cX =
      if w = 0 then pair 0 cX
      else
        if hd w < fst (snd c) then
          pair 0 (cons (leng (pce c xs (hd w)) + fst (A c (snc xs (leng (pce c xs (hd w)))) (tl w) cX))
            (snd (A c (snc xs (leng (pce c xs (hd w)))) (tl w) cX)))
        else
          pair (fst (A c (snc xs (leng (pce c xs (hd w)))) (tl w) cX) + 1)
            (snd (A c (snc xs (leng (pce c xs (hd w)))) (tl w) cX)) := by
  obtain ⟨F, hF, e⟩ := rec_call (𝔐 := 𝔐)
    (μ := fun x => fst (snd (snd x)))
    (s := fun x => pair (fst x) (pair (snc (fst (snd x)) (leng (pce (fst x) (fst (snd x)) (hd (fst (snd (snd x))))))) (pair (tl (fst (snd (snd x)))) (snd (snd (snd x))))))
    (h := fun x y =>
      if fst (snd (snd x)) = 0 then pair 0 (snd (snd (snd x)))
      else
        if hd (fst (snd (snd x))) < fst (snd (fst x)) then
          pair 0 (cons (leng (pce (fst x) (fst (snd x)) (hd (fst (snd (snd x))))) + fst y) (snd y))
        else pair (fst y + 1) (snd y))
    (by rdd)
    (by tdd [fn_snc.app2, fn_leng.app1, fn_pce.app3])
    (by tdd [fn_leng.app1, fn_pce.app3])
  refine ⟨fun c xs w cX => F (pair c (pair xs (pair w cX))), by rdd [hF.app1], fun c xs w cX => ?_⟩
  obtain ⟨y, h, val⟩ := e (pair c (pair xs (pair w cX)))
  simp only [fst_pair, snd_pair] at h val
  beta_reduce
  rw [h]; split_ifs with h0
  · rfl
  · rw [val (tl_lt h0)]
  · rw [val (tl_lt h0)]

/-- `(r, c) = mkC D xs w cX`: `r` is the number of leading links of `w`,
and `c` is the cutpoint-length list for the remainder of `wr D xs w ++ X`. -/
noncomputable def mkC (c xs w cX : 𝔐.N) : 𝔐.N := mkC_ex.choose c xs w cX
theorem fn_mkC : Fn fun v : Fin 4 → 𝔐.N => mkC (v 0) (v 1) (v 2) (v 3) := mkC_ex.choose_spec.1

theorem mkC_nil (c xs cX : 𝔐.N) : mkC c xs 0 cX = pair 0 cX := by
  rw [mkC, mkC_ex.choose_spec.2, if_pos rfl]

theorem mkC_ne0 (h : w ≠ 0) (c xs cX : 𝔐.N) :
    mkC c xs w cX =
      if hd w < fst (snd c) then
        pair 0 (cons (leng (pce c xs (hd w)) + fst (mkC c (snc xs (leng (pce c xs (hd w)))) (tl w) cX))
          (snd (mkC c (snc xs (leng (pce c xs (hd w)))) (tl w) cX)))
      else
        pair (fst (mkC c (snc xs (leng (pce c xs (hd w)))) (tl w) cX) + 1)
          (snd (mkC c (snc xs (leng (pce c xs (hd w)))) (tl w) cX)) := by
  rw [mkC, mkC_ex.choose_spec.2, if_neg h]; rfl

/-- What `wr_split` needs of `L` at slot `o`. -/
def LbProp (S : Base0 𝔐) (L o : 𝔐.N) : Prop :=
  nu 4 ≤ o ∧ Wt L ∧ leng (S.T 0) < leng L ∧
  fe (nth L (leng (S.T 0))) = thr ∧ th (nth L (leng (S.T 0))) = o ∧
  ∀ t, leng (S.T 0) ≤ t → t < leng L → fe (nth L t) = thr → th (nth L t) = o

theorem lbProp_Lb (hP : Wt P) (hQ : Wt Q) (ho : nu 4 ≤ o) (k : 𝔐.N) : LbProp S (Lb S k P Q o) o :=
  ⟨ho, (gt_Lb hP hQ ho k).1, m0_lt_leng_Lb k P Q o, Lb_anchor_fe k P Q o, Lb_anchor_th k P Q o, Lb_after_m0 ho k P Q⟩

theorem wr_split (hL : LbProp S L o) (hK : Bat.Ks d K) :
    ∀ w xs X cX, GoodSuf S (o + tot xs + leng (wr (dat L o d K) xs w)) X cX →
      let y := mkC (dat L o d K) xs w cX
      let Z := app (wr (dat L o d K) xs w) X
      fst y ≤ leng Z ∧
      (∀ i, i < fst y → fe (nth Z i) = 0) ∧
      GoodSuf S (o + tot xs + fst y) (drp Z (fst y)) (snd y) := by
  refine strong4 (R := fun w xs X cX =>
      GoodSuf S (o + tot xs + leng (wr (dat L o d K) xs w)) X cX →
      fst (mkC (dat L o d K) xs w cX) ≤ leng (app (wr (dat L o d K) xs w) X) ∧
      (∀ i, i < fst (mkC (dat L o d K) xs w cX) → fe (nth (app (wr (dat L o d K) xs w) X) i) = 0) ∧
      GoodSuf S (o + tot xs + fst (mkC (dat L o d K) xs w cX)) (drp (app (wr (dat L o d K) xs w) X) (fst (mkC (dat L o d K) xs w cX))) (snd (mkC (dat L o d K) xs w cX)))
    (by unfold fe; tdd [(sig_good S).ap3, fn_tot.app1, fn_leng.app1, fn_wr.app3, fn_mkC.app4, fn_app.app2, fn_nth.app2, fn_drp.app2])
    fun w ih xs X cX hG => ?_
  have ho : nu 4 ≤ o := hL.1
  have o1 : thr < o := thr_lt4.trans_le ho
  have o0 : 0 < o := thr_pos.trans o1
  by_cases w0 : w = 0
  · subst w0
    rw [wr_nil, leng_nil, RCA0.add_zero] at hG
    rw [mkC_nil, wr_nil, app_nil, fst_pair, snd_pair, drp_zero, RCA0.add_zero]
    exact ⟨_root_.zero_le, fun _ h => absurd h (not_lt_zero _), hG⟩
  rw [mkC_ne0 w0, wr_ne0 w0, app_as]
  rw [wr_ne0 w0, Skl.leng_app] at hG
  have hfd : fst (snd (dat L o d K)) = d := by rw [dat, snd_pair, fst_pair]
  rw [hfd]
  have hG' : GoodSuf S (o + tot (snc xs (leng (pce (dat L o d K) xs (hd w)))) + leng (wr (dat L o d K) (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w))) X cX := by
    rw [show o + tot (snc xs (leng (pce (dat L o d K) xs (hd w)))) + leng (wr (dat L o d K) (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w)) =
        o + tot xs + (leng (pce (dat L o d K) xs (hd w)) + leng (wr (dat L o d K) (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w))) by rw [tot_snc]; ring]
    exact hG
  obtain ⟨rle, rfe, rG⟩ := ih _ (tl_lt w0) _ _ _ hG'
  set y' := mkC (dat L o d K) (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w) cX
  set Z' := app (wr (dat L o d K) (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w)) X
  have hLsZ' : Ls Z' := ls_app (Bat.wt_wr hL.2.1 hK _ _).1 hG.1
  split_ifs with hkd
  · simp only [fst_pair, snd_pair, drp_zero, RCA0.add_zero]
    refine ⟨_root_.zero_le, fun _ h => absurd h (not_lt_zero _), ?_⟩
    set P := pce (dat L o d K) xs (hd w)
    have hP_eq : P = app (tup o (tot xs) L) (tup o (tot xs) (trel (mns o (nu 3)) (mns o (nu 4) + leng L) (nth K (hd w)))) := by
      show pce (dat L o d K) xs (hd w) = _
      rw [pce_kid hkd, dbl, tup, tup, tup, act_app]
    have hLsP : Ls P := (Bat.wt_pce hL.2.1 hK xs (hd w)).1
    set B := app P (tak Z' (fst y'))
    have hZeq : app P Z' = app B (drp Z' (fst y')) := by
      rw [app_as, tak_drp hLsZ']
    have hlenB : leng B = leng P + fst y' := by
      rw [Skl.leng_app, leng_tak_eq hLsZ' rle]
    have hlenP : leng P = leng L + leng (nth K (hd w)) := by
      rw [hP_eq, Skl.leng_app, tup, tup, trel, leng_act, leng_act, leng_act]
    have hm0L : leng (S.T 0) < leng L := hL.2.2.1
    have hm0P : leng (S.T 0) < leng P := hm0L.trans_le (by rw [hlenP]; exact le_self_add)
    have hm0B : leng (S.T 0) < leng B := hm0P.trans_le (by rw [hlenB]; exact le_self_add)
    have hLm0 : leng (S.T 0) < leng (tup o (tot xs) L) := by rw [tup, leng_act]; exact hm0L
    have hBfe : fe (nth B (leng (S.T 0))) = thr := by
      rw [nth_app1 hm0P, hP_eq, nth_app1 hLm0, tup, nth_act, fe_rrow (up_zero o0 _), up_low o1, hL.2.2.2.1]
    have hBth : th (nth B (leng (S.T 0))) = o + tot xs := by
      rw [nth_app1 hm0P, hP_eq, nth_app1 hLm0, tup, nth_act, th_rrow (up_zero o0 _), hL.2.2.2.2.1, up_ge le_rfl]
    have hBall : ∀ t, leng (S.T 0) ≤ t → t < leng B → fe (nth B t) = thr → th (nth B t) = o + tot xs := by
      intro t hmt ht hf
      rcases lt_app ht with qt | ⟨u, qu, rfl⟩
      · rw [nth_app1 qt] at hf ⊢
        rw [hP_eq] at qt hf ⊢
        rcases lt_app qt with q1 | ⟨v, q1, rfl⟩
        · rw [nth_app1 q1] at hf ⊢
          rw [tup, leng_act] at q1
          rw [tup, nth_act, fe_rrow (up_zero o0 _), up_low o1] at hf
          rw [tup, nth_act, th_rrow (up_zero o0 _), hL.2.2.2.2.2 t hmt q1 hf, up_ge le_rfl]
        · rw [nth_app2, tup, nth_act, fe_rrow (up_zero o0 _), up_low o1, trel, nth_act, fe_rrow (rel_zero _ _)] at hf
          have d0 : mns o (nu 4) + leng L ≠ 0 := fun z =>
            (pos_iff_ne_zero.mpr S.ne).ne' (le_antisymm (hm0L.le.trans (le_add_self.trans z.le)) _root_.zero_le)
          exact absurd hf (rel_thr (nu_pos4 ho).2.2.1 d0 _)
      · rw [nth_app2] at hf
        rw [leng_tak_eq hLsZ' rle] at qu
        have hnth : nth (tak Z' (fst y')) u = nth Z' u := by
          conv_rhs => rw [← tak_drp hLsZ' (fst y'), nth_app1 (by rw [leng_tak_eq hLsZ' rle]; exact qu)]
        rw [hnth, rfe u qu] at hf
        exact absurd hf.symm thr_ne
    rw [hZeq, ← hlenB]
    have rG' : GoodSuf S (o + tot xs + leng B) (drp Z' (fst y')) (snd y') := by
      rw [show o + tot xs + leng B = o + tot (snc xs (leng P)) + fst y' by rw [hlenB, tot_snc]; ring]
      exact rG
    exact good_app (ls_app hLsP (ls_tak hLsZ' _)) hm0B hBfe hBth hBall rG'
  · have hge : d ≤ hd w := not_lt.mp hkd
    simp only [fst_pair, snd_pair]
    have hP : pce (dat L o d K) xs (hd w) = cons (nod (o + tot (tak xs (mns (hd w) d))) (o + tot xs)) 0 := pce_link hge L o K xs
    have hlenP : leng (pce (dat L o d K) xs (hd w)) = 1 := by rw [hP, leng_cons, leng_nil, _root_.zero_add]
    rw [hP, app_cons, app_nil]
    refine ⟨?_, ?_, ?_⟩
    · rw [leng_cons]; exact add_le_add_left rle 1
    · intro i hi
      rcases zero_or_succ i with rfl | ⟨i, rfl⟩
      · rw [nth_zero, nod, fe_row]
      · rw [nth_succ]; exact rfe i (lt_of_add_lt_add_right hi)
    · rw [drp_cons]
      have htot : tot (snc xs (leng (pce (dat L o d K) xs (hd w)))) = tot xs + 1 := by rw [tot_snc, hlenP]
      have hs : o + tot xs + (fst y' + 1) = o + tot (snc xs (leng (pce (dat L o d K) xs (hd w)))) + fst y' := by
        rw [htot]; ring
      rw [hs]; exact rG

/-! ### `lev`, `bas0`, `snd_eq0`, `piece_eq` -/

theorem lev (hP : Bat.Fr P) (Q P' Q' j j' : 𝔐.N) (h : k < k')
    (e : fe (nth (Lb S k P Q j) (tbl S k + nu 4)) = 0 ↔ fe (nth (Lb S k' P' Q' j') (tbl S k + nu 4)) = 0) : False := by
  have a := (Lb_fst (S := S) (pos_of hP.2.2) k Q j).mpr hP.first
  rw [RCA0.add_zero, e, Lb_low h] at a
  exact thr_ne a

theorem big (hP : Bat.Fr P) {k Q j m : 𝔐.N} (h : m ≤ tbl S k) : m + nu 4 < leng (Lb S k P Q j) := by
  rw [leng_Lb]; exact add_lt_add_of_le_of_lt h (lt_add_of_pos_right _ ((pos_of hP.2.2).trans_le le_self_add))

/-- Replacement for `bas` without `S.fst`: at index `tbl S k + 4 + leng P`,
`tup o W (Lb S k P Q o)` has 4th entry `k' = (o + W) + tbl S k`, whereas
`Lb S k P' Q' (o + W)` (with `leng P < leng P'`) has 4th entry `≠ k'`. -/
theorem bas0 (hQ : Bat.Fr Q) (ho : nu 4 ≤ o) (h : leng P < leng P') (W Q' : 𝔐.N)
    (e : nth (Lb S k P' Q' (o + W)) (tbl S k + (nu 4 + leng P)) =
         rrow (pair 1 (pair o W)) (nth (Lb S k P Q o) (tbl S k + (nu 4 + leng P)))) : False := by
  have o0 : 0 < o := (nu_lt (i := 0) (j := 4) (by decide)).trans_le ho
  set k₁ := o + tbl S k
  set k' := (o + W) + tbl S k
  have hk₁ : nu 4 ≤ k₁ := ho.trans le_self_add
  have hk' : nu 4 ≤ k' := (ho.trans le_self_add).trans le_self_add
  have hL : ff (nth (Lb S k P' Q' (o + W)) (tbl S k + (nu 4 + leng P))) ≠ k' := by
    rw [Lb, ← leng_Tb k (o + W), nth_app2, dbl, nth_app1 (by rw [leng_Bl]; exact add_lt_add_right h _),
        Bl, nth_li4, trel, nth_act, ff_rrow (rel_zero _ _), leng_Tb]
    exact rel_ne_self_hi hk' _
  have hQ0 : ff (nth Q 0) = thr := by
    have hfac := hQ.2.1
    rw [show (nu 5 : 𝔐.N) = nu 4 + 1 from rfl, tak_ne hQ.ne] at hfac
    rw [Skl.nth_hd hQ.ne, ← hd_cons (hd Q) (tak (tl Q) (nu 4)), hfac, fac, li, hd_cons, ff_row, thr_nu]
  have hR : ff (rrow (pair 1 (pair o W)) (nth (Lb S k P Q o) (tbl S k + (nu 4 + leng P)))) = k' := by
    rw [ff_rrow (up_zero o0 _)]
    have hidx : tbl S k + (nu 4 + leng P) = leng (Tb S k o) + (leng (Bl P o (o + leng (Tb S k o))) + 0) := by
      rw [leng_Tb, leng_Bl, RCA0.add_zero]
    rw [hidx, Lb, nth_app2, dbl, nth_app2, trel, nth_act, ff_rrow (rel_zero _ _), hQ0, leng_Tb]
    rw [eact_rel, if_neg (lt_irrefl _), if_pos rfl]
    have hmin : min (mns k₁ (nu 3)) (mns k₁ (nu 4) + leng (Bl P o k₁)) = mns k₁ (nu 3) := by
      refine min_eq_left ?_
      rw [leng_Bl]
      have h34 : mns k₁ (nu 3) ≤ mns k₁ (nu 4) + nu 4 := by
        have h1 : nu 3 + mns k₁ (nu 3) = k₁ := mns_add ((nu_lt (i := 3) (j := 4) (by decide)).le.trans hk₁)
        have h2 : nu 4 + mns k₁ (nu 4) = k₁ := mns_add hk₁
        have h3 : nu 3 + mns k₁ (nu 3) ≤ nu 3 + (mns k₁ (nu 4) + nu 4) := by
          rw [h1, show nu 3 + (mns k₁ (nu 4) + nu 4) = (nu 4 + mns k₁ (nu 4)) + nu 3 by ring, h2]
          exact le_self_add
        exact le_of_add_le_add_left h3
      exact h34.trans (add_le_add_right le_self_add _)
    rw [hmin, thr_nu, mns_add ((nu_lt (i := 3) (j := 4) (by decide)).le.trans hk₁)]
    rw [up_ge (le_self_add : o ≤ o + tbl S k)]
    show (o + tbl S k) + W = (o + W) + tbl S k
    ring
  exact hL (by rw [e, hR])

theorem snd_lt0 (hc : c ≠ 0) (hd : d ≠ 0) (_hQ : Wt Q) (_hQ' : Wt Q')
    (h : app (trel c d Q) X = app (trel c d Q') X')
    (hX : GoodSuf S s X cX) (hX' : GoodSuf S (s + mns (leng Q') (leng Q)) X' cX') :
    ¬ leng Q < leng Q' := fun q => by
  set δ := mns (leng Q') (leng Q)
  have hδ0 : 0 < δ := pos_iff_ne_zero.mpr fun z => by
    have hma := mns_add q.le; rw [show mns (leng Q') (leng Q) = δ from rfl, z, RCA0.add_zero] at hma; exact q.ne hma
  have hlenQ : leng (trel c d Q) = leng Q := by rw [trel, leng_act]
  have hlenQ' : leng (trel c d Q') = leng Q' := by rw [trel, leng_act]
  have hXeq : X = app (drp (trel c d Q') (leng Q)) X' := by
    have e := congrArg (drp · (leng (trel c d Q))) h
    rw [drp_leng, hlenQ, drp_app_le (by rw [hlenQ']; exact q.le)] at e
    exact e
  have hX0 : X ≠ 0 := by
    intro k
    have e := leng_app_eq h
    rw [hlenQ, hlenQ', k, leng_nil, RCA0.add_zero] at e
    exact (q.trans_le le_self_add).ne e
  rcases lt_or_ge (leng (S.T 0)) δ with hlt | hle
  · obtain ⟨-, -, -, hfe, -, -⟩ := good_hd hX hX0
    have hidx : leng (S.T 0) < leng (drp (trel c d Q') (leng Q)) := by
      rw [leng_drp_eq (by rw [hlenQ']; exact q.le), hlenQ']; exact hlt
    rw [hXeq, nth_app1 hidx, nth_drp, trel, nth_act, fe_rrow (rel_zero _ _)] at hfe
    exact rel_thr hc hd _ hfe
  · have hdrp : X' = drp X δ := by
      rw [hXeq]
      have hl : leng (drp (trel c d Q') (leng Q)) = δ := by
        rw [leng_drp_eq (by rw [hlenQ']; exact q.le), hlenQ']
      rw [← hl, drp_leng]
    exact no_shift (leng X) X s cX X' cX' δ rfl hX0 hX hX' hδ0 hle hdrp

theorem snd_eq0 (hc : c ≠ 0) (hd : d ≠ 0) (wQ : Wt Q) (wQ' : Wt Q')
    (h : app (trel c d Q) X = app (trel c d Q') X')
    (hX : GoodSuf S (s + leng Q) X cX) (hX' : GoodSuf S (s + leng Q') X' cX') :
    Q = Q' ∧ X = X' := by
  have h1 : ¬ leng Q < leng Q' := fun q =>
    snd_lt0 hc hd wQ wQ' h hX (by rw [add_assoc, mns_add q.le]; exact hX') q
  have h2 : ¬ leng Q' < leng Q := fun q =>
    snd_lt0 hc hd wQ' wQ h.symm hX' (by rw [add_assoc, mns_add q.le]; exact hX) q
  have l : leng Q = leng Q' := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
  obtain ⟨a, b⟩ := app_inj (wt_rel wQ c d).1 (wt_rel wQ' c d).1 (by rw [trel, trel, leng_act, leng_act, l]) h
  exact ⟨rel_inj wQ wQ' a, b⟩

theorem piece_eq (hP : Bat.Fr P) (hQ : Wt Q) (hQ' : Wt Q') (hj : nu 4 ≤ j)
    (hX : GoodSuf S (j + leng (Lb S k P Q j)) X cX)
    (hX' : GoodSuf S (j + leng (Lb S k' P Q' j)) X' cX')
    (h : app (Lb S k P Q j) X = app (Lb S k' P Q' j) X') : k = k' ∧ Q = Q' ∧ X = X' := by
  have kk : k = k' := by
    rcases lt_trichotomy k k' with q | q | q
    · exact (lev hP Q P Q' j j q (by rw [← nth_app1 (big hP le_rfl) X, h, nth_app1 (big hP (tbl_mono q.le))])).elim
    · exact q
    · exact (lev hP Q' P Q j j q (by rw [← nth_app1 (big hP le_rfl) X', ← h, nth_app1 (big hP (tbl_mono q.le))])).elim
  subst kk
  rw [leng_Lb] at hX hX'
  rw [Lb, Lb, dbl, dbl, app_as, app_as, app_as, app_as] at h
  have d0 {A x : 𝔐.N} : x + leng (Bl P j A) ≠ 0 := fun e => by
    rw [leng_Bl] at e
    exact (nu_ne (𝔐 := 𝔐) (i := 4) (j := 0) (by decide)) (le_antisymm ((le_self_add.trans le_add_self).trans e.le) _root_.zero_le)
  have hX1 : GoodSuf S ((j + tbl S k + nu 4 + leng P) + leng Q) X cX := by
    have : j + (tbl S k + (nu 4 + (leng P + leng Q))) = (j + tbl S k + nu 4 + leng P) + leng Q := by ring
    rwa [← this]
  have hX1' : GoodSuf S ((j + tbl S k + nu 4 + leng P) + leng Q') X' cX' := by
    have : j + (tbl S k + (nu 4 + (leng P + leng Q'))) = (j + tbl S k + nu 4 + leng P) + leng Q' := by ring
    rwa [← this]
  obtain ⟨a, b⟩ := snd_eq0 (nu_pos4 (hj.trans le_self_add)).2.2.1 d0 hQ hQ' (app_cl (app_cl h)) hX1 hX1'
  exact ⟨rfl, a, b⟩

/-! ### Kids and blocks (U.5 without `S.fst`, `cut`, or `nb_all`) -/

/-- Each kid is a tape of rows of length ≥ 5 satisfying `bad_anchor`. -/
def BadAnc (S : Base0 𝔐) (Z : 𝔐.N) : Prop :=
  Wt Z ∧ nu 5 ≤ leng Z ∧
  ∀ n, n < leng Z → n ≠ 0 → Bat.Bad (nth Z n) →
    ∃ t₀, t₀ < leng (S.T 0) + 1 ∧ 0 < t₀ ∧ n + t₀ < leng Z ∧ fe (nth Z (n + t₀)) = thr

theorem badAnc_RR (h : Leg p) (k : 𝔐.N) : BadAnc S (RR S k p) := by
  have f := fr_RR (S := S) p h k
  refine ⟨f.1, f.2.2, fun n hn n0 hb => ?_⟩
  obtain ⟨t₀, h1, h2, h3, h4⟩ := bad_anchor (S := S) h hn n0 hb
  exact ⟨t₀, (lt_succ_le _ _).mpr h2, h1, h3, h4⟩

def Ks0 (S : Base0 𝔐) (d K : 𝔐.N) : Prop := ∀ i, i < d → BadAnc S (nth K i)
theorem Ks0.ks (h : Ks0 S d K) : Bat.Ks d K := fun i hi => (h i hi).1

theorem kid_lt0 (hA : BadAnc S A) (hA' : BadAnc S A') (ho : nu 4 ≤ o) (hl : leng (S.T 0) < l)
    (hE : app (tup o W (trel (mns o (nu 3)) (mns o (nu 4) + l) A)) R =
          app (tup o W (trel (mns o (nu 3)) (mns o (nu 4) + l) A')) R')
    (_hLsR : Ls R)
    (hrle : r ≤ leng R) (hrfe : ∀ i, i < r → fe (nth R i) = 0)
    (hGR : GoodSuf S (sR + r) (drp R r) cR)
    (hlnk : r = 0 ∨ ∃ s, s ≤ W ∧ ff (nth R 0) = o + s)
    (_hrle' : r' ≤ leng R') (hrfe' : ∀ i, i < r' → fe (nth R' i) = 0)
    (hGR' : GoodSuf S (sR + mns (leng A') (leng A) + r') (drp R' r') cR') :
    ¬ leng A < leng A' := fun q => by
  have o1 : thr < o := thr_lt4.trans_le ho
  have o0 : 0 < o := thr_pos.trans o1
  have hl0 : l ≠ 0 := ((pos_iff_ne_zero.mpr S.ne).trans hl).ne'
  have d0 : mns o (nu 4) + l ≠ 0 := fun e => hl0 (le_antisymm (le_add_self.trans e.le) _root_.zero_le)
  set c₁ := mns o (nu 3)
  set d₁ := mns o (nu 4) + l
  set δ := mns (leng A') (leng A)
  have hδ0 : 0 < δ := pos_iff_ne_zero.mpr fun z => by
    have hma := mns_add q.le; rw [show mns (leng A') (leng A) = δ from rfl, z, RCA0.add_zero] at hma; exact q.ne hma
  have hlenA : leng (tup o W (trel c₁ d₁ A)) = leng A := by rw [tup, trel, leng_act, leng_act]
  have hlenA' : leng (tup o W (trel c₁ d₁ A')) = leng A' := by rw [tup, trel, leng_act, leng_act]
  have hReq : R = app (drp (tup o W (trel c₁ d₁ A')) (leng A)) R' := by
    have e := congrArg (drp · (leng (tup o W (trel c₁ d₁ A)))) hE
    rw [drp_leng, hlenA, drp_app_le (by rw [hlenA']; exact q.le)] at e
    exact e
  have hlenD : leng (drp (tup o W (trel c₁ d₁ A')) (leng A)) = δ := by
    rw [leng_drp_eq (by rw [hlenA']; exact q.le), hlenA']
  have hR_at : ∀ i, i < δ → nth R i = rrow (pair 1 (pair o W)) (rrow (pair 0 (pair c₁ d₁)) (nth A' (leng A + i))) := by
    intro i hi
    rw [hReq, nth_app1 (by rwa [hlenD]), nth_drp, tup, nth_act, trel, nth_act]
  have hrlt : r < δ := by
    rcases hlnk with rfl | ⟨s, hs, hff0⟩
    · exact hδ0
    · by_cases r0 : r = 0
      · rw [r0]; exact hδ0
      have rpos : 0 < r := pos_iff_ne_zero.mpr r0
      have hfe0 : fe (nth R 0) = 0 := hrfe 0 rpos
      have hR0 := hR_at 0 hδ0
      rw [RCA0.add_zero] at hR0
      rw [hR0, fe_rrow (up_zero o0 _), up_low o0, fe_rrow (rel_zero _ _), rel_eq0] at hfe0
      rw [hR0, ff_rrow (up_zero o0 _), ff_rrow (rel_zero _ _)] at hff0
      have hBad : Bat.Bad (nth A' (leng A)) := by
        refine ⟨hfe0, ?_⟩
        generalize ff (nth A' (leng A)) = x at hff0
        rcases lt_trichotomy x thr with c | c | c
        · rw [eact_rel, if_pos c, eact_up, if_pos (c.trans o1)] at hff0
          exact absurd (hff0 ▸ le_self_add : o ≤ x) (c.trans o1).not_ge
        · exact c
        · have : o + l ≤ x + (mns o (nu 4) + l) := by
            have h4 : nu 4 ≤ x := by rw [show (nu 4 : 𝔐.N) = nu 3 + 1 from rfl, ← thr_nu]; exact (succ_le _ _).mpr c
            conv_lhs => rw [← mns_add ho]
            rw [add_assoc]; exact add_le_add_left h4 _
          have big : o < x + (mns o (nu 4) + l) := (lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hl0)).trans_le this
          rw [eact_rel, if_neg c.not_gt, if_neg c.ne', eact_up, if_neg big.not_gt] at hff0
          exact absurd hff0 (add_lt_add_of_lt_of_le big hs).ne'
      obtain ⟨t₀, ht1, ht2, ht3, ht4⟩ := hA'.2.2 (leng A) q (pos_of hA.2.1).ne' hBad
      have htδ : t₀ < δ := lt_of_add_lt_add_left (a := leng A) (by rw [mns_add q.le]; exact ht3)
      have hle_rt : r ≤ t₀ := not_lt.mp fun htr => by
        have hf0 := hrfe t₀ htr
        rw [hR_at t₀ htδ, fe_rrow (up_zero o0 _), up_low o0, fe_rrow (rel_zero _ _), rel_eq0, ht4] at hf0
        exact thr_ne hf0
      exact hle_rt.trans_lt htδ
  set δ₁ := mns δ r
  have hδ1pos : 0 < δ₁ := pos_iff_ne_zero.mpr fun z => by
    have hma := mns_add hrlt.le; rw [show mns δ r = δ₁ from rfl, z, RCA0.add_zero] at hma; exact hrlt.ne hma
  set Y := drp R r
  have hY0 : Y ≠ 0 := by
    intro k
    have hRlen : leng R = δ + leng R' := by rw [hReq, Skl.leng_app, hlenD]
    have e := leng_drp R r (hrlt.le.trans (by rw [hRlen]; exact le_self_add))
    rw [show drp R r = Y from rfl, k, leng_nil, _root_.zero_add, hRlen] at e
    exact (hrlt.trans_le le_self_add).ne e
  have hYdrp : drp Y δ₁ = R' := by
    rw [drp_drp, mns_add hrlt.le, hReq, ← hlenD, drp_leng]
  obtain ⟨-, -, -, hYfe, -, -⟩ := good_hd hGR hY0
  rcases lt_or_ge (leng (S.T 0)) δ₁ with hlt | hle
  · have hrm : r + leng (S.T 0) < δ := by rw [← mns_add hrlt.le]; exact add_lt_add_right hlt r
    rw [nth_drp, hR_at (r + leng (S.T 0)) hrm, fe_rrow (up_zero o0 _), up_low o1, fe_rrow (rel_zero _ _)] at hYfe
    exact rel_thr (nu_pos4 ho).2.2.1 d0 _ hYfe
  · rcases lt_or_ge (leng (S.T 0)) (δ₁ + r') with hlt' | hle'
    · set u := mns (leng (S.T 0)) δ₁
      have hu : u < r' := lt_of_add_lt_add_left (a := δ₁) (by rw [mns_add hle]; exact hlt')
      rw [← mns_add hle, ← nth_drp, hYdrp, hrfe' u hu] at hYfe
      exact thr_ne hYfe.symm
    · set δ₂ := δ₁ + r'
      have hδ2pos : 0 < δ₂ := hδ1pos.trans_le le_self_add
      have hGR'' : GoodSuf S ((sR + r) + δ₂) (drp R' r') cR' := by
        have hs : (sR + r) + δ₂ = sR + δ + r' := by
          show (sR + r) + (δ₁ + r') = sR + δ + r'
          rw [← add_assoc, add_assoc sR, mns_add hrlt.le]
        rw [hs]; exact hGR'
      have hE2 : drp R' r' = drp Y δ₂ := by
        show drp R' r' = drp Y (δ₁ + r')
        rw [← drp_drp, hYdrp]
      exact no_shift (leng Y) Y (sR + r) cR (drp R' r') cR' δ₂ rfl hY0 hGR hGR'' hδ2pos hle' hE2

/-- Agreement of two words on one tape, recording exact row equality when `leng w' < leng w`. -/
def Agr (L o d d' K K' xs w w' X X' : 𝔐.N) : Prop :=
  (∀ r, r < leng w → r < leng w' → Lr d d' K K' (nth w r) (nth w' r)) ∧
  (leng w ≤ leng w' → leng X' ≤ leng X) ∧
  (leng w' < leng w →
    leng L ≤ leng X' ∧
    ∀ n, n < leng L →
      nth X' n = rrow (pair 1 (pair o (tot xs + leng (wr (dat L o d' K') xs w')))) (nth L n))

/-- **U.5** without `S.fst`, `cut`, or `nb_all`. -/
theorem blocks (hL : LbProp S L o) (hK : Ks0 S d K) (hK' : Ks0 S d' K') :
    ∀ w xs w' X cX X' cX',
      Skl.Scp (d + leng xs) w → Skl.Scp (d' + leng xs) w' →
      GoodSuf S (o + tot xs + leng (wr (dat L o d K) xs w)) X cX →
      GoodSuf S (o + tot xs + leng (wr (dat L o d' K') xs w')) X' cX' →
      Pos xs →
      app (wr (dat L o d K) xs w) X = app (wr (dat L o d' K') xs w') X' →
      Agr L o d d' K K' xs w w' X X' := by
  refine strong7 (by unfold Agr; rdd [Skl.sig_scp.ap2, (sig_good S).ap3, sig_pos.ap1, fn_app.app2, fn_wr.app3, fn_leng.app1, (sig_lr2 d d' K K').ap2, fn_nth.app2, fn_tot.app1, fn_rrow.app2])
    fun w ih xs w' X cX X' cX' hw hw' hX hX' hx e => ?_
  have ho : nu 4 ≤ o := hL.1
  have o1 : thr < o := thr_lt4.trans_le ho
  have o0 : 0 < o := thr_pos.trans o1
  have hLne : L ≠ 0 := fun k => by have := hL.2.2.1; rw [k, leng_nil] at this; exact not_lt_zero _ this
  have pce_ne0 : ∀ (d₀ K₀ xs₀ i₀ : 𝔐.N), leng (pce (dat L o d₀ K₀) xs₀ i₀) ≠ 0 := fun d₀ K₀ xs₀ i₀ => by
    rcases lt_or_ge i₀ d₀ with h | h
    · rw [leng_kid h]; exact fun z => hLne (leng_eq_zero.mp (le_antisymm (le_self_add.trans z.le) _root_.zero_le))
    · rw [leng_link h]; exact one_ne
  have no {l : 𝔐.N} (h : l < 0) : False := not_lt_zero _ h
  by_cases w0 : w = 0
  · subst w0
    rw [wr_nil, app_nil] at e
    unfold Agr; rw [leng_nil]
    exact ⟨fun r h => (no h).elim, fun _ => by rw [e, Skl.leng_app]; exact le_add_self, fun h => (no h).elim⟩
  by_cases w0' : w' = 0
  · subst w0'
    rw [wr_nil, leng_nil, RCA0.add_zero] at hX'
    rw [wr_nil, app_nil] at e
    unfold Agr; rw [leng_nil, wr_nil, leng_nil, RCA0.add_zero]
    refine ⟨fun r _ h => (no h).elim, fun h => absurd (leng_eq_zero.mp (le_antisymm h _root_.zero_le)) w0, fun _ => ?_⟩
    rcases lt_or_ge (hd w) d with h | h
    · rw [wr_ne0 w0, app_as, kid_rows h] at e
      refine ⟨by rw [← e, Skl.leng_app, tup, leng_act]; exact le_self_add, fun n hn => ?_⟩
      rw [← e, nth_app1 (by rw [tup, leng_act]; exact hn), tup, nth_act]
    · -- `w` starts with a link, contradicting `GoodSuf S (o + tot xs) X' cX'`
      obtain ⟨rle, rfe, rG⟩ := wr_split hL hK.ks w xs X cX hX
      set y := mkC (dat L o d K) xs w cX
      have hfd : fst (snd (dat L o d K)) = d := by rw [dat, snd_pair, fst_pair]
      have hrpos : 0 < fst y := by
        show 0 < fst (mkC (dat L o d K) xs w cX)
        rw [mkC_ne0 w0, hfd, if_neg h.not_gt, fst_pair]
        exact pos_iff_ne_zero.mpr (succ_ne_zero _)
      rw [e] at rle rfe rG
      have hX'0 : X' ≠ 0 := fun k => by rw [k, leng_nil] at rle; exact hrpos.not_ge rle
      rcases lt_or_ge (leng (S.T 0)) (fst y) with hlt | hle
      · obtain ⟨-, -, -, hfe', -, -⟩ := good_hd hX' hX'0
        rw [rfe _ hlt] at hfe'
        exact absurd hfe'.symm thr_ne
      · exact (no_shift (leng X') X' (o + tot xs) cX' (drp X' (fst y)) (snd y) (fst y) rfl hX'0 hX' rG hrpos hle rfl).elim
  rw [wr_ne0 w0, wr_ne0 w0', app_as, app_as] at e
  have key : Lr d d' K K' (hd w) (hd w') ∧ pce (dat L o d K) xs (hd w) = pce (dat L o d' K') xs (hd w') := by
    rcases lt_or_ge (hd w) d with h | h <;> rcases lt_or_ge (hd w') d' with h' | h'
    · rw [kid_rows h, kid_rows h'] at e
      have e := app_cl e
      set xs1 := snc xs (leng (pce (dat L o d K) xs (hd w)))
      set xs1' := snc xs (leng (pce (dat L o d' K') xs (hd w')))
      set R := app (wr (dat L o d K) xs1 (tl w)) X
      set R' := app (wr (dat L o d' K') xs1' (tl w')) X'
      have hX1 : GoodSuf S (o + tot xs1 + leng (wr (dat L o d K) xs1 (tl w))) X cX := by
        rw [wr_ne0 w0, Skl.leng_app] at hX
        rw [show o + tot xs1 + leng (wr (dat L o d K) xs1 (tl w)) = o + tot xs + (leng (pce (dat L o d K) xs (hd w)) + leng (wr (dat L o d K) xs1 (tl w))) by rw [tot_snc]; ring]
        exact hX
      have hX1' : GoodSuf S (o + tot xs1' + leng (wr (dat L o d' K') xs1' (tl w'))) X' cX' := by
        rw [wr_ne0 w0', Skl.leng_app] at hX'
        rw [show o + tot xs1' + leng (wr (dat L o d' K') xs1' (tl w')) = o + tot xs + (leng (pce (dat L o d' K') xs (hd w')) + leng (wr (dat L o d' K') xs1' (tl w'))) by rw [tot_snc]; ring]
        exact hX'
      obtain ⟨rle, rfe, rG⟩ := wr_split hL hK.ks (tl w) xs1 X cX hX1
      obtain ⟨rle', rfe', rG'⟩ := wr_split hL hK'.ks (tl w') xs1' X' cX' hX1'
      set y := mkC (dat L o d K) xs1 (tl w) cX
      set y' := mkC (dat L o d' K') xs1' (tl w') cX'
      have hLsR : Ls R := ls_app (Bat.wt_wr hL.2.1 hK.ks _ _).1 hX.1
      have hLsR' : Ls R' := ls_app (Bat.wt_wr hL.2.1 hK'.ks _ _).1 hX'.1
      have hfd : fst (snd (dat L o d K)) = d := by rw [dat, snd_pair, fst_pair]
      have hfd' : fst (snd (dat L o d' K')) = d' := by rw [dat, snd_pair, fst_pair]
      have hlnk : fst y = 0 ∨ ∃ s, s ≤ tot xs ∧ ff (nth R 0) = o + s := by
        by_cases tw0 : tl w = 0
        · left; show fst (mkC _ _ (tl w) _) = 0; rw [tw0, mkC_nil, fst_pair]
        · rcases lt_or_ge (hd (tl w)) d with hk1 | hk1
          · left; show fst (mkC _ _ (tl w) _) = 0; rw [mkC_ne0 tw0, hfd, if_pos hk1, fst_pair]
          · right
            have hw1 := scp_tl hw w0 (leng (pce (dat L o d K) xs (hd w)))
            have q := hw1 0 (Skl.zero_lt_leng tw0)
            rw [Skl.nth_hd tw0, RCA0.add_zero, ← mns_add hk1, leng_snc] at q
            refine ⟨tot (tak xs (mns (hd (tl w)) d)), tot_tak_le _ _, ?_⟩
            show ff (nth (app (wr (dat L o d K) xs1 (tl w)) X) 0) = _
            rw [wr_ne0 tw0, app_as, (link_first hk1 L o K xs1 _).2, tak_snc ((lt_succ_le _ _).mp (lt_of_add_lt_add_left q))]
      have hlnk' : fst y' = 0 ∨ ∃ s, s ≤ tot xs ∧ ff (nth R' 0) = o + s := by
        by_cases tw0' : tl w' = 0
        · left; show fst (mkC _ _ (tl w') _) = 0; rw [tw0', mkC_nil, fst_pair]
        · rcases lt_or_ge (hd (tl w')) d' with hk1 | hk1
          · left; show fst (mkC _ _ (tl w') _) = 0; rw [mkC_ne0 tw0', hfd', if_pos hk1, fst_pair]
          · right
            have hw1' := scp_tl hw' w0' (leng (pce (dat L o d' K') xs (hd w')))
            have q := hw1' 0 (Skl.zero_lt_leng tw0')
            rw [Skl.nth_hd tw0', RCA0.add_zero, ← mns_add hk1, leng_snc] at q
            refine ⟨tot (tak xs (mns (hd (tl w')) d')), tot_tak_le _ _, ?_⟩
            show ff (nth (app (wr (dat L o d' K') xs1' (tl w')) X') 0) = _
            rw [wr_ne0 tw0', app_as, (link_first hk1 L o K' xs1' _).2, tak_snc ((lt_succ_le _ _).mp (lt_of_add_lt_add_left q))]
      have hlen1 : leng (pce (dat L o d K) xs (hd w)) = leng L + leng (nth K (hd w)) := leng_kid h L o K xs
      have hlen1' : leng (pce (dat L o d' K') xs (hd w')) = leng L + leng (nth K' (hd w')) := leng_kid h' L o K' xs
      have hs1 : o + tot xs1 = o + tot xs + leng L + leng (nth K (hd w)) := by rw [tot_snc, hlen1]; ring
      have hs1' : o + tot xs1' = o + tot xs + leng L + leng (nth K' (hd w')) := by rw [tot_snc, hlen1']; ring
      have hlt1 : ¬ leng (nth K (hd w)) < leng (nth K' (hd w')) := fun q =>
        kid_lt0 (hK _ h) (hK' _ h') ho hL.2.2.1 e hLsR rle rfe rG hlnk rle' rfe'
          (by have : o + tot xs1 + mns (leng (nth K' (hd w'))) (leng (nth K (hd w))) = o + tot xs1' := by
                rw [hs1, hs1', add_assoc, mns_add q.le]
              rw [this]; exact rG') q
      have hlt2 : ¬ leng (nth K' (hd w')) < leng (nth K (hd w)) := fun q =>
        kid_lt0 (hK' _ h') (hK _ h) ho hL.2.2.1 e.symm hLsR' rle' rfe' rG' hlnk' rle rfe
          (by have : o + tot xs1' + mns (leng (nth K (hd w))) (leng (nth K' (hd w'))) = o + tot xs1 := by
                rw [hs1, hs1', add_assoc, mns_add q.le]
              rw [this]; exact rG) q
      have l : leng (nth K (hd w)) = leng (nth K' (hd w')) := le_antisymm (not_lt.mp hlt2) (not_lt.mp hlt1)
      have a := (hK _ h).1; have a' := (hK' _ h').1
      have hEq := rel_inj a a' (up_inj (wt_rel a _ _) (wt_rel a' _ _) (app_inj (wt_up (wt_rel a _ _) _ _).1 (wt_up (wt_rel a' _ _) _ _).1 (by simp only [tup, trel, leng_act, l]) e).1)
      exact ⟨by unfold Lr; exact .inl ⟨h, h', hEq⟩, by rw [pce_kid h, pce_kid h', hEq]⟩
    · -- kid vs link: `ff` at row 0 of kid is `eact (up o (tot xs)) _ ∉ [o, o + tot xs)`
      have hffL := (link_first h' L o K' xs (app (wr (dat L o d' K') (snc xs (leng (pce (dat L o d' K') xs (hd w')))) (tl w')) X')).2
      have hq' := hw' 0 (Skl.zero_lt_leng w0')
      rw [Skl.nth_hd w0', RCA0.add_zero, ← mns_add h'] at hq'
      have hlt : tot (tak xs (mns (hd w') d')) < tot xs := tot_tak_lt hx (lt_of_add_lt_add_left hq')
      rw [← e, kid_rows h, nth_app1 (by rw [tup, leng_act]; exact Skl.zero_lt_leng hLne), tup, nth_act, ff_rrow (up_zero o0 _)] at hffL
      exact (eact_up_not_between (hffL ▸ le_self_add) (hffL ▸ add_lt_add_right hlt o)).elim
    · -- link vs kid: symmetric
      have hffL := (link_first h L o K xs (app (wr (dat L o d K) (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w)) X)).2
      have hq := hw 0 (Skl.zero_lt_leng w0)
      rw [Skl.nth_hd w0, RCA0.add_zero, ← mns_add h] at hq
      have hlt : tot (tak xs (mns (hd w) d)) < tot xs := tot_tak_lt hx (lt_of_add_lt_add_left hq)
      rw [e, kid_rows h', nth_app1 (by rw [tup, leng_act]; exact Skl.zero_lt_leng hLne), tup, nth_act, ff_rrow (up_zero o0 _)] at hffL
      exact (eact_up_not_between (hffL ▸ le_self_add) (hffL ▸ add_lt_add_right hlt o)).elim
    · -- link vs link
      have a := (link_first h L o K xs (app (wr (dat L o d K) (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w)) X)).2
      rw [e, (link_first h' L o K' xs _).2] at a
      have q := hw 0 (Skl.zero_lt_leng w0)
      have q' := hw' 0 (Skl.zero_lt_leng w0')
      rw [Skl.nth_hd w0, RCA0.add_zero, ← mns_add h] at q
      rw [Skl.nth_hd w0', RCA0.add_zero, ← mns_add h'] at q'
      have := tot_inj hx (lt_of_add_lt_add_left q') (lt_of_add_lt_add_left q) (add_left_cancel a)
      exact ⟨by unfold Lr; exact .inr ⟨h, h', this.symm⟩, by rw [pce_link h, pce_link h', this]⟩
  obtain ⟨k1, k2⟩ := key
  rw [← k2] at e
  have hX1 : GoodSuf S (o + tot (snc xs (leng (pce (dat L o d K) xs (hd w)))) + leng (wr (dat L o d K) (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w))) X cX := by
    rw [wr_ne0 w0, Skl.leng_app] at hX
    rw [show o + tot (snc xs (leng (pce (dat L o d K) xs (hd w)))) + leng (wr (dat L o d K) (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w)) =
        o + tot xs + (leng (pce (dat L o d K) xs (hd w)) + leng (wr (dat L o d K) (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w))) by rw [tot_snc]; ring]
    exact hX
  have hX1' : GoodSuf S (o + tot (snc xs (leng (pce (dat L o d K) xs (hd w)))) + leng (wr (dat L o d' K') (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w'))) X' cX' := by
    rw [wr_ne0 w0', Skl.leng_app, ← k2] at hX'
    rw [show o + tot (snc xs (leng (pce (dat L o d K) xs (hd w)))) + leng (wr (dat L o d' K') (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w')) =
        o + tot xs + (leng (pce (dat L o d K) xs (hd w)) + leng (wr (dat L o d' K') (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w'))) by rw [tot_snc]; ring]
    exact hX'
  obtain ⟨a, b, c⟩ := ih _ (tl_lt w0) _ _ _ _ _ _ (scp_tl hw w0 _) (scp_tl hw' w0' _) hX1 hX1' (pos_snc hx (pce_ne0 _ _ _ _)) (app_cl e)
  unfold Agr
  rw [Skl.leng_ne w0, Skl.leng_ne w0']
  refine ⟨fun r hr hr' => ?_, fun h => b (le_of_add_le_add_right h), fun h => ?_⟩
  · rcases zero_or_succ r with rfl | ⟨r, rfl⟩
    · rwa [Skl.nth_hd w0, Skl.nth_hd w0']
    · rw [nth_ne w0, nth_ne w0']; exact a r (lt_of_add_lt_add_right hr) (lt_of_add_lt_add_right hr')
  · obtain ⟨c1, c2⟩ := c (lt_of_add_lt_add_right h)
    refine ⟨c1, fun n hn => ?_⟩
    have hinv : tot (snc xs (leng (pce (dat L o d K) xs (hd w)))) + leng (wr (dat L o d' K') (snc xs (leng (pce (dat L o d K) xs (hd w)))) (tl w')) =
        tot xs + leng (wr (dat L o d' K') xs w') := by
      rw [wr_ne0 w0', Skl.leng_app, ← k2, tot_snc, add_assoc]
    rw [← hinv]; exact c2 n hn

/-! ### Moves, `no_other`, and `unique_reading` -/

theorem strip (h : Leg p) (k : 𝔐.N) : ∃ k' m, (m = 0 ∨ Mo m) ∧ RR S k p = RR S k' m ∧ cp k p = cp k' m := by
  have : ∃ q, q < p + k + p + 1 ∧ ∃ m, m < p + 1 ∧ ((m = 0 ∨ Mo m) ∧ RR S k p = RR S q m ∧ cp k p = cp q m) := by
    refine strong2 (R := fun p k => Leg p → ∃ q, q < p + k + p + 1 ∧ ∃ m, m < p + 1 ∧ ((m = 0 ∨ Mo m) ∧ RR S k p = RR S q m ∧ cp k p = cp q m))
      (by rdd [sig_leg.ap1, sig_mo.ap1, (fn_RR S).app2, fn_cp.app2]) (fun p ih k h => ?_) p k h
    rcases leg_iff.mp h with rfl | ⟨e, l⟩ | h'
    · exact ⟨k, by rw [_root_.zero_add, RCA0.add_zero]; exact lt_succ_self _, 0, lt_succ_self _, .inl rfl, rfl, rfl⟩
    · have p0 : p ≠ 0 := fun k => by rw [k] at e; exact cons_ne _ _ e.symm
      obtain ⟨q, hq, m, hm, a, b, c⟩ := ih _ (tl_lt p0) (k + 1) l
      have t : tl p + 1 ≤ p := (succ_le _ _).mpr (tl_lt p0)
      refine ⟨q, hq.trans_le ?_, m, hm.trans_le (add_le_add_left (tl_le p) 1), a, ?_, ?_⟩
      · have : tl p + (k + 1) + tl p + 1 = (tl p + 1) + k + (tl p + 1) := by ring
        rw [this]; exact (add_le_add (add_le_add_left t k) t).trans le_self_add
      · conv_lhs => rw [e, RR_rai]; exact b
      · conv_lhs => rw [e, cp_rai]; exact c
    · exact ⟨k, by rw [add_comm p k, add_assoc, add_assoc]; exact lt_add_of_pos_right _ ((lt_succ_self p).trans_le' _root_.zero_le |>.trans_le le_add_self), p, lt_succ_self _, .inr ⟨h, h'.1⟩, rfl, rfl⟩
  obtain ⟨q, -, m, -, h⟩ := this
  exact ⟨q, m, h⟩

noncomputable def P1 (S : Base0 𝔐) (k m : 𝔐.N) : 𝔐.N := RR S k (mp1 m)
noncomputable def P2 (S : Base0 𝔐) (k m : 𝔐.N) : 𝔐.N := RR S k (mp2 m)
noncomputable def Bk (S : Base0 𝔐) (k m : 𝔐.N) : 𝔐.N := blk S k (P1 S k m) (P2 S k m) (mpk m) (mpw m)

theorem mo_rows (h : Mo m) (k : 𝔐.N) : RR S k m = app (P1 S k m) (app (Lb S k (P1 S k m) (P2 S k m) (slo (P1 S k m))) (Bk S k m)) := by
  rw [Bk, P1, P2, ← RR_blk, ← h.2]
theorem mo_fr1 (h : Mo m) (k : 𝔐.N) : Bat.Fr (P1 S k m) := fr_RR _ h.leg.1 k
theorem mo_fr2 (h : Mo m) (k : 𝔐.N) : Bat.Fr (P2 S k m) := fr_RR _ h.leg.2.1 k
theorem mo_ks0 (h : Mo m) (k : 𝔐.N) : Ks0 S (leng (mpk m)) (Rl S k (mpk m)) := fun i hi => by
  rw [nth_Rl _ _ _ hi]; exact badAnc_RR (h.leg.2.2.1 i hi) k

theorem mo_good_bk (h : Mo m) (k : 𝔐.N) (hX : GoodSuf S (slo (RR S k m)) X cX) :
    GoodSuf S (slo (frs S k (P1 S k m) (P2 S k m))) (app (Bk S k m) X)
      (snd (mkC (dat (Lb S k (P1 S k m) (P2 S k m) (slo (frs S k (P1 S k m) (P2 S k m))))
        (slo (frs S k (P1 S k m) (P2 S k m))) (leng (mpk m)) (Rl S k (mpk m))) 0 (mpw m) cX)) := by
  set L := Lb S k (P1 S k m) (P2 S k m) (slo (frs S k (P1 S k m) (P2 S k m)))
  set o := slo (frs S k (P1 S k m) (P2 S k m))
  set D := dat L o (leng (mpk m)) (Rl S k (mpk m))
  have hslo : o + tot (0 : 𝔐.N) + leng (wr D 0 (mpw m)) = slo (RR S k m) := by
    rw [tot_nil, RCA0.add_zero]
    show slo (frs S k (P1 S k m) (P2 S k m)) + leng (Bk S k m) = slo (RR S k m)
    rw [slo, slo, mo_rows h, frs, Skl.leng_app, Skl.leng_app, Skl.leng_app]; ring
  have hX' : GoodSuf S (o + tot (0 : 𝔐.N) + leng (wr D 0 (mpw m))) X cX := by rwa [hslo]
  obtain ⟨-, -, rG⟩ := wr_split (lbProp_Lb (mo_fr1 h k).1 (mo_fr2 h k).1 (slo_ge _) k) (mo_ks0 h k).ks (mpw m) 0 X cX hX'
  have hr0 : fst (mkC D 0 (mpw m) cX) = 0 := by
    by_cases w0 : mpw m = 0
    · rw [w0, mkC_nil, fst_pair]
    · have q := h.leg.2.2.2 0 (Skl.zero_lt_leng w0)
      rw [Skl.nth_hd w0, RCA0.add_zero] at q
      have hfd : fst (snd D) = leng (mpk m) := by
        show fst (snd (dat L o (leng (mpk m)) (Rl S k (mpk m)))) = leng (mpk m)
        rw [dat, snd_pair, fst_pair]
      rw [mkC_ne0 w0, hfd, if_pos q, fst_pair]
  rw [hr0, tot_nil, RCA0.add_zero, RCA0.add_zero, drp_zero] at rG
  exact rG

theorem mo_good_lb (hP : Bat.Fr P) (hQ : Bat.Fr Q) (hX : GoodSuf S (slo P + leng (Lb S k P Q (slo P))) X cX) :
    GoodSuf S (slo P) (app (Lb S k P Q (slo P)) X) (cons (leng (Lb S k P Q (slo P))) cX) :=
  good_app (gt_Lb hP.1 hQ.1 (slo_ge _) k).1.1 (m0_lt_leng_Lb k P Q (slo P)) (Lb_anchor_fe k P Q (slo P))
    (Lb_anchor_th k P Q (slo P)) (Lb_after_m0 (slo_ge _) k P Q) hX

theorem slo_frs_eq (k P Q : 𝔐.N) : slo (frs S k P Q) = slo P + leng (Lb S k P Q (slo P)) := by
  conv_lhs => rw [slo, frs, Skl.leng_app]
  conv_rhs => arg 1; rw [slo]
  ring

theorem move_eq (hm : Mo m) (hn : Mo n)
    (hX : GoodSuf S (slo (RR S k m)) X cX) (hY : GoodSuf S (slo (RR S l n)) Y cY)
    (h : app (RR S k m) X = app (RR S l n) Y) (e : leng (P1 S k m) = leng (P1 S l n)) :
    k = l ∧ P1 S k m = P1 S l n ∧ P2 S k m = P2 S l n ∧
    Agr (Lb S k (P1 S k m) (P2 S k m) (slo (frs S k (P1 S k m) (P2 S k m))))
        (slo (frs S k (P1 S k m) (P2 S k m)))
        (leng (mpk m)) (leng (mpk n)) (Rl S k (mpk m)) (Rl S l (mpk n)) 0 (mpw m) (mpw n) X Y := by
  rw [(mo_rows hm), (mo_rows hn), app_as, app_as, app_as, app_as] at h
  obtain ⟨a, b⟩ := app_inj (mo_fr1 hm k).1.1 (mo_fr1 hn l).1.1 e h
  have hGX := mo_good_bk hm k hX
  rw [slo_frs_eq] at hGX
  have hGY := mo_good_bk hn l hY
  rw [slo_frs_eq, ← a] at hGY
  rw [← a] at b
  obtain ⟨c, c', c''⟩ := piece_eq (mo_fr1 hm k) (mo_fr2 hm k).1 (mo_fr2 hn l).1 (slo_ge _) hGX hGY b
  refine ⟨c, a, c', ?_⟩
  subst c
  have s1 : Skl.Scp (leng (mpk m) + leng (0 : 𝔐.N)) (mpw m) := by rw [leng_nil, RCA0.add_zero]; exact hm.leg.2.2.2
  have s2 : Skl.Scp (leng (mpk n) + leng (0 : 𝔐.N)) (mpw n) := by rw [leng_nil, RCA0.add_zero]; exact hn.leg.2.2.2
  set L := Lb S k (P1 S k m) (P2 S k m) (slo (frs S k (P1 S k m) (P2 S k m))) with hL
  set o := slo (frs S k (P1 S k m) (P2 S k m)) with ho
  have hXm : GoodSuf S (o + tot (0 : 𝔐.N) + leng (wr (dat L o (leng (mpk m)) (Rl S k (mpk m))) 0 (mpw m))) X cX := by
    rw [tot_nil, RCA0.add_zero]
    have : o + leng (Bk S k m) = slo (RR S k m) := by
      rw [ho, slo, slo, mo_rows hm, frs, Skl.leng_app, Skl.leng_app, Skl.leng_app]; ring
    rw [← this] at hX; exact hX
  have hYn : GoodSuf S (o + tot (0 : 𝔐.N) + leng (wr (dat L o (leng (mpk n)) (Rl S k (mpk n))) 0 (mpw n))) Y cY := by
    rw [tot_nil, RCA0.add_zero]
    have hBk : wr (dat L o (leng (mpk n)) (Rl S k (mpk n))) 0 (mpw n) = Bk S k n := by
      rw [Bk, blk, hL, ho, a, c']
    rw [hBk]
    have : o + leng (Bk S k n) = slo (RR S k n) := by
      rw [ho, a, c', slo, slo, mo_rows hn, frs, Skl.leng_app, Skl.leng_app, Skl.leng_app]; ring
    rw [← this] at hY; exact hY
  have hc'' : app (wr (dat L o (leng (mpk m)) (Rl S k (mpk m))) 0 (mpw m)) X =
              app (wr (dat L o (leng (mpk n)) (Rl S k (mpk n))) 0 (mpw n)) Y := by
    rw [Bk, Bk, blk, blk, ← a, ← c'] at c''
    exact c''
  refine blocks (lbProp_Lb (mo_fr1 hm k).1 (mo_fr2 hm k).1 (slo_ge _) k) (mo_ks0 hm k) (mo_ks0 hn k)
    (mpw m) 0 (mpw n) X cX Y cY s1 s2 hXm hYn pos_nil hc''

/-- `P = R_l(p)` is followed by `L_{l,P,Q} ++ X` on the tape `R_c(m) ++ Y`,
with `GoodSuf` certificates for `X` and `Y`. -/
def Beg (S : Base0 𝔐) (l p q X cX c m Y cY : 𝔐.N) : Prop :=
  Leg p ∧ Leg q ∧ Mo m ∧
  GoodSuf S (slo (RR S l p) + leng (Lb S l (RR S l p) (RR S l q) (slo (RR S l p)))) X cX ∧
  GoodSuf S (slo (RR S c m)) Y cY ∧
  app (RR S l p) (app (Lb S l (RR S l p) (RR S l q) (slo (RR S l p))) X) = app (RR S c m) Y

theorem no_other_n : ∀ n z : 𝔐.N,
    Beg S (fst z) (fst (snd z)) (fst (snd (snd z))) (fst (snd (snd (snd z))))
      (fst (snd (snd (snd (snd z))))) (fst (snd (snd (snd (snd (snd z))))))
      (fst (snd (snd (snd (snd (snd (snd z))))))) (fst (snd (snd (snd (snd (snd (snd (snd z))))))))
      (snd (snd (snd (snd (snd (snd (snd (snd z)))))))) →
    leng (RR S (fst z) (fst (snd z))) = n →
    leng (P1 S (fst (snd (snd (snd (snd (snd z)))))) (fst (snd (snd (snd (snd (snd (snd z)))))))) < n →
    n < leng (RR S (fst (snd (snd (snd (snd (snd z)))))) (fst (snd (snd (snd (snd (snd (snd z)))))))) →
    False := by
  refine strong2 (by unfold Beg P1; rdd [sig_leg.ap1, sig_mo.ap1, (sig_good S).ap3, fn_app.app2, (fn_RR S).app2, (fn_Lb S).app4, fn_slo.app1, fn_leng.app1, Fn.mp1]) fun n ih z => ?_
  have IH (n' : 𝔐.N) (h' : n' < n) (l p q X cX c m Y cY : 𝔐.N)
      (h : Beg S l p q X cX c m Y cY) (h1 : leng (RR S l p) = n')
      (h2 : leng (P1 S c m) < n') (h3 : n' < leng (RR S c m)) : False := by
    have := ih n' h' (pair l (pair p (pair q (pair X (pair cX (pair c (pair m (pair Y cY))))))))
    simp only [fst_pair, snd_pair] at this
    exact this h h1 h2 h3
  generalize fst z = l
  generalize fst (snd z) = p
  generalize fst (snd (snd z)) = q
  generalize fst (snd (snd (snd z))) = X
  generalize fst (snd (snd (snd (snd z)))) = cX
  generalize fst (snd (snd (snd (snd (snd z))))) = c
  generalize fst (snd (snd (snd (snd (snd (snd z)))))) = m
  generalize fst (snd (snd (snd (snd (snd (snd (snd z))))))) = Y
  generalize snd (snd (snd (snd (snd (snd (snd (snd z))))))) = cY
  rintro ⟨hp, hq, hm, hGX, hGY, E⟩ h1 h2 h3
  obtain ⟨k, u, hu, e, -⟩ := strip (S := S) hp l
  have fP := fr_RR (S := S) p hp l
  have fQ := fr_RR (S := S) q hq l
  rcases hu with rfl | hu
  · rw [e, RR_seed, leng_fac] at h1
    exact ((mo_fr1 hm c).2.2.trans_lt h2).ne h1
  set Y1 := app (Lb S l (RR S l p) (RR S l q) (slo (RR S l p))) X
  set cY1 := cons (leng (Lb S l (RR S l p) (RR S l q) (slo (RR S l p)))) cX
  have hGY1 : GoodSuf S (slo (RR S k u)) Y1 cY1 := by
    rw [← e]; exact mo_good_lb fP fQ hGX
  have E' : app (RR S k u) Y1 = app (RR S c m) Y := by rw [← e]; exact E
  have beg {k u Y cY c m Z cZ : 𝔐.N} (hu : Mo u) (hm : Mo m)
      (hGY : GoodSuf S (slo (RR S k u)) Y cY) (hGZ : GoodSuf S (slo (RR S c m)) Z cZ)
      (E : app (RR S k u) Y = app (RR S c m) Z) :
      ∃ cB, Beg S k (mp1 u) (mp2 u) (app (Bk S k u) Y) cB c m Z cZ := by
    have hGB := mo_good_bk hu k hGY
    rw [slo_frs_eq] at hGB
    exact ⟨_, hu.leg.1, hu.leg.2.1, hm, hGB, hGZ, by rw [← E, (mo_rows hu), app_as, app_as]; rfl⟩
  have lu : leng (P1 S k u) < n := by
    rw [← h1, e, (mo_rows hu), Skl.leng_app]
    exact lt_add_of_pos_right _ (by rw [Skl.leng_app]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add)
  rcases lt_trichotomy (leng (P1 S c m)) (leng (P1 S k u)) with g | g | g
  · obtain ⟨cB, hB⟩ := beg hu hm hGY1 hGY E'
    exact IH _ lu _ _ _ _ cB _ _ _ _ hB rfl g (lu.trans h3)
  · obtain ⟨a, b, d, A1, A2, A3⟩ := move_eq hm hu hGY hGY1 E'.symm g
    have len := leng_app_eq E
    rw [h1] at len
    rcases le_or_gt (leng (mpw m)) (leng (mpw u)) with r | r
    · have := A2 r
      exact absurd len ((add_lt_add_left h3 _).trans_le (add_le_add_right this _)).ne
    · obtain ⟨B1, B2⟩ := A3 r
      have fA := mo_fr1 (S := S) hm c
      set o := slo (frs S c (P1 S c m) (P2 S c m))
      set Lc := Lb S c (P1 S c m) (P2 S c m) o
      set W := leng (wr (dat Lc o (leng (mpk u)) (Rl S k (mpk u))) 0 (mpw u))
      have hW_tot : tot (0 : 𝔐.N) + W = W := by rw [tot_nil, _root_.zero_add]
      have hW_eq : o + W = slo (RR S l p) := by
        have hBk : wr (dat Lc o (leng (mpk u)) (Rl S k (mpk u))) 0 (mpw u) = Bk S k u := by
          show wr (dat (Lb S c (P1 S c m) (P2 S c m) (slo (frs S c (P1 S c m) (P2 S c m)))) (slo (frs S c (P1 S c m) (P2 S c m))) (leng (mpk u)) (Rl S k (mpk u))) 0 (mpw u) = Bk S k u
          rw [Bk, blk, b, d, a]
        show slo (frs S c (P1 S c m) (P2 S c m)) + leng (wr (dat Lc o (leng (mpk u)) (Rl S k (mpk u))) 0 (mpw u)) = slo (RR S l p)
        rw [hBk, b, d, a, slo, slo, e, mo_rows hu, frs, Skl.leng_app, Skl.leng_app, Skl.leng_app]; ring
      have ho4 : nu 4 ≤ o := slo_ge _
      have ho0 : 0 < o := (nu_lt (i := 0) (j := 4) (by decide)).trans_le ho4
      have hh_row : ∀ t, t < leng (Lb S l (RR S l p) (RR S l q) (slo (RR S l p))) → t < leng Lc →
          nth (Lb S l (RR S l p) (RR S l q) (slo (RR S l p))) t = rrow (pair 1 (pair o W)) (nth Lc t) := fun t ht1 ht2 => by
        have := B2 t ht2
        rw [hW_tot] at this
        rwa [nth_app1 ht1] at this
      have hh : ∀ t, t < leng (Lb S l (RR S l p) (RR S l q) (slo (RR S l p))) → t < leng Lc →
          (fe (nth (Lb S l (RR S l p) (RR S l q) (slo (RR S l p))) t) = 0 ↔ fe (nth Lc t) = 0) := fun t ht1 ht2 => by
        rw [hh_row t ht1 ht2, fe_rrow (up_zero ho0 _), up_low ho0]
      rcases lt_trichotomy l c with v | v | v
      · exact lev fP _ _ _ _ _ v (hh _ (big fP le_rfl) (big fA (tbl_mono v.le)))
      · subst v
        have hidx1 : tbl S l + (nu 4 + leng (P1 S l m)) < leng (Lb S l (RR S l p) (RR S l q) (slo (RR S l p))) := by
          rw [leng_Lb]; exact add_lt_add_right (add_lt_add_right ((h1.symm ▸ h2 : leng (P1 S l m) < leng (RR S l p)).trans_le le_self_add) _) _
        have hidx2 : tbl S l + (nu 4 + leng (P1 S l m)) < leng Lc := by
          rw [leng_Lb]; exact add_lt_add_right (add_lt_add_right (lt_add_of_pos_right _ (pos_of (mo_fr2 hm l).2.2)) _) _
        have hrow := hh_row (tbl S l + (nu 4 + leng (P1 S l m))) hidx1 hidx2
        rw [← hW_eq] at hrow
        exact bas0 (mo_fr2 hm l) ho4 (h1.symm ▸ h2) W (RR S l q) hrow
      · exact lev fA _ _ _ _ _ v (hh _ (big fP (tbl_mono v.le)) (big fA le_rfl)).symm
  · obtain ⟨cB, hB⟩ := beg hm hu hGY hGY1 E'.symm
    exact IH _ h2 _ _ _ _ cB _ _ _ _ hB rfl g (by rw [← e, h1]; exact h2)

/-- **U.6**: a section `R_c(m)` of a tape has no other beginning between its base and its end. -/
theorem no_other (h : Beg S l p q X cX c m Y cY) :
    ¬ (leng (P1 S c m) < leng (RR S l p) ∧ leng (RR S l p) < leng (RR S c m)) := fun ⟨a, b⟩ => by
  have := no_other_n (S := S) (leng (RR S l p))
    (pair l (pair p (pair q (pair X (pair cX (pair c (pair m (pair Y cY))))))))
  simp only [fst_pair, snd_pair] at this
  exact this h trivial a b

/-- The bases of two moves with the same rows have the same length. -/
theorem base_eq (hm : Mo m) (hn : Mo n) (h : RR S k m = RR S l n) : leng (P1 S k m) = leng (P1 S l n) := by
  have key {k l m n : 𝔐.N} (hm : Mo m) (hn : Mo n) (h : RR S k m = RR S l n) : ¬ leng (P1 S l n) < leng (P1 S k m) := fun a => by
    have hGB := mo_good_bk hm k (good_nil S _)
    rw [slo_frs_eq] at hGB
    refine no_other (S := S) (l := k) (p := mp1 m) (q := mp2 m) (X := app (Bk S k m) 0)
      (c := l) (m := n) (Y := 0) (cY := 0) ⟨hm.leg.1, hm.leg.2.1, hn, hGB, good_nil S _, ?_⟩ ⟨a, ?_⟩
    · rw [← h, (mo_rows hm), app_as, app_as]; rfl
    · rw [← h, (mo_rows hm), Skl.leng_app]
      exact lt_add_of_pos_right _ (by rw [Skl.leng_app]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add)
  exact le_antisymm (not_lt.mp (key hm hn h)) (not_lt.mp (key hn hm h.symm))

/-- **Theorem U without `S.fst`**: legal sources with the same rows over ANY base step `S : Base0 𝔐`
(constant nonzero length, no condition on row 0 or any other row) have the same value:
`R_k(p) = R_l(q)` gives `p⟨k⟩ = q⟨l⟩`, also for different levels `k, l`. -/
theorem unique_reading (hp : Leg p) (hq : Leg q) (h : RR S k p = RR S l q) : cp k p = cp l q := by
  refine strong5 (R := fun n p q k l => Leg p → Leg q → RR S k p = RR S l q → leng (RR S k p) = n → cp k p = cp l q)
    (by rdd [sig_leg.ap1, (fn_RR S).app2, fn_leng.app1, fn_cp.app2]) (fun n ih p q k l hp hq h e => ?_) _ p q k l hp hq h rfl
  obtain ⟨k', u, hu, e1, e2⟩ := strip (S := S) hp k
  obtain ⟨l', v, hv, f1, f2⟩ := strip (S := S) hq l
  rw [e2, f2]
  rw [e1] at e; rw [e1, f1] at h
  have long {k m : 𝔐.N} (hm : Mo m) : RR S k m ≠ fac := fun k => by
    have := congrArg leng k
    rw [(mo_rows hm), Skl.leng_app, Skl.leng_app, leng_fac] at this
    exact ((mo_fr1 hm _).2.2.trans_lt (lt_add_of_pos_right _ ((Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add))).ne this.symm
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · rw [cp_seed, cp_seed]
  · rw [RR_seed] at h; exact absurd h.symm (long hv)
  · rw [RR_seed] at h; exact absurd h (long hu)
  obtain ⟨a, b, d, A1, -, A3⟩ := move_eq hu hv (good_nil S _) (good_nil S _) (congrArg (app · 0) h) (base_eq hu hv h)
  obtain ⟨-, -, -, -, -, B3⟩ := move_eq hv hu (good_nil S _) (good_nil S _) (congrArg (app · 0) h.symm) (base_eq hu hv h).symm
  subst a
  have L0 {k P Q j : 𝔐.N} : ¬ leng (Lb S k P Q j) ≤ leng (0 : 𝔐.N) := by rw [leng_nil]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).not_ge
  have lw : leng (mpw u) = leng (mpw v) := le_antisymm (not_lt.mp fun r => L0 (A3 r).1) (not_lt.mp fun r => L0 (B3 r).1)
  have s1 : leng (P1 S k' u) < n := by
    rw [← e, (mo_rows hu), Skl.leng_app]
    exact lt_add_of_pos_right _ (by rw [Skl.leng_app]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add)
  have s2 : leng (P2 S k' u) < n := by
    rw [← e, (mo_rows hu), Skl.leng_app, Skl.leng_app, leng_Lb]
    exact lt_add_of_pos_of_le (pos_of (mo_fr1 hu _).2.2) (le_trans (le_add_self.trans le_add_self) (le_add_self.trans le_self_add))
  have kid_short0 : ∀ (L o d K : 𝔐.N), L ≠ 0 → ∀ w xs r, r < leng w → nth w r < d → leng (nth K (nth w r)) < leng (wr (dat L o d K) xs w) := by
    intro L o d K hLne
    refine strong3 (R := fun w xs r => r < leng w → nth w r < d → leng (nth K (nth w r)) < leng (wr (dat L o d K) xs w))
      (by rdd [fn_leng.app1, fn_nth.app2, fn_wr.app3]) fun w ih xs r hr c => ?_
    have w0 : w ≠ 0 := fun k => by rw [k, leng_nil] at hr; exact not_lt_zero _ hr
    rw [wr_ne0 w0, Skl.leng_app]
    rcases zero_or_succ r with rfl | ⟨r, rfl⟩
    · rw [Skl.nth_hd w0] at c ⊢
      rw [leng_kid c]
      exact (lt_add_of_pos_left _ (Skl.zero_lt_leng hLne)).trans_le le_self_add
    · rw [nth_ne w0] at c ⊢
      exact (ih _ (tl_lt w0) _ _ ((Skl.succ_lt_leng w0).mp hr) c).trans_le le_add_self
  have s3 : ∀ r, r < leng (mpw u) → nth (mpw u) r < leng (mpk u) → leng (RR S k' (nth (mpk u) (nth (mpw u) r))) < n := fun r hr c => by
    have := kid_short0 (Lb S k' (P1 S k' u) (P2 S k' u) (slo (frs S k' (P1 S k' u) (P2 S k' u))))
      (slo (frs S k' (P1 S k' u) (P2 S k' u))) (leng (mpk u)) (Rl S k' (mpk u))
      (Lb_ne0 (S := S) _ _ _ _) (mpw u) 0 r hr c
    rw [nth_Rl _ _ _ c] at this
    rw [← e, (mo_rows hu), Skl.leng_app, Skl.leng_app]
    exact lt_of_lt_of_le (by rw [Bk, blk]; exact this) (le_add_self.trans le_add_self : leng (Bk S k' u) ≤ _)
  have v1 := ih _ s1 _ _ k' k' hu.leg.1 hv.leg.1 b rfl
  have v2 := ih _ s2 _ _ k' k' hu.leg.2.1 hv.leg.2.1 d rfl
  have cl (l i : 𝔐.N) := cpl_nth k' l i
  have v3 : sm (cpl k' (mpk u)) (rd (leng (mpk u)) (mpw u)) = sm (cpl k' (mpk v)) (rd (leng (mpk v)) (mpw v)) := by
    rw [← (cl (mpk u) 0).1, ← (cl (mpk v) 0).1]
    refine sum_eq lw (by rw [(cl _ 0).1]; exact hu.leg.2.2.2) fun r hr => ?_
    rw [(cl _ 0).1, (cl _ 0).1]
    have q := A1 r hr (lw ▸ hr)
    unfold Lr at q ⊢
    refine q.imp_left fun ⟨c, c', g⟩ => ⟨c, c', ?_⟩
    rw [nth_Rl _ _ _ c, nth_Rl _ _ _ c'] at g
    rw [(cl _ _).2 c, (cl _ _).2 c']
    exact ih _ (s3 r hr c) _ _ _ _ (hu.leg.2.2.1 _ c) (hv.leg.2.2.1 _ c') g rfl
  rw [hu.2, hv.2, cp_mov, cp_mov, v1, v2, v3]

/-! ### Order, well-order, step invariance, and compatibility with `Bat.Base` -/

theorem prt_iff (h : Leg p) (k : Leg q) : prt S p = prt S q ↔ cE (cp 0 p) (cp 0 q) = .eq := by
  refine ⟨fun e => ?_, fun e => prt_congr (can_unique h k e)⟩
  rw [prt, prt] at e
  have v := unique_reading (S := S) (leg_can h) (leg_can k) (app_cl e)
  rcases sLt_total p q with a | a | a
  · have := (sLt_can h k).mpr a; unfold sLt at this; rw [v] at this; exact absurd this (cE_irrefl _)
  · have := (sLt_can k h).mpr a; unfold sLt at this; rw [v] at this; exact absurd this (cE_irrefl _)
  · exact a

theorem prt_can (h : Leg p) (k : Leg q) : prt S p = prt S q ↔ can p = can q :=
  ⟨fun e => can_unique h k ((prt_iff h k).mp e), prt_congr⟩

def Tp (S : Base0 𝔐) (U : 𝔐.N) : Prop := ∃ p, Leg p ∧ prt S p = U
def tLt (S : Base0 𝔐) (U V : 𝔐.N) : Prop := ∃ p q, Leg p ∧ Leg q ∧ prt S p = U ∧ prt S q = V ∧ sLt p q

theorem tLt_prt (h : Leg p) (k : Leg q) : tLt S (prt S p) (prt S q) ↔ sLt p q := by
  refine ⟨fun ⟨p', q', h', k', e, f, l⟩ => ?_, fun l => ⟨p, q, h, k, rfl, rfl, l⟩⟩
  have a := (prt_can h' h).mp e; have b := (prt_can k' k).mp f
  rw [← sLt_can h k, ← a, ← b]; exact (sLt_can h' k').mpr l

theorem tp_lin (S : Base0 𝔐) :
    (∀ U, ¬ tLt S U U) ∧ (∀ U V W, tLt S U V → tLt S V W → tLt S U W) ∧
    ∀ U V, Tp S U → Tp S V → tLt S U V ∨ U = V ∨ tLt S V U := by
  refine ⟨?_, ?_, ?_⟩
  · rintro U ⟨p, q, h, k, e, f, l⟩
    rw [← tLt_prt (S := S) h k, e, ← f, tLt_prt k k] at l
    exact sLt_irrefl _ l
  · rintro U V W ⟨p, q, h, k, rfl, rfl, l⟩ ⟨q', r, k', m, e, rfl, l'⟩
    rw [← tLt_prt (S := S) k' m, e, tLt_prt k m] at l'
    exact (tLt_prt h m).mpr (sLt_trans l l')
  · rintro U V ⟨p, h, rfl⟩ ⟨q, k, rfl⟩
    rcases sLt_total p q with a | a | a
    · exact .inl ((tLt_prt h k).mpr a)
    · exact .inr (.inr ((tLt_prt k h).mpr a))
    · exact .inr (.inl ((prt_iff h k).mpr a))

theorem sources {F : Set 𝔐.N} (f : IsFun F) (t : ∀ n, Tp S (f.val n)) :
    ∃ G : Set 𝔐.N, ∃ g : IsFun G, ∀ n, Leg (g.val n) ∧ prt S (g.val n) = f.val n := by
  let R (n p : 𝔐.N) : Prop := Leg p ∧ f.val n = prt S p
  have sR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1) := by
    have m := f.mem
    exact Sig0.of_iff (P := fun v : Fin 2 → 𝔐.N => Leg (v 1) ∧ pair (v 0) (prt S (v 1)) ∈ F)
      (by rdd [sig_leg.ap1, (fn_prt S).app1, m]) fun v => and_congr_right fun _ => f.val_eq
  let Q (n p : 𝔐.N) : Prop := R n p ∧ ∀ q, q < p → ¬ R n q
  have sQ : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Q (v 0) (v 1) := by unfold Q; rdd [sR.ap2]
  have g : IsFun (relSet Q) := by
    refine ⟨relSet_mem sQ, fun n => ?_, fun n x y a b => ?_⟩
    · obtain ⟨p, h, e⟩ := t n
      obtain ⟨x, hx, m⟩ := sig_least (P := fun p => R n p) (Sig0.sig1 (by rdd [sR.ap2])) (a := p) ⟨h, e.symm⟩
      exact ⟨x, mem_relSet.mpr ⟨hx, m⟩⟩
    · have a := mem_relSet.mp a; have b := mem_relSet.mp b
      rcases lt_trichotomy x y with l | l | l
      · exact absurd a.1 (b.2 _ l)
      · exact l
      · exact absurd b.1 (a.2 _ l)
  exact ⟨_, g, fun n => by have := (mem_relSet (R := Q).mp (g.pair_val n)).1; exact ⟨this.1, this.2.symm⟩⟩

theorem tp_wo (w : KT 𝔐 sig4 sig4) (S : Base0 𝔐) :
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, ∀ n, tLt S (f.val (n + 1)) (f.val n) := by
  rintro ⟨F, f, d⟩
  obtain ⟨G, g, h⟩ := sources (S := S) f fun n => by obtain ⟨-, q, -, k, -, e, -⟩ := d n; exact ⟨q, k, e⟩
  refine no_descent_src w ⟨G, g, fun n => ?_⟩
  have := d n
  rw [← (h n).2, ← (h (n + 1)).2] at this
  exact (tLt_prt (h _).1 (h _).1).mp this

theorem change (S S' : Base0 𝔐) (h : Leg p) (k : Leg q) :
    (prt S p = prt S q ↔ prt S' p = prt S' q) ∧ (tLt S (prt S p) (prt S q) ↔ tLt S' (prt S' p) (prt S' q)) :=
  ⟨(prt_iff h k).trans (prt_iff h k).symm, (tLt_prt h k).trans (tLt_prt h k).symm⟩

theorem carry (S : Base0 𝔐) :
    (Fn fun v : Fin 1 → 𝔐.N => prt S (srcT (v 0))) ∧
    (∀ U, Cod U → Tp S (prt S (srcT U))) ∧
    (∀ U V, Cod U → Cod V → (cLt U V ↔ tLt S (prt S (srcT U)) (prt S (srcT V))) ∧ (prt S (srcT U) = prt S (srcT V) → U = V)) ∧
    ∀ W, Tp S W → ∃ U, Cod U ∧ prt S (srcT U) = W := by
  refine ⟨by rdd [(fn_prt S).app1, fn_srcT.app1], fun U _ => ⟨_, srcT_leg U, rfl⟩, fun U V h k => ⟨?_, fun e => ?_⟩, ?_⟩
  · rw [tLt_prt (srcT_leg U) (srcT_leg V)]; exact cLt_iff
  · exact cod_eq h k ((prt_can (srcT_leg U) (srcT_leg V)).mp e)
  · rintro W ⟨p, h, rfl⟩
    exact ⟨_, cod_print h, prt_congr (can_print h)⟩

section
variable (S : Bat.Base 𝔐)
theorem Tb_ofBase (k j : 𝔐.N) : Tb (Base0.ofBase S) k j = Bat.Tb S k j := by
  refine strong1 (R := fun k => Tb (Base0.ofBase S) k j = Bat.Tb S k j) (by rdd [(fn_Tb (Base0.ofBase S)).app2, (Bat.fn_Tb S).app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero, Bat.Tb_zero]; rfl
  · rw [Tb_succ, Bat.Tb_succ, ih _ (lt_succ_self _)]

theorem mvR_ofBase (k P Q d K w : 𝔐.N) : mvR (Base0.ofBase S) k P Q d K w = Bat.mvR S k P Q d K w := by
  have l (k P Q j : 𝔐.N) : Lb (Base0.ofBase S) k P Q j = Bat.Lb S k P Q j := by rw [Lb, Bat.Lb, Tb_ofBase]
  rw [mvR, Bat.mvR, frs, Bat.frs, l, l]

theorem RR_ofBase (p k : 𝔐.N) : RR (Base0.ofBase S) k p = Bat.RR S k p ∧ Rl (Base0.ofBase S) k p = Bat.Rl S k p := by
  refine strong2 (R := fun p k => RR (Base0.ofBase S) k p = Bat.RR S k p ∧ Rl (Base0.ofBase S) k p = Bat.Rl S k p)
    (by rdd [(fn_RR (Base0.ofBase S)).app2, (fn_Rl (Base0.ofBase S)).app2, (Bat.fn_RR S).app2, (Bat.fn_Rl S).app2]) (fun p ih k => ⟨?_, ?_⟩) p k
  · rw [RR, (RR_ex _).choose_spec.choose_spec.2.2.1, Bat.RR, (Bat.RR_ex S).choose_spec.choose_spec.2.2.1]
    refine src_congr (fun h => (ih _ (tl_lt h) _).1) fun h => ?_
    obtain ⟨a, b, c, -⟩ := mp_lt h
    rw [mvR_ofBase]
    exact congr (congr (congrArg₂ (fun x y => Bat.mvR S k x y (leng (mpk p))) (ih _ a k).1 (ih _ b k).1) (ih _ c k).2) rfl
  · by_cases h : p = 0
    · rw [h, Rl_nil, Bat.Rl_nil]
    · rw [Rl, (RR_ex _).choose_spec.choose_spec.2.2.2, Bat.Rl, (Bat.RR_ex S).choose_spec.choose_spec.2.2.2, if_neg h, if_neg h]
      exact congrArg₂ cons (ih _ (hd_lt h) k).1 (ih _ (tl_lt h) k).2

theorem prt_ofBase (p : 𝔐.N) : prt (Base0.ofBase S) p = Bat.prt S p := by rw [prt, Bat.prt, (RR_ofBase S _ _).1]
end

theorem prt_eps (p : 𝔐.N) : prt (eps 𝔐) p = WeakBase.prt p := by rw [eps, prt_ofBase, Bat.prt_eps]

theorem tp_eps : (Tp (eps 𝔐) U ↔ Cod U) ∧ (Cod U → Cod V → (tLt (eps 𝔐) U V ↔ cLt U V)) := by
  have e : ∀ {U : 𝔐.N}, Tp (eps 𝔐) U ↔ Cod U := by intro U; rw [cod_iff]; unfold Tp; simp only [prt_eps]
  refine ⟨e, fun h k => ?_⟩
  obtain ⟨p, hp, rfl⟩ := cod_iff.mp h
  obtain ⟨q, hq, rfl⟩ := cod_iff.mp k
  rw [cLt_print hp hq, ← tLt_prt (S := eps 𝔐) hp hq, prt_eps, prt_eps]
end

end LogicUnity.CrossRepo.WeakBase.AnyStep

section
open LogicUnity.CrossRepo.WeakBase.AnyStep
#print axioms unique_reading
#print axioms prt_iff
#print axioms tp_lin
#print axioms tp_wo
#print axioms change
#print axioms carry
#print axioms tp_eps
#print axioms prt_ofBase
end
