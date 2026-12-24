import LogicUnity.CrossRepo.RoadWeakBaseFiniteEqSlow
import LogicUnity.CrossRepo.RoadWeakBaseFnfTape

/-!
# WEAK BASE, the finite forms for terms and for canonical codes, part 2: the number of rows of an expression

In every model of RCA₀.
* `ro u`, `ta s`: numbers for an expression u and a sum s, by recursion: ro(⟨n; p, q; s⟩) = ro p + (|s| + 1)·(6n + 6 + ro p + ro q) + ta s, where ta s adds up ro of the atoms and the lengths of the words of the exponents.
* **`leng_ro`**: for a printable sorted expression this is the number of rows of its tape without the stem, for all exponents and all stages.
* `ro_tid`: tidying does not add rows. **`leng_prt`**: so the canonical code of the source of u has at most 3 + ro u rows, and exactly that many if u is tidy.
* **`ro_adds`**: `ro` is a size for which `slow` works.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Feq
open LogicUnity.CrossRepo.WeakBase RCA0 Wob
open LogicUnity.CrossRepo.WeakBase.Fnf (lw fn_lw lw_zero)
open LogicUnity.CrossRepo.WeakBase.Urd (tbl fn_tbl tbl_zero)
variable {𝔐 : Model.{u}} [RCA0 𝔐] {a b c d e i j k n p q r s t u w x y z K L P Q : 𝔐.N}

set_option autoImplicit false

/-! ### The length of the rows of a word -/

theorem wr_ind (L o d K : 𝔐.N) : ∀ w xs ys : 𝔐.N, leng (wr (dat L o d K) xs w) = leng (wr (dat L o d K) ys w) := by
  refine strong3 (R := fun w xs ys => leng (wr (dat L o d K) xs w) = leng (wr (dat L o d K) ys w)) (by rdd [fn_leng.app1, fn_wr.app3]) fun w ih xs ys => ?_
  by_cases w0 : w = 0
  · rw [w0, wr_nil, wr_nil]
  rw [Urd.wr_ne0 w0, Urd.wr_ne0 w0, Skl.leng_app, Skl.leng_app, ih _ (tl_lt w0) _ (snc ys (leng (pce (dat L o d K) ys (hd w))))]
  congr 1
  rcases lt_or_ge (hd w) d with h | h
  · rw [Urd.leng_kid h, Urd.leng_kid h]
  · rw [Urd.leng_link h, Urd.leng_link h]
/-- The number of rows for the word w. -/
noncomputable def wn (c w : 𝔐.N) : 𝔐.N := leng (wr c 0 w)
theorem fn_wn : Fn fun v : Fin 2 → 𝔐.N => wn (v 0) (v 1) := by unfold wn; rdd [fn_leng.app1, fn_wr.app3]
theorem wn_nil (c : 𝔐.N) : wn c 0 = 0 := by rw [wn, wr_nil, leng_nil]
theorem wn_kid (h : i < d) (L o K w : 𝔐.N) : wn (dat L o d K) (cons i w) = leng L + leng (nth K i) + wn (dat L o d K) w := by
  rw [wn, wr_cons, Skl.leng_app, Urd.leng_kid h, wr_ind L o d K w _ 0]; rfl
theorem wn_link (h : d ≤ i) (L o K w : 𝔐.N) : wn (dat L o d K) (cons i w) = 1 + wn (dat L o d K) w := by
  rw [wn, wr_cons, Skl.leng_app, Urd.leng_link h, wr_ind L o d K w _ 0]; rfl
theorem wn_app (L o d K z : 𝔐.N) (w : 𝔐.N) : wn (dat L o d K) (app w z) = wn (dat L o d K) w + wn (dat L o d K) z := by
  refine strong1 (R := fun w => wn (dat L o d K) (app w z) = wn (dat L o d K) w + wn (dat L o d K) z) (by rdd [fn_wn.app2, fn_app.app2]) (fun w ih => ?_) w
  by_cases w0 : w = 0
  · rw [w0, app_nil, wn_nil, _root_.zero_add]
  have e (w : 𝔐.N) (w0 : w ≠ 0) : wn (dat L o d K) w = leng (pce (dat L o d K) 0 (hd w)) + wn (dat L o d K) (tl w) := by
    rw [wn, Urd.wr_ne0 w0, Skl.leng_app, wr_ind L o d K _ _ 0]; rfl
  rw [e _ (Urd.app_ne0 w0 _), e w w0, Skl.app_ne w0, hd_cons, tl_cons, ih _ (tl_lt w0), _root_.add_assoc]
/-- Moving the links does not change the number of rows. -/
theorem wn_wsh (L o d K n : 𝔐.N) (w : 𝔐.N) (h : Ls w) : wn (dat L o d K) (wsh d n w) = wn (dat L o d K) w := by
  revert h
  refine strong1 (R := fun w => Ls w → wn (dat L o d K) (wsh d n w) = wn (dat L o d K) w) (by rdd [sig_ls.ap1, fn_wn.app2, fn_wsh.app3]) (fun w ih h => ?_) w
  by_cases w0 : w = 0
  · rw [w0, wsh_nil]
  obtain ⟨e, h'⟩ := Urd.ls_ne h w0
  have i := ih _ (tl_lt w0) h'
  rw [e, wsh_cons]
  split_ifs with l
  · rw [wn_kid l, wn_kid l, i]
  · rw [wn_link (not_lt.mp l), wn_link ((not_lt.mp l).trans le_self_add), i]
/-- The letters of an exponent are links. -/
theorem wn_wtg (L o d K : 𝔐.N) (w : 𝔐.N) (h : Ls w) : wn (dat L o d K) (wtg d w) = leng w := by
  revert h
  refine strong1 (R := fun w => Ls w → wn (dat L o d K) (wtg d w) = leng w) (by rdd [sig_ls.ap1, fn_wn.app2, fn_wtg.app2, fn_leng.app1]) (fun w ih h => ?_) w
  by_cases w0 : w = 0
  · rw [w0, wtg_nil, wn_nil, leng_nil]
  obtain ⟨e, h'⟩ := Urd.ls_ne h w0
  have i := ih _ (tl_lt w0) h'
  rw [e, wtg_cons, leng_cons, wn_link (by split_ifs; exacts [le_rfl, le_self_add.trans le_self_add]), i, add_comm]

/-! ### The recursion -/

/-- The rows between the operands and the kids. -/
def lb (n P Q : 𝔐.N) : 𝔐.N := tbl n + (nu 4 + (P + Q))
theorem fn_lb : Fn fun v : Fin 3 → 𝔐.N => lb (v 0) (v 1) (v 2) := by unfold lb; rdd [fn_tbl.app1]
open Classical in
theorem ro_ex : ∃ E S : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => E (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => S (v 0)) ∧
    (∀ u, E u = if u = 0 then nu 5 else E (t1 u) + (leng (t3 u) + 1) * lb (hd u) (E (t1 u)) (E (t2 u)) + S (t3 u)) ∧ ∀ s, S s = if s = 0 then 0 else E (ato s) + lw (xp s) + S (tl s) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair (if u = 0 then nu 5 else fst (ent s (t1 u)) + (leng (t3 u) + 1) * lb (hd u) (fst (ent s (t1 u))) (fst (ent s (t2 u))) + snd (ent s (t3 u)))
      (if u = 0 then 0 else fst (ent s (ato u)) + lw (xp u) + snd (ent s (tl u))))
    (by tdd [Fn.xp, Fn.ato, Fn.mul, fn_leng.app1, fn_lb.app3, fn_pwW.app1])
  refine ⟨fun x => fst (F x), fun x => snd (F x), by rdd [hF.app1], by rdd [hF.app1], fun u => ?_, fun u => ?_⟩
  all_goals
    obtain ⟨s, h, val⟩ := e u
    beta_reduce
    rw [h]
    simp only [fst_pair, snd_pair]
    split_ifs with u0
  · rfl
  · rw [val _ (t1_lt u0), val _ (t2_lt u0), val _ (t3_lt u0)]
  · rfl
  · rw [val _ (tl_lt u0), val _ (ato_lt u0)]
/-- **The number of rows of an expression**, by recursion. -/
noncomputable def ro (u : 𝔐.N) : 𝔐.N := ro_ex.choose u
/-- The rows of the atoms of a sum and the letters of its exponents. -/
noncomputable def ta (s : 𝔐.N) : 𝔐.N := ro_ex.choose_spec.choose s
theorem fn_ro : Fn fun v : Fin 1 → 𝔐.N => ro (v 0) := ro_ex.choose_spec.choose_spec.1
theorem fn_ta : Fn fun v : Fin 1 → 𝔐.N => ta (v 0) := ro_ex.choose_spec.choose_spec.2.1
@[simp] theorem ro_zero : ro (0 : 𝔐.N) = nu 5 := by rw [ro, ro_ex.choose_spec.choose_spec.2.2.1, if_pos rfl]
@[simp] theorem ta_zero : ta (0 : 𝔐.N) = 0 := by rw [ta, ro_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
theorem ro_ne (h : u ≠ 0) : ro u = ro (t1 u) + (leng (t3 u) + 1) * lb (hd u) (ro (t1 u)) (ro (t2 u)) + ta (t3 u) := by rw [ro, ro_ex.choose_spec.choose_spec.2.2.1, if_neg h]; rfl
theorem ta_ne (h : s ≠ 0) : ta s = ro (ato s) + lw (xp s) + ta (tl s) := by rw [ta, ro_ex.choose_spec.choose_spec.2.2.2, if_neg h]; rfl
theorem ro_mv (n p q s : 𝔐.N) : ro (mv n p q s) = ro p + (leng s + 1) * lb n (ro p) (ro q) + ta s := by rw [ro_ne (mv_ne _ _ _ _), hd_mv, t1_mv, t2_mv, t3_mv]
theorem ta_at (x s : 𝔐.N) : ta (cons (at' x) s) = ro x + ta s := by
  rw [ta_ne (cons_ne _ _), tl_cons, show ato (cons (at' x) s) = x by simp [ato, op, at'], show xp (cons (at' x) s) = 0 by simp [xp, at'], lw_zero, _root_.add_zero]

/-! ### The rows -/

theorem RR_rais (p : 𝔐.N) : ∀ r k : 𝔐.N, RR k (rais p r) = RR (k + r) p := by
  refine strong2 (R := fun r k => RR k (rais p r) = RR (k + r) p) (by rdd [fn_RR.app2, fn_rais.app2]) fun r ih k => ?_
  rcases zero_or_succ r with rfl | ⟨r, rfl⟩
  · rw [rais_zero, _root_.add_zero]
  · rw [rais_succ, RR_rai, ih _ (lt_succ_self r), show k + 1 + r = k + (r + 1) by ring]
/-- The rows for the word of a sum. -/
theorem wn_digs (L o d K : 𝔐.N) : ∀ s i : 𝔐.N, Go s → i + leng s ≤ d → (∀ r, r < leng s → leng (nth K (i + r)) = ro (pd (hd (nth s r)))) →
    Ls (digs d i s) ∧ wn (dat L o d K) (digs d i s) = leng s * leng L + ta s := by
  refine strong2 (R := fun s i => Go s → i + leng s ≤ d → (∀ r, r < leng s → leng (nth K (i + r)) = ro (pd (hd (nth s r)))) → Ls (digs d i s) ∧ wn (dat L o d K) (digs d i s) = leng s * leng L + ta s)
    (by tdd [sig_go.ap1, sig_ls.ap1, fn_leng.app1, fn_nth.app2, fn_ro.app1, fn_ta.app1, fn_wr.app3, fn_digs.app3, Fn.mul]) fun s ih i g l h => ?_
  by_cases s0 : s = 0
  · rw [s0, digs_nil, wn_nil, leng_nil, ta_zero]; exact ⟨ls_nil, by ring⟩
  obtain ⟨-, nf, -, g'⟩ := (go_iff.mp g).resolve_left s0
  have e : leng s = leng (tl s) + 1 := leng_ne s0
  have l' : i + 1 + leng (tl s) ≤ d := by rw [e] at l; rwa [show i + 1 + leng (tl s) = i + (leng (tl s) + 1) by ring]
  obtain ⟨a, b⟩ := ih _ (tl_lt s0) (i + 1) g' l' fun r hr => by
    have := h (r + 1) (by rw [e]; exact add_lt_add_left hr 1)
    rwa [Skl.nth_tl s0, show i + (r + 1) = i + 1 + r by ring] at this
  have k0 : leng (nth K i) = ro (ato s) := by
    have := h 0 (Skl.zero_lt_leng s0)
    rwa [Skl.nth_hd s0, _root_.add_zero] at this
  have w := Urd.ls_of_wl (Fnf.wl_pwW nf)
  have D : digs d i s = wjoin d (dig d i (xp s)) (digs d (i + 1) (tl s)) := by rw [digs, digs_ex.choose_spec.2, if_neg s0]; rfl
  have id : i < d := (lt_succ_self i).trans_le (le_self_add.trans l')
  have w2 : Ls (dig d i (xp s)) := ls_cons.mpr (Urd.ls_of_wl (Skl.wtg_spec d (Fnf.wl_pwW nf)).1)
  have lw' (n : 𝔐.N) (z : 𝔐.N) (hz : Ls z) : Ls (wsh d n z) := by
    revert hz
    refine strong1 (R := fun z => Ls z → Ls (wsh d n z)) (by rdd [sig_ls.ap1, fn_wsh.app3]) (fun z ih hz => ?_) z
    by_cases z0 : z = 0
    · rw [z0, wsh_nil]; exact ls_nil
    · obtain ⟨p, q⟩ := Urd.ls_ne hz z0
      rw [p, wsh_cons]; exact ls_cons.mpr (ih _ (tl_lt z0) q)
  refine ⟨by rw [D, wjoin]; exact Urd.ls_app w2 (lw' _ _ a), ?_⟩
  rw [D, wjoin, wn_app, wn_wsh _ _ _ _ _ _ a, b, dig, wn_kid id, wn_wtg _ _ _ _ _ w, k0, ta_ne s0, e]
  change _ + leng (pwW (xp s)) + _ = _ + (_ + leng (pwW (xp s)) + _)
  ring

/-- **The number of rows.** -/
theorem leng_all (u : 𝔐.N) : ∀ i : 𝔐.N, (HP i u → leng (RR i (rea i u)) = ro u) ∧ (HS i u → ∀ r, r < leng u → leng (RR i (nth (real i u) r)) = ro (pd (hd (nth u r)))) := by
  refine strong2 (R := fun u i => (HP i u → leng (RR i (rea i u)) = ro u) ∧ (HS i u → ∀ r, r < leng u → leng (RR i (nth (real i u) r)) = ro (pd (hd (nth u r)))))
    (by tdd [sig_hp.ap2, sig_hs.ap2, fn_rea.app2, fn_real.app2, fn_leng.app1, fn_nth.app2, fn_RR.app2, fn_ro.app1]) (fun u ih i => ⟨fun h => ?_, fun h r hr => ?_⟩) u
  · by_cases u0 : u = 0
    · rw [u0, rea_seed, RR_seed, ro_zero, Urd.leng_fac]
    obtain ⟨-, h0, h1, h2, h3, g⟩ := (hp_iff.mp h).resolve_left u0
    have l0 := ((rea_real (t3 u) (hd u) 0).2 h3).1
    have i1 := (ih _ (t1_lt u0) (hd u)).1 h1
    have i2 := (ih _ (t2_lt u0) (hd u)).1 h2
    have i3 := (ih _ (t3_lt u0) (hd u)).2 h3
    rw [rea_ne u0, RR_rais, mns_add h0, Urd.RR_blk, Skl.leng_app, Skl.leng_app, Urd.leng_Lb, i1, i2, Urd.blk]
    have := (wn_digs (Lb (hd u) (RR (hd u) (rea (hd u) (t1 u))) (RR (hd u) (rea (hd u) (t2 u))) (slo (frs (hd u) (RR (hd u) (rea (hd u) (t1 u))) (RR (hd u) (rea (hd u) (t2 u))))))
      (slo (frs (hd u) (RR (hd u) (rea (hd u) (t1 u))) (RR (hd u) (rea (hd u) (t2 u))))) (leng (t3 u)) (Rl (hd u) (real (hd u) (t3 u))) (t3 u) 0 g (by rw [_root_.zero_add]) fun r hr => by
        rw [_root_.zero_add, Urd.nth_Rl _ _ _ (by rwa [l0]), i3 r hr]).2
    rw [wn, Urd.leng_Lb, i1, i2] at this
    rw [l0, this, ro_ne u0]; unfold lb; ring
  · have u0 : u ≠ 0 := fun k => by rw [k, leng_nil] at hr; exact not_lt_zero _ hr
    obtain ⟨o, h1, h2⟩ := (hs_iff.mp h).resolve_left u0
    rw [real_ne u0, if_neg o]
    rcases zero_or_succ r with rfl | ⟨r, rfl⟩
    · rw [nth_zero, Skl.nth_hd u0]; exact (ih _ (ato_lt u0) i).1 h1
    · rw [nth_succ, Skl.nth_tl u0]; exact (ih _ (tl_lt u0) i).2 h2 r ((Skl.succ_lt_leng u0).mp hr)
/-- **`ro u` is the number of rows of the tape of u**, for each printable sorted expression. -/
theorem leng_ro (h : HP i u) : leng (RR i (rea i u)) = ro u := (leng_all u i).1 h

/-! ### Tidying -/

theorem ro_ge (u : 𝔐.N) : nu 5 ≤ ro u := by
  refine strong1 (R := fun u => nu 5 ≤ ro u) (by rdd [fn_ro.app1]) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · rw [u0, ro_zero]
  · rw [ro_ne u0]; exact (ih _ (t1_lt u0)).trans (le_self_add.trans le_self_add)
theorem lb_le {n P Q P' Q' : 𝔐.N} (h : P ≤ P') (k : Q ≤ Q') : lb n P Q ≤ lb n P' Q' := add_le_add_right (add_le_add_right (add_le_add h k) _) _
/-- **Tidying does not add rows.** -/
theorem ro_tid (u : 𝔐.N) : ro (tid u) ≤ ro u ∧ ta (tidl u) ≤ ta u ∧ leng (tidl u) = leng u := by
  refine strong1 (R := fun u => ro (tid u) ≤ ro u ∧ ta (tidl u) ≤ ta u ∧ leng (tidl u) = leng u) (by rdd [fn_ro.app1, fn_ta.app1, fn_leng.app1, fn_tid.app1, fn_tidl.app1]) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · subst u0; rw [tid_seed, tidl_nil]; exact ⟨le_rfl, le_rfl, rfl⟩
  constructor
  · have i1 := (ih _ (t1_lt u0)).1
    have i2 := (ih _ (t2_lt u0)).1
    obtain ⟨-, i3, i4⟩ := ih _ (t3_lt u0)
    rw [tid_ne u0]
    have big : lb (hd u) (ro (t1 u)) (ro (t2 u)) ≤ ro u := by
      rw [ro_ne u0]; exact (le_iff _ _).mpr ⟨ro (t1 u) + leng (t3 u) * lb (hd u) (ro (t1 u)) (ro (t2 u)) + ta (t3 u), by ring⟩
    rcases clp_cases (hd u) (tid (t1 u)) (tid (t2 u)) (tidl (t3 u)) with ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩ <;> rw [e]
    · refine (i2.trans ?_).trans big
      unfold lb; exact le_add_self.trans (le_add_self.trans le_add_self)
    · unfold ldg; split_ifs with c
      · rw [ro_zero]; exact ro_ge u
      · have c0 : tidl (t3 u) ≠ 0 := fun k => c (.inl k)
        have : ro (ato (tidl (t3 u))) ≤ ta (tidl (t3 u)) := by rw [ta_ne c0]; exact le_self_add.trans le_self_add
        exact (this.trans i3).trans (by rw [ro_ne u0]; exact le_add_self)
    · rw [ro_mv, ro_ne u0, i4]
      exact add_le_add (add_le_add i1 (mul_le _ _ _ _ le_rfl (lb_le i1 i2))) i3
  · obtain ⟨-, i3, i4⟩ := ih _ (tl_lt u0)
    have i1 := (ih _ (ato_lt u0)).1
    have e : tidl u = tm (if op u = 0 then 0 else tid (ato u) + 1) (xp u) (tidl (tl u)) := by rw [tidl, tid_ex.choose_spec.choose_spec.2.2.2, if_neg u0]; rfl
    refine ⟨?_, by rw [e, tm, leng_cons, i4, leng_ne u0]⟩
    rw [e, ta_ne (tm_ne _ _ _), ta_ne u0, ato_tm, xp_tm, tl_tm]
    refine add_le_add (add_le_add_left ?_ _) i3
    split_ifs with o
    · rw [pd_zero, ro_zero]; exact ro_ge _
    · rw [pd_succ]; exact i1
/-- **The canonical code of the source of u has at most 3 + ro u rows.** -/
theorem leng_prt (h : HP 0 u) : leng (prt (rea 0 u)) ≤ nu 3 + ro u := by
  rw [prt, Skl.leng_app, Urd.ls_stm.2, can, rea_eq h, leng_ro (hp_tid h)]; exact add_le_add_right (ro_tid u).1 _
/-- A canonical code comes from a tidy expression with 3 rows less. -/
theorem leng_cod (h : Cod t) : HP 0 (tid (cp 0 (srcT t))) ∧ leng t = nu 3 + ro (tid (cp 0 (srcT t))) := by
  have a := hp_tid (hp_cp (srcT_leg t) 0)
  refine ⟨a, ?_⟩
  conv_lhs => rw [← h.2, prt, Skl.leng_app, Urd.ls_stm.2, can, leng_ro a]

/-! ### The size of X -/

theorem ro_gE (s : 𝔐.N) : ro (gE s) = nu 5 + (leng s + 1) * lb 0 (nu 5) (nu 5) + ta s := by rw [gE, ro_mv, ro_zero]
theorem ro_up (a : 𝔐.N) : ro (up a) = nu 5 + (1 + 1) * lb 0 (nu 5) (nu 5) + ro a := by rw [up, ro_gE, ta_at, leng_cons, leng_nil, ta_zero]; ring
theorem ta_cq (x s n : 𝔐.N) : ta (cq x n s) = n * ro x + ta s ∧ leng (cq x n s) = n + leng s := by
  refine strong1 (R := fun n => ta (cq x n s) = n * ro x + ta s ∧ leng (cq x n s) = n + leng s) (by rdd [fn_ta.app1, fn_leng.app1, fn_cq.app3, Fn.mul]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [cq_zero]; exact ⟨by ring, by ring⟩
  · obtain ⟨a, b⟩ := ih n (lt_succ_self n)
    rw [cq_succ, ta_at, leng_cons, a, b]; exact ⟨by ring, by ring⟩
/-- **The rows of X.** -/
theorem ro_adds : Adds (𝔐 := 𝔐) ro ((1 + 1) * lb 0 (nu 5) (nu 5) + nu 5 + ro (up (0 : 𝔐.N))) := ⟨fn_ro, fun a P Q _ => by
  rw [X, ro_gE, ta_at, leng_cons, zz, (ta_cq _ _ _).1, (ta_cq _ _ _).2, (ta_cq _ _ _).1, (ta_cq _ _ _).2, ta_zero, leng_nil, ro_up, ro_up, ro_zero]
  generalize lb (0 : 𝔐.N) (nu 5) (nu 5) = c
  generalize (nu 5 : 𝔐.N) = v
  exact (le_iff _ _).mpr ⟨v + P * c + P * v + Q * (c + (1 + 1) * c + v + v), by ring⟩⟩
end LogicUnity.CrossRepo.WeakBase.Feq
