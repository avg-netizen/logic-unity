import LogicUnity.CrossRepo.RoadWeakBaseRcmRead

/-!
# WEAK BASE, covering by the rows, part 3: the links of a notation, in every model of RCA₀

* Words: `join_as`, `cps_front`: k+1 copies of w are w, then k copies.
* `Lw T w E v`: from the place E on, T has a row of shape 0 for each letter of w; the letter 0 names v, the letter 3+t the row of the letter t; later rows do not interfere.
* **`lw_read`**: from the rows of the word `pwW x` the tree `lam x` is read.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rcm
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd Skl

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {i j k m n o p q r s t e f h x y z a b c d u v w E T : 𝔐.N}

/-! ### Words -/

theorem wsh_wsh (hw : Wl w) (a m n : 𝔐.N) : wsh a m (wsh a n w) = wsh a (n + m) w := by
  refine strong1 (R := fun w => Wl w → wsh a m (wsh a n w) = wsh a (n + m) w) (by rdd [sig_wl.ap1, fn_wsh.app3]) (fun w ih hw => ?_) w hw
  by_cases w0 : w = 0
  · rw [w0]; simp
  obtain ⟨e, h⟩ := hw.eq w0
  rw [e, wsh_cons, wsh_cons, wsh_cons, ih _ (tl_lt w0) h]
  congr 1
  split_ifs with c c' c'
  · rfl
  · exact absurd (le_self_add.trans_lt c') c
  · exact add_assoc _ _ _
theorem wsh_app (hu : Wl u) (a n v : 𝔐.N) : wsh a n (app u v) = app (wsh a n u) (wsh a n v) := by
  refine strong1 (R := fun u => Wl u → wsh a n (app u v) = app (wsh a n u) (wsh a n v)) (by rdd [sig_wl.ap1, fn_wsh.app3, fn_app.app2]) (fun u ih hu => ?_) u hu
  by_cases u0 : u = 0
  · rw [u0]; simp
  obtain ⟨e, h⟩ := hu.eq u0
  rw [e, app_cons, wsh_cons, wsh_cons, app_cons, ih _ (tl_lt u0) h]
theorem wsh_zero (hu : Wl u) (a : 𝔐.N) : wsh a 0 u = u := by
  refine strong1 (R := fun u => Wl u → wsh a 0 u = u) (by rdd [sig_wl.ap1, fn_wsh.app3]) (fun u ih hu => ?_) u hu
  by_cases u0 : u = 0
  · rw [u0]; simp
  obtain ⟨e, h⟩ := hu.eq u0
  conv_lhs => rw [e, wsh_cons, ih _ (tl_lt u0) h, RCA0.add_zero, ite_self]
  exact e.symm
theorem join_as (hv : Wl v) (hw : Wl w) (d u : 𝔐.N) : wjoin d (wjoin d u v) w = wjoin d u (wjoin d v w) := by
  unfold wjoin
  rw [wsh_app hv, wsh_wsh hw, app_as, Skl.leng_app, (wsh_spec _ _ hv).2.1, add_comm (leng u)]
theorem join_nil (hw : Wl w) (d : 𝔐.N) : wjoin d 0 w = w := by rw [wjoin, app_nil, leng_nil, wsh_zero hw]
theorem nil_join (hw : Wl w) (d : 𝔐.N) : wjoin d w 0 = w := by rw [wjoin, wsh_nil]; exact hw
theorem cps_wl (hw : Wl w) (k : 𝔐.N) : Wl (cps w k) := by
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [cps_zero]; exact wl_nil
  · rw [cps_succ]; exact wl_join hw _ _
theorem cps_comm (hw : Wl w) (k : 𝔐.N) : wjoin thr (cps w k) w = wjoin thr w (cps w k) := by
  refine strong1 (R := fun k => wjoin thr (cps w k) w = wjoin thr w (cps w k)) (by rdd [fn_wjoin.app3, fn_cps.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [cps_zero, join_nil hw, nil_join hw]
  · conv_lhs => rw [cps_succ, ih k (lt_succ_self k), join_as (cps_wl hw k) hw]
    rw [cps_succ]
theorem cps_front (hw : Wl w) (hr : Wl r) (k : 𝔐.N) : wjoin thr (cps w (k + 1)) r = wjoin thr w (wjoin thr (cps w k) r) := by
  rw [cps_succ, cps_comm hw, join_as (cps_wl hw k) hr]

/-! ### Rows of links -/

/-- Each row names a place before its own. -/
def Nlt (T : 𝔐.N) : Prop := ∀ y, nu 4 ≤ y → y < slo T → Nm T y < y
structure Lw (T w E v : 𝔐.N) : Prop where
  ge : nu 5 ≤ E
  le : E + leng w ≤ slo T
  lt : v < E
  sh : ∀ r, r < leng w → Sh T (E + r) = 0
  nm : ∀ r, r < leng w → nth w r = 0 → Nm T (E + r) = v
  nt : ∀ r, r < leng w → ∀ t, t < leng w → nth w r = thr + t → Nm T (E + r) = E + t
  on : ∀ y, y < slo T → E + leng w ≤ y → Nm T y < E ∨ E + leng w ≤ Nm T y
  ov : ∀ y, y < slo T → E + leng w ≤ y → Sh T y = 0 → Nm T y ≠ v
theorem sig_Lw : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => Lw (v 0) (v 1) (v 2) (v 3) := by
  have : Sig0 𝔐 fun x : Fin 4 → 𝔐.N => nu 5 ≤ x 2 ∧ x 2 + leng (x 1) ≤ slo (x 0) ∧ x 3 < x 2 ∧ (∀ r, r < leng (x 1) → Sh (x 0) (x 2 + r) = 0) ∧ (∀ r, r < leng (x 1) → nth (x 1) r = 0 → Nm (x 0) (x 2 + r) = x 3) ∧
      (∀ r, r < leng (x 1) → ∀ t, t < leng (x 1) → nth (x 1) r = thr + t → Nm (x 0) (x 2 + r) = x 2 + t) ∧
      (∀ y, y < slo (x 0) → x 2 + leng (x 1) ≤ y → Nm (x 0) y < x 2 ∨ x 2 + leng (x 1) ≤ Nm (x 0) y) ∧ ∀ y, y < slo (x 0) → x 2 + leng (x 1) ≤ y → Sh (x 0) y = 0 → ¬ Nm (x 0) y = x 3 := by
    rdd [fn_leng.app1, fn_slo.app1, fn_Sh.app2, fn_Nm.app2, fn_nth.app2]
  exact this.of_iff fun x => ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩, fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

/-- The tree a is read from the rows of the word w; for the empty word a is the constant 0. -/
def Lr (T w E h a : 𝔐.N) : Prop := w = 0 ∧ a = atom 0 ∨ w ≠ 0 ∧ Rd T E h a
theorem leng_pos (h : w ≠ 0) : 0 < leng w := pos_iff_ne_zero.mpr fun k => h (Skl.leng_eq.mp k)

/-- One root with its content u, then the other roots. -/
theorem lw_step (nl : Nlt T) (hu : Pu u) (hw : Pu w) (H : Lw T (wjoin thr (cons 0 (whi u)) w) E v) :
    Lw T u (E + 1) E ∧ Lw T w (E + 1 + leng u) v ∧ (Lr T u (E + 1) h a → Lr T w (E + 1 + leng u) h b → Rd T E h (node 0 a b (atom 0))) := by
  obtain ⟨w1, w2, w3⟩ := whi_spec hu.1
  obtain ⟨v1, v2, v3⟩ := wsh_spec thr (leng u + 1) hw.1
  have len : leng (wjoin thr (cons 0 (whi u)) w) = leng u + 1 + leng w := by rw [wjoin, Skl.leng_app, leng_cons, w2, v2]
  have n0 : nth (wjoin thr (cons 0 (whi u)) w) 0 = 0 := by rw [wjoin, app_cons, nth_zero]
  have n1 {r : 𝔐.N} (l : r < leng u) : nth (wjoin thr (cons 0 (whi u)) w) (r + 1) = lhi (nth u r) := by
    rw [wjoin, app_cons, nth_succ, Skl.nth_app1 (by rwa [w2]), w3 r l]
  have n2 {r : 𝔐.N} (l : r < leng w) : nth (wjoin thr (cons 0 (whi u)) w) (leng u + 1 + r) = lsh thr (leng u + 1) (nth w r) := by
    rw [wjoin, show leng u + 1 + r = leng (cons 0 (whi u)) + r by rw [leng_cons, w2], Skl.nth_app2, leng_cons, w2, v3 r l]
  obtain ⟨ge, le, lt, sh, nm, nt, on, ov⟩ := H
  rw [len] at le sh nm nt on ov
  have tp : (0 : 𝔐.N) < thr := Skl.thr_pos
  -- the content
  have U0 {r : 𝔐.N} (l : r < leng u) : Sh T (E + 1 + r) = 0 := by have := sh (r + 1) (by mo); rwa [show E + (r + 1) = E + 1 + r by ac_rfl] at this
  have U1 {r : 𝔐.N} (l : r < leng u) (e : nth u r = 0) : Nm T (E + 1 + r) = E := by
    have := nt (r + 1) (by mo) 0 (by mo) (by rw [n1 l, e, lhi, if_pos rfl, RCA0.add_zero])
    rwa [show E + (r + 1) = E + 1 + r by ac_rfl, RCA0.add_zero] at this
  have U2 {r : 𝔐.N} (l : r < leng u) {t : 𝔐.N} (l' : t < leng u) (e : nth u r = thr + t) : Nm T (E + 1 + r) = E + 1 + t := by
    have := nt (r + 1) (by mo) (t + 1) (by mo) (by
      rw [n1 l, e, lhi, if_neg (tp.trans_le le_self_add).ne', show mns (thr + t) thr = t from add_left_cancel (a := thr) (mns_add le_self_add)]; ac_rfl)
    rwa [show E + (r + 1) = E + 1 + r by ac_rfl, show E + (t + 1) = E + 1 + t by ac_rfl] at this
  -- the rest
  have R0 {r : 𝔐.N} (l : r < leng w) : Sh T (E + 1 + leng u + r) = 0 := by have := sh (leng u + 1 + r) (by mo); rwa [show E + (leng u + 1 + r) = E + 1 + leng u + r by ac_rfl] at this
  have R1 {r : 𝔐.N} (l : r < leng w) (e : nth w r = 0) : Nm T (E + 1 + leng u + r) = v := by
    have := nm (leng u + 1 + r) (by mo) (by rw [n2 l, e, lsh, if_pos tp])
    rwa [show E + (leng u + 1 + r) = E + 1 + leng u + r by ac_rfl] at this
  have R2 {r : 𝔐.N} (l : r < leng w) {t : 𝔐.N} (l' : t < leng w) (e : nth w r = thr + t) : Nm T (E + 1 + leng u + r) = E + 1 + leng u + t := by
    have := nt (leng u + 1 + r) (by mo) (leng u + 1 + t) (by mo) (by rw [n2 l, e, lsh, if_neg (not_lt.mpr le_self_add)]; ac_rfl)
    rwa [show E + (leng u + 1 + r) = E + 1 + leng u + r by ac_rfl, show E + (leng u + 1 + t) = E + 1 + leng u + t by ac_rfl] at this
  -- the names in the rest
  have R3 {r : 𝔐.N} (l : r < leng w) : Nm T (E + 1 + leng u + r) = v ∨ E + 1 + leng u ≤ Nm T (E + 1 + leng u + r) := by
    rcases hw.2.2 r l with e | e
    · exact .inl (R1 l e)
    · obtain ⟨t, ht⟩ := exists_add_of_le e
      have : t < r := by have := hw.2.1 r l; rw [ht] at this; exact lt_of_add_lt_add_left this
      exact .inr (by rw [R2 l (this.trans l) ht]; exact le_self_add)
  have spl {y : 𝔐.N} (l : y < slo T) (c : E + 1 + leng u ≤ y) : (∃ r, r < leng w ∧ y = E + 1 + leng u + r) ∨ E + (leng u + 1 + leng w) ≤ y := by
    obtain ⟨r, rfl⟩ := exists_add_of_le c
    rcases lt_or_ge r (leng w) with k | k
    · exact .inl ⟨r, k, rfl⟩
    · exact .inr (by mo)
  refine ⟨⟨ge.trans le_self_add, by mo, lt_succ_self _, fun r l => U0 l, fun r l e => U1 l e, fun r l t l' e => U2 l l' e, fun y l c => ?_, fun y l c s e => ?_⟩,
    ⟨by mo, by mo, by mo, fun r l => R0 l, fun r l e => R1 l e, fun r l t l' e => R2 l l' e, fun y l c => ?_, fun y l c s => ?_⟩, fun ha hb => ?_⟩
  · rcases spl l c with ⟨r, k, rfl⟩ | k
    · rcases R3 k with e | e
      · left; rw [e]; exact lt.trans (lt_succ_self _)
      · exact .inr e
    · rcases on y l k with e | e
      · exact .inl (e.trans (lt_succ_self _))
      · right; clear * - e; mo
  · rcases spl l c with ⟨r, k, rfl⟩ | k
    · rcases R3 k with e' | e' <;> rw [e] at e'
      · exact lt.ne' e'
      · clear * - e'; mo
    · rcases on y l k with e' | e' <;> rw [e] at e'
      · exact lt_irrefl _ e'
      · clear * - e'; mo
  · have k : E + (leng u + 1 + leng w) ≤ y := by clear * - c; mo
    rcases on y l k with e | e
    · left; clear * - e; mo
    · right; clear * - e; mo
  · exact ov y l (by clear * - c; mo) s
  · have hE : nu 4 ≤ E := (nu_lt (by decide)).le.trans ge
    have lE : E < slo T := by clear * - le; mo
    refine rd_n0 (by have := sh 0 (by mo); rwa [RCA0.add_zero] at this) ?_ ?_
    · have names {y : 𝔐.N} (l : y < slo T) (s : Sh T y = 0) (e : Nm T y = E) : u ≠ 0 ∧ E + 1 ≤ y := by
        have h4 : nu 4 ≤ y := by
          by_contra c
          rw [Sh, pl, if_pos (not_le.mp c), shp, if_pos rfl] at s; exact nu4_ne.1 s
        have ly := nl y h4 l
        rw [e] at ly
        have ly' : E + 1 ≤ y := (succ_le _ _).mpr ly
        refine ⟨fun u0 => ?_, ly'⟩
        subst u0
        rw [leng_nil] at spl R3 on
        rcases spl l (by rwa [RCA0.add_zero]) with ⟨r, k, rfl⟩ | k
        · rcases R3 k with e' | e' <;> rw [e] at e'
          · exact lt.ne' e'
          · clear * - e'; mo
        · rcases on y l k with e' | e' <;> rw [e] at e'
          · exact lt_irrefl _ e'
          · clear * - e'; mo
      rcases ha with ⟨u0, rfl⟩ | ⟨u0, ha⟩
      · exact .inr ⟨fun p l c => (names l c.1.1 c.1.2).1 u0, rfl⟩
      · have lu := leng_pos u0
        have f0 : nth u 0 = 0 := by
          rcases hu.2.2 0 lu with e | e
          · exact e
          · have := hu.2.1 0 lu; rw [RCA0.add_zero] at this; exact absurd this (not_lt.mpr e)
        have g1 := U0 lu; have g2 := U1 lu f0
        rw [RCA0.add_zero] at g1 g2
        exact .inl ⟨E + 1, by clear * - le lu; mo, ⟨⟨g1, g2⟩, fun y l c => (names l c.1 c.2).2⟩, ha⟩
    · have nE : Nm T E = v := by have := nm 0 (by mo) n0; rwa [RCA0.add_zero] at this
      have names {y : 𝔐.N} (l : y < slo T) (c : cL2 T E y) : w ≠ 0 ∧ E + 1 + leng u ≤ y := by
        obtain ⟨c1, c2, c3⟩ := c
        rw [nE] at c3
        have ly : E + 1 + leng u ≤ y := by
          by_contra k
          obtain ⟨r, rfl⟩ := exists_add_of_le ((succ_le _ _).mpr c1)
          have lr : r < leng u := by clear * - k; mo
          rcases hu.2.2 r lr with e | e
          · rw [U1 lr e] at c3; exact lt.ne' c3
          · obtain ⟨t, ht⟩ := exists_add_of_le e
            have lt' : t < r := by have := hu.2.1 r lr; rw [ht] at this; exact lt_of_add_lt_add_left this
            rw [U2 lr (lt'.trans lr) ht] at c3
            clear * - c3 lt; mo
        refine ⟨fun w0 => ?_, ly⟩
        subst w0
        rw [leng_nil] at ov
        exact ov y l (by clear * - ly; mo) c2 c3
      rcases hb with ⟨w0, rfl⟩ | ⟨w0, hb⟩
      · exact .inr ⟨fun p l c => (names l c.1).1 w0, rfl⟩
      · have lw := leng_pos w0
        have f0 : nth w 0 = 0 := by
          rcases hw.2.2 0 lw with e | e
          · exact e
          · have := hw.2.1 0 lw; rw [RCA0.add_zero] at this; exact absurd this (not_lt.mpr e)
        have g1 := R0 lw; have g2 := R1 lw f0
        rw [RCA0.add_zero] at g1 g2
        exact .inl ⟨E + 1 + leng u, by clear * - le lw; mo, ⟨⟨by clear * -; mo, g1, by rw [g2, nE]⟩, fun y l c => (names l c).2⟩, hb⟩

/-- **From the rows of the word of the notation x the tree of x is read.** -/
theorem lw_read (nl : Nlt T) (hx : NF x) (H : Lw T (pwW x) E v) (h : 𝔐.N) : Lr T (pwW x) E h (lam x) := by
  refine strong3 (R := fun x E v => NF x → Lw T (pwW x) E v → Lr T (pwW x) E h (lam x)) (by simp only [Lr, ne_eq]; rdd [sig_nf.ap1, sig_Lw.ap4, sig_Rd.ap4, fn_pwW.app1, fn_lam.app1, Fn.atom]) (fun x ih E v hx H => ?_) x E v hx H
  rcases nf_iff.mp hx with rfl | ⟨e, h1, h2, -⟩
  · exact .inl ⟨pwW_zero, lam_zero⟩
  have x0 : x ≠ 0 := by rw [e]; exact om_ne _ _ _
  obtain ⟨a1, -⟩ := pwW_spec h1; obtain ⟨b1, -⟩ := pwW_spec h2
  have a2 : Pu (cons 0 (whi (pwW (ex x)))) := (raise_spec a1).1
  let W (k : 𝔐.N) : 𝔐.N := wjoin thr (cps (cons 0 (whi (pwW (ex x)))) k) (pwW (re x))
  have fW : Fn fun v : Fin 1 → 𝔐.N => W (v 0) := by simp only [W]; tdd [fn_wjoin.app3, fn_cps.app2]
  have W0 : W 0 = pwW (re x) := by simp only [W]; rw [cps_zero, join_nil b1.1]
  have Ws (k : 𝔐.N) : W (k + 1) = wjoin thr (cons 0 (whi (pwW (ex x)))) (W k) := cps_front a2.1 b1.1 k
  have pW (k : 𝔐.N) : Pu (W k) := by
    refine strong1 (R := fun k => Pu (W k)) (by rdd [sig_pu.ap1, fW.app1]) (fun k ih => ?_) k
    rcases zero_or_succ k with rfl | ⟨k, rfl⟩
    · rw [W0]; exact b1
    · rw [Ws]; exact pu_join a2 (ih k (lt_succ_self k))
  have key : ∀ k E : 𝔐.N, Lw T (W k) E v → Lr T (W k) E h (itl (lam (ex x)) (lam (re x)) k) := by
    refine strong2 (by simp only [Lr, ne_eq]; rdd [sig_Lw.ap4, sig_Rd.ap4, fW.app1, fn_itl.app3, Fn.atom]) fun k ih' E H => ?_
    rcases zero_or_succ k with rfl | ⟨k, rfl⟩
    · rw [W0] at H ⊢; rw [itl_zero]; exact ih _ (re_lt x0) E v h2 H
    · rw [Ws] at H ⊢
      obtain ⟨c1, c2, c3⟩ := lw_step (h := h) (a := lam (ex x)) (b := itl (lam (ex x)) (lam (re x)) k) nl a1 (pW k) H
      rw [itl_succ]
      exact .inr ⟨by rw [wjoin, app_cons]; exact cons_ne _ _, c3 (ih _ (ex_lt x0) _ _ h1 c1) (ih' k (lt_succ_self k) _ c2)⟩
  have e' : pwW x = W (co x + 1) := by conv_lhs => rw [e, pwW_om]
  rw [e'] at H ⊢; rw [lam_ne x0]; exact key _ _ H
end

end LogicUnity.CrossRepo.WeakBase.Rcm
