import LogicUnity.CrossRepo.RoadWeakBaseFnfPow

/-!
# WEAK BASE, the system PAT: the size of the trees in the reduction, in every model of RCA₀

Three measures of a closed tree T. None of them looks at the cut formulas.
* `lD T`: the largest code of a derivation at a leaf. `lR T`: the largest number in an assignment at a leaf. `wg T`: the weight; `sL d ρ` has weight d, `sR T` one more than T, `sK C T U` the sum of both.
* **`step_wg`**: let V = (R + 2)^D, for a tree with `lD T ≤ D` and `lR T ≤ R`. Each premise `ch m T` with m ≤ V has `lD ≤ D` and `lR ≤ V`. Its weight is at most wg T + V·D if the last rule is no
  repetition, and at most 2·(wg T + V·D + 1) in all cases.
* **`seq_wg`**: along T, ch 0 T, ch 0 (ch 0 T), … the weight of the tree number i, plus c, is at most 2^(k^(i+1)), for k ≥ 2·D + 3 and k ≥ wg T + c and a T with `lR T = 0`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Fnf
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The measures -/

/-- One step of the recursions: the value at a leaf, and the operations for the two inner nodes. -/
noncomputable def msT (l r : 𝔐.N → 𝔐.N) (k : 𝔐.N → 𝔐.N → 𝔐.N) (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 then l x else if hd x = L 1 then r (N (q4 x)) else k (N (q4 x)) (N (q5 x))
theorem ms_ex {l r : 𝔐.N → 𝔐.N} {k : 𝔐.N → 𝔐.N → 𝔐.N} (hl : Fn fun v : Fin 1 → 𝔐.N => l (v 0)) (hr : Fn fun v : Fin 1 → 𝔐.N => r (v 0)) (hk : Fn fun v : Fin 2 → 𝔐.N => k (v 0) (v 1)) :
    ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = msT l r k F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => msT l r k (fun y => ent s y) x) (by unfold msT; ddd [hl.app1, hr.app1, hk.app2])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold msT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
theorem lD_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = msT q4 id max F x := ms_ex (by ddd) (by simp only [id]; ddd) (Fn.max (.var 0) (.var 1))
theorem lR_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = msT (fun x => mx (q5 x)) id max F x := ms_ex (by ddd [fn_mx.app1]) (by simp only [id]; ddd) (Fn.max (.var 0) (.var 1))
theorem wg_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = msT q4 (· + 1) (· + ·) F x := ms_ex (by ddd) (by ddd) (by ddd)
/-- **The largest derivation at a leaf.** -/
noncomputable def lD (T : 𝔐.N) : 𝔐.N := lD_ex.choose T
/-- **The largest number in an assignment at a leaf.** -/
noncomputable def lR (T : 𝔐.N) : 𝔐.N := lR_ex.choose T
/-- **The weight.** -/
noncomputable def wg (T : 𝔐.N) : 𝔐.N := wg_ex.choose T
theorem fn_lD : Fn fun v : Fin 1 → 𝔐.N => lD (v 0) := lD_ex.choose_spec.1
theorem fn_lR : Fn fun v : Fin 1 → 𝔐.N => lR (v 0) := lR_ex.choose_spec.1
theorem fn_wg : Fn fun v : Fin 1 → 𝔐.N => wg (v 0) := wg_ex.choose_spec.1
section
variable (C T U d ρ : 𝔐.N)
@[simp] theorem lD_L : lD (sL d ρ) = d := by rw [lD, lD_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem lD_R : lD (sR T) = lD T := by rw [lD, lD_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp [lD]
@[simp] theorem lD_K : lD (sK C T U) = max (lD T) (lD U) := by rw [lD, lD_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp [lD]
@[simp] theorem lR_L : lR (sL d ρ) = mx ρ := by rw [lR, lR_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem lR_R : lR (sR T) = lR T := by rw [lR, lR_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp [lR]
@[simp] theorem lR_K : lR (sK C T U) = max (lR T) (lR U) := by rw [lR, lR_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp [lR]
@[simp] theorem wg_L : wg (sL d ρ) = d := by rw [wg, wg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem wg_R : wg (sR T) = wg T + 1 := by rw [wg, wg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp [wg]
@[simp] theorem wg_K : wg (sK C T U) = wg T + wg U := by rw [wg, wg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp [wg]
end

/-! ### The sizes in a derivation -/

theorem cons_ge (x y : 𝔐.N) : x + y ≤ cons x y := by
  refine le_trans ?_ (show pair x y ≤ cons x y from le_self_add)
  unfold pair
  rcases zero_or_succ (x + y) with h | ⟨z, h⟩
  · rw [h]; exact zero_le
  · rw [h]; exact (le_iff _ _).mpr ⟨z * (z + 1) + x, by ring⟩
theorem dn_ge (j : ℕ) (a b c d e : 𝔐.N) : d + e ≤ dn j a b c d e ∧ c ≤ dn j a b c d e ∧ b ≤ dn j a b c d e ∧ a ≤ dn j a b c d e := by
  have h0 := cons_ge d e
  have h1 := cons_ge c (cons d e)
  have h2 := cons_ge b (cons c (cons d e))
  have h3 := cons_ge a (cons b (cons c (cons d e)))
  have h4 := cons_ge (L j) (cons a (cons b (cons c (cons d e))))
  have k3 := le_add_self.trans h4
  have k2 := (le_add_self.trans h3).trans k3
  have k1 := (le_add_self.trans h2).trans k2
  exact ⟨(h0.trans (le_add_self.trans h1)).trans k1, (le_self_add.trans h1).trans k1, (le_self_add.trans h2).trans k2, (le_self_add.trans h3).trans k3⟩

/-! ### One step -/

section
variable {D R d ρ T : 𝔐.N}
/-- R ≤ V. -/
theorem le_V (hD : 1 ≤ D) (R : 𝔐.N) : R + (1 + 1) ≤ pw (R + (1 + 1)) D := (pw_one _).symm.le.trans (pw_le (le_self_add.trans le_add_self) hD)
/-- The value of a term of a leaf is at most V. -/
theorem ev_V {t : 𝔐.N} (h : Tm 0 t) (ht : t ≤ D) (hR : mx ρ ≤ R) : p1 (ev ρ t) ≤ pw (R + (1 + 1)) D :=
  (ev_le h).trans ((pw_base (add_le_add_left hR _) t).trans (pw_le (le_self_add.trans le_add_self) ht))

/-- **The chain of n cuts**, for n ≤ V. -/
theorem chn_wg {V : 𝔐.N} (hd : d ≠ 0) (hD : d ≤ D) (hR : mx ρ ≤ V) (n : 𝔐.N) (hn : n ≤ V) : lD (chn d ρ n) ≤ D ∧ lR (chn d ρ n) ≤ V ∧ wg (chn d ρ n) ≤ d + n * D := by
  revert hn
  refine strong1 (R := fun n => n ≤ V → lD (chn d ρ n) ≤ D ∧ lR (chn d ρ n) ≤ V ∧ wg (chn d ρ n) ≤ d + n * D) (by ddd [fn_lD.app1, fn_lR.app1, fn_wg.app1, fn_chn.app3]) (fun n ih hn => ?_) n
  have h4 := (q4_lt hd).le
  have h5 := (q5_lt hd).le.trans hD
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [chn_zero, lD_L, lR_L, wg_L]; exact ⟨h4.trans hD, hR, h4.trans le_self_add⟩
  · have l := (lt_succ_self n).le.trans hn
    obtain ⟨a, b, c⟩ := ih n (lt_succ_self n) l
    rw [chn_succ, lD_K, lR_K, wg_K, lD_L, lR_L, wg_L, mx_upd]
    exact ⟨max_le a h5, max_le b (max_le l hR), (add_le_add c h5).trans_eq (by ring)⟩

/-- What holds of the premise number m. -/
def Sm (D R T m : 𝔐.N) : Prop := wt T ≤ pw (R + (1 + 1)) D ∧ lD (ch m T) ≤ D ∧ lR (ch m T) ≤ pw (R + (1 + 1)) D ∧
  (¬ kd T = L 3 → wg (ch m T) ≤ wg T + pw (R + (1 + 1)) D * D) ∧ wg (ch m T) ≤ (wg T + pw (R + (1 + 1)) D * D + 1) + (wg T + pw (R + (1 + 1)) D * D + 1)
theorem sm_of {m : 𝔐.N} (h1 : wt T ≤ pw (R + (1 + 1)) D) (h2 : lD (ch m T) ≤ D) (h3 : lR (ch m T) ≤ pw (R + (1 + 1)) D) (h4 : wg (ch m T) ≤ wg T + pw (R + (1 + 1)) D * D) : Sm D R T m :=
  ⟨h1, h2, h3, fun _ => h4, h4.trans (le_self_add.trans le_self_add)⟩

/-- The step at a leaf, for any V that bounds the values of the terms. -/
theorem step_wgV {V : 𝔐.N} (h : Der d) (hD : d ≤ D) (rV : mx ρ ≤ V) (V1 : 1 ≤ V) (hev : ∀ t, Tm 0 t → t ≤ D → p1 (ev ρ t) ≤ V) {m : 𝔐.N} (hm : m ≤ V) :
    wt (sL d ρ) ≤ V ∧ lD (chL m d ρ) ≤ D ∧ lR (chL m d ρ) ≤ V ∧ wg (chL m d ρ) ≤ d + V * D := by
  have d0 : d ≠ 0 := by rintro rfl; exact derT_zero (der_iff.mp h)
  have H := hdr_L (d := d) (ρ := ρ)
  have h4 := (q4_lt d0).le
  have h5 := (q5_lt d0).le
  have one (σ : 𝔐.N) (hσ : mx σ ≤ V) {e : 𝔐.N} (he : e ≤ d) : lD (sL e σ) ≤ D ∧ lR (sL e σ) ≤ V ∧ wg (sL e σ) ≤ d + V * D := by
    rw [lD_L, lR_L, wg_L]; exact ⟨he.trans hD, hσ, he.trans le_self_add⟩
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ <;>
    simp only [hdL, hd_dn, L_inj, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn, chL] at H h4 h5 ⊢ <;> norm_num at H <;> obtain ⟨-, -, H3⟩ := hdr_tri H <;> rw [H3]
  · refine ⟨zero_le, ?_⟩; norm_num only [if_false]; exact one ρ rV h4
  · refine ⟨?_, ?_⟩
    · rcases (der_or.mp h).1 with h | h <;> rw [h]; exacts [zero_le, V1]
    · norm_num only [if_false]; exact one ρ rV h4
  · refine ⟨zero_le, ?_⟩; simp only [if_true]; split_ifs; exacts [one ρ rV h4, one ρ rV h5]
  · refine ⟨hev t (der_ex.mp h).2.1 ((dn_ge _ _ _ _ _ _).2.2.1.trans hD), ?_⟩; norm_num only [if_false]; exact one ρ rV h4
  · refine ⟨zero_le, ?_⟩; norm_num only [if_false, if_true]; exact one _ (by rw [mx_upd]; exact max_le hm rV) h4
  · refine ⟨zero_le, ?_⟩; norm_num only [if_false, if_true]
    have v := hev t (der_ind.mp h).2.1 ((dn_ge _ _ _ _ _ _).2.1.trans hD)
    obtain ⟨a, b, c⟩ := chn_wg d0 hD rV _ v
    exact ⟨a, b, c.trans (add_le_add_right (mul_le _ _ _ _ v le_rfl) _)⟩
  · refine ⟨zero_le, ?_⟩; norm_num only [if_false, if_true]
    rw [lD_K, lR_K, wg_K, lD_L, lR_L, wg_L, lD_L, lR_L, wg_L]
    exact ⟨max_le (h4.trans hD) (h5.trans hD), max_le rV rV, (dn_ge _ _ _ _ _ _).1.trans le_self_add⟩
/-- **The step at a leaf.** -/
theorem step_wgL (h : Der d) (hD : d ≤ D) (hR : mx ρ ≤ R) {m : 𝔐.N} (hm : m ≤ pw (R + (1 + 1)) D) : Sm D R (sL d ρ) m := by
  have D1 : 1 ≤ D := (one_le_of (by rintro rfl; exact derT_zero (der_iff.mp h))).trans hD
  have hV := le_V D1 R
  obtain ⟨a, b, c, e⟩ := step_wgV h hD (hR.trans (le_self_add.trans hV)) ((le_self_add.trans le_add_self).trans hV) (fun t h1 h2 => ev_V h1 h2 hR) hm
  exact sm_of a (by rw [ch_L]; exact b) (by rw [ch_L]; exact c) (by rw [ch_L, wg_L]; exact e)

/-- **The step.** Each premise with a number m ≤ V keeps the bound D for the derivations, gets the bound V for the numbers, and its weight is at most wg T + V·D, or twice that and 2 after a repetition. -/
theorem step_wg (D R T m : 𝔐.N) : Gd T → lD T ≤ D → lR T ≤ R → m ≤ pw (R + (1 + 1)) D → 1 ≤ D → Sm D R T m := by
  refine strong2 (R := fun T m => Gd T → lD T ≤ D → lR T ≤ R → m ≤ pw (R + (1 + 1)) D → 1 ≤ D → Sm D R T m)
    (by unfold Sm; ddd [sig_gd.ap1, fn_lD.app1, fn_lR.app1, fn_wg.app1, fn_ch.app2, fn_wt.app1, fn_kd.app1]) (fun T ih m h hD hR hm D1 => ?_) T m
  have hV := le_V D1 R
  have rV : R ≤ pw (R + (1 + 1)) D := le_self_add.trans hV
  have V1 : 1 ≤ pw (R + (1 + 1)) D := (le_self_add.trans le_add_self).trans hV
  rcases gd_cases h with ⟨d, ρ, rfl⟩ | ⟨T, rfl⟩ | ⟨C, T, U, rfl⟩
  · rw [lD_L] at hD; rw [lR_L] at hR
    exact step_wgL (gd_L.mp h) hD hR hm
  · rw [lD_R] at hD; rw [lR_R] at hR
    have i m l := ih T (lt_R T) m (gd_R.mp h) hD hR l D1
    have H := hdr_R (T := T)
    by_cases c : kd T = L 4
    · -- the cut is doubled
      rw [if_pos c] at H
      obtain ⟨H1, -, H3⟩ := hdr_tri H
      obtain ⟨-, a1, a2, a3, -⟩ := i 0 zero_le
      obtain ⟨-, b1, b2, b3, -⟩ := i 1 V1
      have n : ¬ kd T = L 3 := by rw [c]; simp
      unfold Sm
      rw [ch_R, if_pos c, lD_K, lR_K, wg_K, lD_R, lD_R, lR_R, lR_R, wg_R, wg_R, wg_R, H3, H1]
      refine ⟨zero_le, max_le a1 b1, max_le a2 b2, fun k => absurd rfl k, ?_⟩
      have a := a3 n; have b := b3 n
      exact add_le_add ((add_le_add_left a 1).trans ((lt_succ_self _).le.trans_eq (by ring))) ((add_le_add_left b 1).trans ((lt_succ_self _).le.trans_eq (by ring)))
    · rw [if_neg c] at H
      obtain ⟨H1, -, H3⟩ := hdr_same H
      obtain ⟨a0, a1, a2, a3, a4⟩ := i m hm
      unfold Sm
      rw [ch_R, if_neg c, lD_R, lR_R, wg_R, wg_R, H3, H1]
      refine ⟨a0, a1, a2, fun k => (add_le_add_left (a3 k) 1).trans_eq (by ring), (add_le_add_left a4 1).trans ((lt_succ_self _).le.trans_eq (by ring))⟩
  · rw [lD_K] at hD; rw [lR_K] at hR
    obtain ⟨gT, gU⟩ := gd_K.mp h
    have dT := (le_max_left _ _).trans hD
    have dU := (le_max_right _ _).trans hD
    have rT := (le_max_left _ _).trans hR
    have rU := (le_max_right _ _).trans hR
    have i m l := ih T (lt_K C T U).1 m gT dT rT l D1
    have j m l := ih U (lt_K C T U).2 m gU dU rU l D1
    have H := hdr_K (C := C) (T := T) (U := U)
    have K := ch_K (C := C) (T := T) (U := U) (m := m)
    -- from a premise of U, and from a premise of T
    have right {w : 𝔐.N} (l : w ≤ pw (R + (1 + 1)) D) (s : Sm D R U w) : lD (sK C T (ch w U)) ≤ D ∧ lR (sK C T (ch w U)) ≤ pw (R + (1 + 1)) D ∧ (¬ kd U = L 3 → wg (sK C T (ch w U)) ≤ wg (sK C T U) + pw (R + (1 + 1)) D * D) ∧
        wg (sK C T (ch w U)) ≤ (wg (sK C T U) + pw (R + (1 + 1)) D * D + 1) + (wg (sK C T U) + pw (R + (1 + 1)) D * D + 1) := by
      obtain ⟨-, a1, a2, a3, a4⟩ := s
      rw [lD_K, lR_K, wg_K, wg_K]
      refine ⟨max_le dT a1, max_le (rT.trans rV) a2, fun k => (add_le_add_right (a3 k) _).trans_eq (by ring), (add_le_add_right a4 _).trans ?_⟩
      exact (le_iff _ _).mpr ⟨wg T, by ring⟩
    have left {w : 𝔐.N} (l : w ≤ pw (R + (1 + 1)) D) (s : Sm D R T w) : lD (sK C (ch w T) U) ≤ D ∧ lR (sK C (ch w T) U) ≤ pw (R + (1 + 1)) D ∧ (¬ kd T = L 3 → wg (sK C (ch w T) U) ≤ wg (sK C T U) + pw (R + (1 + 1)) D * D) ∧
        wg (sK C (ch w T) U) ≤ (wg (sK C T U) + pw (R + (1 + 1)) D * D + 1) + (wg (sK C T U) + pw (R + (1 + 1)) D * D + 1) := by
      obtain ⟨-, a1, a2, a3, a4⟩ := s
      rw [lD_K, lR_K, wg_K, wg_K]
      refine ⟨max_le a1 dU, max_le a2 (rU.trans rV), fun k => (add_le_add_left (a3 k) _).trans_eq (by ring), (add_le_add_left a4 _).trans ?_⟩
      exact (le_iff _ _).mpr ⟨wg U, by ring⟩
    by_cases c : Hit (hdr T) C
    · rw [if_pos c] at H K
      by_cases c0 : kd T = L 0
      · rw [if_pos c0] at H K
        obtain ⟨-, -, H3⟩ := hdr_tri H
        refine sm_of (by rw [H3]; exact zero_le) (by rw [K]; exact dU) (by rw [K]; exact rU.trans rV) ?_
        rw [K, wg_K]; exact le_add_self.trans le_self_add
      rw [if_neg c0] at H K
      by_cases c' : Hit (hdr U) (ng C)
      · rw [if_pos c'] at H K
        obtain ⟨-, -, H3⟩ := hdr_tri H
        have hw : wit T U ≤ pw (R + (1 + 1)) D := by unfold wit; split_ifs; exacts [(i 0 zero_le).1, (j 0 zero_le).1]
        have no {x : 𝔐.N} (g : fst x = L 0 ∨ fst x = L 1 ∨ fst x = L 2) : ¬ fst x = L 3 := by rcases g with g | g | g <;> (rw [g]; simp)
        by_cases m0 : m = 0
        · rw [if_pos m0] at K
          obtain ⟨b1, b2, b3, -⟩ := left hw (i _ hw)
          exact sm_of (by rw [H3]; exact zero_le) (by rw [K]; exact b1) (by rw [K]; exact b2) (by rw [K]; exact b3 (no c.1))
        · rw [if_neg m0] at K
          obtain ⟨b1, b2, b3, -⟩ := right hw (j _ hw)
          exact sm_of (by rw [H3]; exact zero_le) (by rw [K]; exact b1) (by rw [K]; exact b2) (by rw [K]; exact b3 (no c'.1))
      · rw [if_neg c'] at H K
        obtain ⟨H1, -, H3⟩ := hdr_same H
        unfold Sm; rw [H1, H3, K]
        exact ⟨(j m hm).1, right hm (j m hm)⟩
    · rw [if_neg c] at H K
      obtain ⟨H1, -, H3⟩ := hdr_same H
      unfold Sm; rw [H1, H3, K]
      exact ⟨(i m hm).1, left hm (i m hm)⟩
end

/-! ### Along the sequence -/

/-- The arithmetic of one step: from a bound 2^a to a bound 2^(k·a). -/
theorem two_step {D R V a k s c : 𝔐.N} (D1 : 1 ≤ D) (a1 : 1 ≤ a) (hk : D + D + (1 + 1 + 1) ≤ k) (hR : R + (1 + 1) ≤ pw (1 + 1) a) (hV : V = pw (R + (1 + 1)) D) (hs : s + c ≤ pw (1 + 1) a) :
    V + (1 + 1) ≤ pw (1 + 1) (k * a) ∧ (s + V * D + 1) + (s + V * D + 1) + c ≤ pw (1 + 1) (k * a) := by
  have T : (1 : 𝔐.N) + 1 ≤ 1 + 1 := le_rfl
  have T1 : (1 : 𝔐.N) ≤ 1 + 1 := le_self_add
  have v : V ≤ pw (1 + 1) (a * D) := by rw [hV, ← pw_mul]; exact pw_base hR D
  -- all parts are at most P = 2^(a·D + D)
  have p1 : 1 ≤ pw (1 + 1) (a * D + D) := one_le_pw T1 _
  have aD : a ≤ a * D + D := ((mul_one a).symm.le.trans (mul_le _ _ _ _ le_rfl D1)).trans le_self_add
  have p2 : s + c ≤ pw (1 + 1) (a * D + D) := hs.trans (pw_le T1 aD)
  have p3 : V * D ≤ pw (1 + 1) (a * D + D) := by rw [pw_add]; exact mul_le _ _ _ _ v (le_self_add.trans (lt_pw T D))
  have p4 : V ≤ pw (1 + 1) (a * D + D) := v.trans (pw_le T1 le_self_add)
  have e : a * D + D + (1 + 1 + 1) ≤ k * a := by
    refine le_trans ?_ (mul_le _ _ _ _ hk (le_refl a))
    have x : D ≤ D * a := (mul_one D).symm.le.trans (mul_le _ _ _ _ le_rfl a1)
    calc a * D + D + (1 + 1 + 1) ≤ a * D + D * a + (a + a + a) := add_le_add (add_le_add_right x _) (add_le_add (add_le_add a1 a1) a1)
      _ = _ := by ring
  have q : pw (1 + 1) (a * D + D) * ((1 + 1) * (1 + 1) * (1 + 1)) ≤ pw (1 + 1) (k * a) := by
    refine le_trans (le_of_eq ?_) (pw_le T1 e)
    rw [pw_add (1 + 1) _ (1 + 1 + 1), pw_succ, pw_succ, pw_one]
  generalize pw (1 + 1) (a * D + D) = P at *
  constructor
  · refine le_trans ?_ q
    calc V + (1 + 1) ≤ P + (P + P) := add_le_add p4 (add_le_add p1 p1)
      _ ≤ _ := (le_iff _ _).mpr ⟨P + P + P + P + P, by ring⟩
  · refine le_trans ?_ q
    calc (s + V * D + 1) + (s + V * D + 1) + c ≤ (s + c + V * D + 1) + (s + c + V * D + 1) := (le_iff _ _).mpr ⟨c, by ring⟩
      _ ≤ (P + P + P) + (P + P + P) := add_le_add (add_le_add (add_le_add p2 p3) p1) (add_le_add (add_le_add p2 p3) p1)
      _ ≤ _ := (le_iff _ _).mpr ⟨P + P, by ring⟩

/-- **The weight along the sequence of the reductions**: the tree number i has at most the weight 2^(k^(i+1)). F is the sequence, and each of its trees is closed. -/
theorem seq_wg {F : 𝔐.N → 𝔐.N} (hF : Fn fun v : Fin 1 → 𝔐.N => F (v 0)) (Fs : ∀ i, F (i + 1) = ch 0 (F i)) (hG : ∀ i, Gd (F i)) {D k c : 𝔐.N} (D1 : 1 ≤ D) (h1 : lD (F 0) ≤ D) (h2 : lR (F 0) = 0)
    (hk : D + D + (1 + 1 + 1) ≤ k) (hc : wg (F 0) + c ≤ k) (i : 𝔐.N) : wg (F i) + c ≤ pw (1 + 1) (pw k (i + 1)) := by
  have T : (1 : 𝔐.N) + 1 ≤ 1 + 1 := le_rfl
  have k2 : 1 + 1 ≤ k := ((le_self_add : (1 : 𝔐.N) + 1 ≤ 1 + 1 + 1).trans le_add_self).trans hk
  have k1 : 1 ≤ k := le_self_add.trans k2
  suffices lD (F i) ≤ D ∧ lR (F i) + (1 + 1) ≤ pw (1 + 1) (pw k (i + 1)) ∧ wg (F i) + c ≤ pw (1 + 1) (pw k (i + 1)) from this.2.2
  refine strong1 (R := fun i => lD (F i) ≤ D ∧ lR (F i) + (1 + 1) ≤ pw (1 + 1) (pw k (i + 1)) ∧ wg (F i) + c ≤ pw (1 + 1) (pw k (i + 1)))
    (by ddd [fn_lD.app1, fn_lR.app1, fn_wg.app1, fn_pw.app2, hF.app1]) (fun i ih => ?_) i
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [_root_.zero_add, pw_one, h2, _root_.zero_add]
    have := le_self_add.trans (lt_pw T k)
    exact ⟨h1, k2.trans this, hc.trans this⟩
  · obtain ⟨a, b, e⟩ := ih i (lt_succ_self i)
    obtain ⟨-, s1, s2, -, s3⟩ := step_wg D (lR (F i)) (F i) 0 (hG i) a le_rfl zero_le D1
    obtain ⟨t1, t2⟩ := two_step D1 (one_le_pw k1 (i + 1)) hk b rfl e
    rw [Fs, pw_succ k (i + 1), mul_comm (pw k (i + 1)) k]
    exact ⟨s1, (add_le_add_left s2 _).trans t1, (add_le_add_left s3 c).trans t2⟩
end LogicUnity.CrossRepo.WeakBase.Fnf
