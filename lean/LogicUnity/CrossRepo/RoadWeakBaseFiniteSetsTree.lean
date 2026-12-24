import LogicUnity.CrossRepo.RoadWeakBaseFiniteSetsCode

/-!
# WEAK BASE, the system S with set variables: the size of the trees in the reduction, in every model of RCA₀

Three measures of a closed tree T, upper or lower.
* `lD T`: the largest code of a derivation at a leaf. `lR T`: the largest number in an assignment at a leaf; it bounds also the codes of the values of set variables. `wg T`: the weight. A leaf `sL d ρ` has weight d, `sR` and `sE` add 1,
  a cut adds the rank of its formula, C, ¬C has 2·fr C + 2.
* **`step_wg`**: let V = (R + c₀)^(32^D), for a tree with `lD T ≤ D` and `lR T ≤ R`. Each premise `ch m T` with m ≤ V has `lD ≤ D` and `lR ≤ V`. Its weight is at most wg T + bd if the last rule is no repetition, and at most
  4·(wg T + bd) in all cases, bd = (V + D + 2)(V + 2). The rank of a cut formula is at most wg T + V; this bounds the number of new nodes `sR` at the step of `sE` below a cut.
* **`seq_wg`**: along T, ch 0 T, … three times the weight of the tree number i is at most 2^(k^(i+1)), for one k. This is a bound of the same form as for PAT.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts.Fns
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gts RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_zero pw_succ pw_one pw_add pw_mul one_le_pw pw_le pw_base pw_room lt_pw mx fn_mx mx_zero mx_upd dn_ge)
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The measures -/

/-- One step of the recursions: at a leaf, at `sR` and `sE`, at a cut, at C, ¬C and at its premise. -/
noncomputable def msT (l r : 𝔐.N → 𝔐.N) (k : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N) (i : 𝔐.N → 𝔐.N) (j : 𝔐.N → 𝔐.N → 𝔐.N) (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 then l x else if hd x = L 1 ∨ hd x = L 3 then r (N (q4 x)) else if hd x = L 4 then i (q1 x) else if hd x = L 5 then j (q1 x) (q2 x) else k (q1 x) (N (q4 x)) (N (q5 x))
theorem ms_ex {l r i : 𝔐.N → 𝔐.N} {k : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} {j : 𝔐.N → 𝔐.N → 𝔐.N} (hl : Fn fun v : Fin 1 → 𝔐.N => l (v 0)) (hr : Fn fun v : Fin 1 → 𝔐.N => r (v 0)) (hk : Fn fun v : Fin 3 → 𝔐.N => k (v 0) (v 1) (v 2))
    (hi : Fn fun v : Fin 1 → 𝔐.N => i (v 0)) (hj : Fn fun v : Fin 2 → 𝔐.N => j (v 0) (v 1)) :
    ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = msT l r k i j F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => msT l r k i j (fun y => ent s y) x) (by unfold msT; ddd [hl.app1, hr.app1, hk.app3, hi.app1, hj.app2])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold msT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
theorem lD_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = msT q4 id (fun _ => max) (fun _ => 0) (fun _ _ => 0) F x :=
  ms_ex (by ddd) (by simp only [id]; ddd) (Fn.max (.var 1) (.var 2)) (by ddd) (by ddd)
theorem lR_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = msT (fun x => mx (q5 x)) id (fun _ => max) (fun _ => 0) (fun _ m => m) F x :=
  ms_ex (by ddd [fn_mx.app1]) (by simp only [id]; ddd) (Fn.max (.var 1) (.var 2)) (by ddd) (by ddd)
theorem wg_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = msT q4 (· + 1) (fun C a b => a + b + fr C) (fun C => fr C + fr C + (1 + 1)) (fun C _ => fr C + fr C + 1) F x :=
  ms_ex (by ddd) (by ddd) (by ddd [fn_fr.app1]) (by ddd [fn_fr.app1]) (by ddd [fn_fr.app1])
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
variable (C T U d ρ m : 𝔐.N)
@[simp] theorem lD_L : lD (sL d ρ) = d := by rw [lD, lD_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem lD_R : lD (sR T) = lD T := by rw [lD, lD_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp [lD]
@[simp] theorem lD_E : lD (sE T) = lD T := by rw [lD, lD_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp [lD]
@[simp] theorem lD_I : lD (sI C) = 0 := by rw [lD, lD_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem lD_J : lD (sJ C m) = 0 := by rw [lD, lD_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem lD_K : lD (sK C T U) = max (lD T) (lD U) := by rw [lD, lD_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp [lD]
@[simp] theorem lR_L : lR (sL d ρ) = mx ρ := by rw [lR, lR_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem lR_R : lR (sR T) = lR T := by rw [lR, lR_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp [lR]
@[simp] theorem lR_E : lR (sE T) = lR T := by rw [lR, lR_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp [lR]
@[simp] theorem lR_I : lR (sI C) = 0 := by rw [lR, lR_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem lR_J : lR (sJ C m) = m := by rw [lR, lR_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem lR_K : lR (sK C T U) = max (lR T) (lR U) := by rw [lR, lR_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp [lR]
@[simp] theorem wg_L : wg (sL d ρ) = d := by rw [wg, wg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem wg_R : wg (sR T) = wg T + 1 := by rw [wg, wg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp [wg]
@[simp] theorem wg_E : wg (sE T) = wg T + 1 := by rw [wg, wg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp [wg]
@[simp] theorem wg_I : wg (sI C) = fr C + fr C + (1 + 1) := by rw [wg, wg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem wg_J : wg (sJ C m) = fr C + fr C + 1 := by rw [wg, wg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem wg_K : wg (sK C T U) = wg T + wg U + fr C := by rw [wg, wg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp [wg]
/-- The node `sR` taken n times adds n to the weight. -/
theorem ms_Rn (n : 𝔐.N) : lD (Rn T n) = lD T ∧ lR (Rn T n) = lR T ∧ wg (Rn T n) = wg T + n := by
  refine strong1 (R := fun n => lD (Rn T n) = lD T ∧ lR (Rn T n) = lR T ∧ wg (Rn T n) = wg T + n) (by ddd [fn_Rn.app2, fn_lD.app1, fn_lR.app1, fn_wg.app1]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [rn_zero, _root_.add_zero]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨a, b, c⟩ := ih n (lt_succ_self n)
    rw [rn_succ, lD_R, lR_R, wg_R, a, b, c, add_assoc]; exact ⟨rfl, rfl, rfl⟩
end

/-! ### One step -/

/-- What one step may add. -/
noncomputable def bd (V D : 𝔐.N) : 𝔐.N := (V + D + (1 + 1)) * (V + (1 + 1))
theorem fn_bd : Fn fun v : Fin 2 → 𝔐.N => bd (v 0) (v 1) := by unfold bd; rdd
/-- The bound for the values. -/
noncomputable def VV (D R : 𝔐.N) : 𝔐.N := pw (R + cz) (pw bB D)
section
variable {V D R d ρ T U C w : 𝔐.N}
theorem bd_V (V D : 𝔐.N) : V + V + (1 + 1 + 1 + 1) ≤ bd V D := (le_iff _ _).mpr ⟨V * V + D * V + V + V + D + D, by unfold bd; ring⟩
theorem bd_n (hw : w ≤ V) (hd : d ≤ D) : w * (d + V) ≤ bd V D := by
  refine (mul_le _ _ _ _ hw (add_le_add hd le_rfl)).trans ((le_iff _ _).mpr ⟨(1 + 1) * V + (1 + 1) * D + (1 + 1) * V + (1 + 1 + 1 + 1), by unfold bd; ring⟩)
theorem V_bd (V D : 𝔐.N) : V ≤ bd V D := (le_self_add.trans le_self_add).trans (bd_V V D)
theorem oneR (R : 𝔐.N) : 1 + 1 ≤ R + cz := ((le_self_add : (1 : 𝔐.N) + 1 ≤ 1 + 1 + 1).trans le_add_self).trans le_add_self
theorem oneB : (1 : 𝔐.N) + 1 ≤ bB := (le_iff _ _).mpr ⟨(1 + 1) * ((1 + 1) * ((1 + 1) * (1 + 1) + (1 + 1) + 1)) + (1 + 1), by unfold bB; ring⟩
/-- R + c₀ and D are at most V. -/
theorem le_VV (D R : 𝔐.N) : R + cz ≤ VV D R ∧ D ≤ VV D R := by
  have a := le_self_add.trans (oneR R)
  have b := one_le_pw (le_self_add.trans oneB) D
  exact ⟨(pw_one _).symm.le.trans (pw_le a b), (le_self_add.trans (lt_pw oneB D)).trans (le_self_add.trans (lt_pw (oneR R) _))⟩
/-- The values of the parts of a leaf are at most V. -/
theorem ev_VV {x : 𝔐.N} (hx : x ≤ D) (hR : mx ρ ≤ R) : ev ρ x ≤ VV D R :=
  (ev_leS ρ x).trans ((pw_base (add_le_add_left hR _) _).trans (pw_le (le_self_add.trans (oneR R)) (pw_le (le_self_add.trans oneB) hx)))
theorem p1_le (x : 𝔐.N) : Gtz.p1 x ≤ x := (hd_le _).trans (tl_le _)

/-- **The chain of n cuts**, for n ≤ V. -/
theorem chn_wg (hd : d ≠ 0) (hD : d ≤ D) (hR : mx ρ ≤ V) (hA : fr (ev ρ (q1 d)) ≤ V) (n : 𝔐.N) (hn : n ≤ V) : lD (chn d ρ n) ≤ D ∧ lR (chn d ρ n) ≤ V ∧ wg (chn d ρ n) ≤ d + n * (d + V) := by
  revert hn
  refine strong1 (R := fun n => n ≤ V → lD (chn d ρ n) ≤ D ∧ lR (chn d ρ n) ≤ V ∧ wg (chn d ρ n) ≤ d + n * (d + V)) (by ddd [fn_lD.app1, fn_lR.app1, fn_wg.app1, fn_chn.app3]) (fun n ih hn => ?_) n
  have h4 := (q4_lt hd).le
  have h5 := (q5_lt hd).le
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [chn_zero, lD_L, lR_L, wg_L]; exact ⟨h4.trans hD, hR, h4.trans le_self_add⟩
  · have l := (lt_succ_self n).le.trans hn
    obtain ⟨a, b, c⟩ := ih n (lt_succ_self n) l
    rw [chn_succ, lD_K, lR_K, wg_K, lD_L, lR_L, wg_L, mx_upd, fr_rep (fr_cst _)]
    exact ⟨max_le a (h5.trans hD), max_le b (max_le l hR), (add_le_add (add_le_add c h5) hA).trans_eq (by ring)⟩

/-- The bound after a repetition. -/
noncomputable def qd (X : 𝔐.N) : 𝔐.N := X + X + (X + X)
theorem qd_mono {X Y : 𝔐.N} (h : X ≤ Y) : qd X ≤ qd Y := add_le_add (add_le_add h h) (add_le_add h h)
theorem le_qd (X : 𝔐.N) : X ≤ qd X := le_self_add.trans le_self_add
/-- What holds of the last rule of T and of the premise number m. -/
def Sm (V D T m : 𝔐.N) : Prop := wt T ≤ V ∧ lD (ch m T) ≤ D ∧ lR (ch m T) ≤ V ∧ (¬ kd T = L 3 → wg (ch m T) ≤ wg T + bd V D) ∧ wg (ch m T) ≤ qd (wg T + bd V D) ∧ (kd T = L 4 → fr (pr T) ≤ wg T + V)
theorem sig_sm {a b c d : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) (hc : Fn c) (hd : Fn d) : Sig0 𝔐 fun v => Sm (a v) (b v) (c v) (d v) := by
  unfold Sm qd; ddd [fn_wt.app1, fn_lD.app1, fn_lR.app1, fn_ch.app2, fn_wg.app1, fn_kd.app1, fn_bd.app2, fn_fr.app1, fn_pr.app1]
theorem sm_of {m : 𝔐.N} (h1 : wt T ≤ V) (h2 : lD (ch m T) ≤ D) (h3 : lR (ch m T) ≤ V) (h4 : wg (ch m T) ≤ wg T + bd V D) (h5 : ¬ kd T = L 4) : Sm V D T m :=
  ⟨h1, h2, h3, fun _ => h4, h4.trans (le_qd _), fun k => absurd k h5⟩

/-- The step at a leaf with a derivation. -/
theorem step_wgL (h : Der d) (hD : d ≤ D) (hR : mx ρ ≤ R) {m : 𝔐.N} (hm : m ≤ VV D R) : Sm (VV D R) D (sL d ρ) m := by
  classical
  have d0 : d ≠ 0 := by rintro rfl; exact derT_zero (der_iff.mp h)
  have rV : mx ρ ≤ VV D R := hR.trans (le_self_add.trans (le_VV D R).1)
  have V1 : 1 ≤ VV D R := (le_self_add.trans (oneR R)).trans (le_VV D R).1
  have dV := (le_VV D R).2
  have hev {x : 𝔐.N} (l : x ≤ d) : ev ρ x ≤ VV D R := ev_VV (l.trans hD) hR
  generalize VV D R = V at *
  have H := hdr_L (d := d) (ρ := ρ)
  have h4 := (q4_lt d0).le
  have h5 := (q5_lt d0).le
  have one (σ : 𝔐.N) (hσ : mx σ ≤ V) {e : 𝔐.N} (he : e ≤ d) : lD (sL e σ) ≤ D ∧ lR (sL e σ) ≤ V ∧ wg (sL e σ) ≤ d + bd V D := by
    rw [lD_L, lR_L, wg_L]; exact ⟨he.trans hD, hσ, he.trans le_self_add⟩
  have P (x : 𝔐.N) (l : x ≤ d) : Gtz.p1 (ev ρ x) ≤ V := (p1_le _).trans (hev l)
  suffices ¬ kd (sL d ρ) = L 4 ∧ wt (sL d ρ) ≤ V ∧ lD (chL m d ρ) ≤ D ∧ lR (chL m d ρ) ≤ V ∧ wg (chL m d ρ) ≤ d + bd V D by
    obtain ⟨a, b, c, e, f⟩ := this
    exact sm_of b (by rwa [ch_L]) (by rwa [ch_L]) (by rwa [ch_L, wg_L]) a
  have k {i : ℕ} (hi : i ≠ 4) (e : kd (sL d ρ) = L i) : ¬ kd (sL d ρ) = L 4 := by rw [e]; exact one_ne' hi
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨s, t, Y, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ <;>
    simp only [hdL, hd_dn, L_inj, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn, chL] at H h4 h5 ⊢ <;> norm_num [-ev_Or, -ev_An, -ev_Ex, -ev_Al, -ev_Es, -ev_As, -ev_El, -ev_Nl, -ev_Ne, -ev_Cm, -lD_L, -lR_L, -wg_L, -lD_K, -lR_K, -wg_K, -lD_I, -lR_I, -wg_I] at H ⊢
  · obtain ⟨H1, -, H3⟩ := hdr_tri H
    rw [H3]; exact ⟨k (by norm_num) H1, zero_le, one ρ rV h4⟩
  · obtain ⟨H1, -, H3⟩ := hdr_tri H
    rw [H3]; exact ⟨k (by norm_num) H1, (dn_ge _ _ _ _ _ _).2.2.2.trans (hD.trans dV), one ρ rV h4⟩
  · obtain ⟨H1, -, H3⟩ := hdr_tri H
    rw [H3]; refine ⟨k (by norm_num) H1, zero_le, ?_⟩; split_ifs; exacts [one ρ rV h4, one ρ rV h5]
  · obtain ⟨H1, -, H3⟩ := hdr_tri H
    rw [H3]; exact ⟨k (by norm_num) H1, P _ (dn_ge _ _ _ _ _ _).2.2.1, one ρ rV h4⟩
  · obtain ⟨H1, -, H3⟩ := hdr_tri H
    rw [H3]; exact ⟨k (by norm_num) H1, zero_le, one _ (by rw [mx_upd]; exact max_le hm rV) h4⟩
  · obtain ⟨H1, -, H3⟩ := hdr_tri H
    rw [H3]; refine ⟨k (by norm_num) H1, zero_le, ?_⟩
    have v := P t (dn_ge _ _ _ _ _ _).2.1
    obtain ⟨a, b, c⟩ := chn_wg d0 hD rV (by rw [q1_dn]; exact (fr_le _).trans (hev (dn_ge _ _ _ _ _ _).2.2.2)) _ v
    exact ⟨a, b, c.trans (add_le_add_right (bd_n v hD) _)⟩
  · obtain ⟨H1, -, H3⟩ := hdr_tri H
    rw [H3]; refine ⟨k (by norm_num) H1, zero_le, ?_⟩
    rw [lD_K, lR_K, wg_K, lD_L, lR_L, wg_L, lD_L, lR_L, wg_L]
    exact ⟨max_le (h4.trans hD) (h5.trans hD), max_le rV rV, add_le_add (dn_ge _ _ _ _ _ _).1 (((fr_le _).trans (hev (dn_ge _ _ _ _ _ _).2.2.2)).trans (V_bd V D))⟩
  · have q : lD (sI (ev ρ (El t Y))) ≤ D ∧ lR (sI (ev ρ (El t Y))) ≤ V ∧ wg (sI (ev ρ (El t Y))) ≤ dXs s t Y + bd V D := by
      rw [lD_I, lR_I, wg_I]
      refine ⟨zero_le, zero_le, ?_⟩
      have f : fr (ev ρ (El t Y)) ≤ V + 1 := by rw [ev_El, fr_El]; exact add_le_add_left ((fr_le _).trans (hev (dn_ge _ _ _ _ _ _).2.1)) 1
      exact ((add_le_add_left (add_le_add f f) _).trans_eq (by ring)).trans ((bd_V V D).trans le_add_self)
    by_cases c : Tru (ev ρ (Ne' s t))
    · rw [if_pos c] at H; obtain ⟨H1, -, H3⟩ := hdr_tri H
      rw [H3]; exact ⟨k (by norm_num) H1, zero_le, q⟩
    · rw [if_neg c] at H; obtain ⟨H1, -, H3⟩ := hdr_tri H
      rw [H3]; exact ⟨k (by norm_num) H1, zero_le, q⟩
  · obtain ⟨H1, -, H3⟩ := hdr_tri H
    rw [H3]; exact ⟨k (by norm_num) H1, zero_le, one ρ rV h4⟩
  · obtain ⟨H1, -, H3⟩ := hdr_tri H
    rw [H3]; exact ⟨k (by norm_num) H1, zero_le, one ρ rV h4⟩
  · obtain ⟨H1, -, H3⟩ := hdr_tri H
    rw [H3]; exact ⟨k (by norm_num) H1, hev (dn_ge _ _ _ _ _ _).2.2.1, one ρ rV h4⟩
  · obtain ⟨H1, -, H3⟩ := hdr_tri H
    rw [H3]; exact ⟨k (by norm_num) H1, zero_le, one _ (by rw [mx_upd]; exact max_le hm rV) h4⟩
/-- The steps at C, ¬C and at its premise. -/
theorem step_wgI (h : Cl 0 0 C) {m : 𝔐.N} (hm : m ≤ V) : Sm V D (sI C) m := by
  classical
  have H := hdr_I (C := C)
  have f : fr (if Cj C then C else ng C) = fr C := by split_ifs; exacts [rfl, (w_ng _ _ _ h).2.2.2]
  have q : lD (ch m (sI C)) ≤ D ∧ lR (ch m (sI C)) ≤ V ∧ wg (ch m (sI C)) ≤ wg (sI C) + bd V D := by
    rw [ch_I, lD_J, lR_J, wg_J, wg_I, f]; exact ⟨zero_le, hm, (add_le_add_right le_self_add _).trans le_self_add⟩
  unfold hdI at H
  split_ifs at H <;> obtain ⟨H1, -, H3⟩ := hdr_tri H <;> exact sm_of (by rw [H3]; exact zero_le) q.1 q.2.1 q.2.2 (by rw [H1]; exact one_ne' (by norm_num))
theorem step_wgJ {c : 𝔐.N} (s : sh C = 0) (cj : Cj C) (hc : c ≤ V) (m : 𝔐.N) : Sm V D (sJ C c) m := by
  obtain ⟨H1, -, H3⟩ := hdr_tri (hdr_J (C := C) c)
  refine sm_of (by rw [H3]; exact hc) (by rw [ch_J, lD_I]; exact zero_le) (by rw [ch_J, lR_I]; exact zero_le) ?_ (by rw [H1]; exact one_ne' (by norm_num))
  rw [ch_J, wg_I, wg_J]
  have l := (lt_succ_le _ _).mp (add_lt_add_left (fr_sub (.inl cj) s c) 1)
  exact ((show fr (Sub C c) + fr (Sub C c) + (1 + 1) = (fr (Sub C c) + 1) + (fr (Sub C c) + 1) by ring).le.trans (add_le_add l l)).trans (le_self_add.trans le_self_add)

/-- The step at `sR`. -/
theorem step_wgR {m : 𝔐.N} (i : ∀ m, m ≤ V → Sm V D T m) (V1 : 1 ≤ V) (hm : m ≤ V) : Sm V D (sR T) m := by
  have H := hdr_R (T := T)
  by_cases c : kd T = L 4
  · -- a cut becomes a cut on a part
    rw [if_pos c] at H
    obtain ⟨H1, -, H3⟩ := hdr_tri H
    obtain ⟨-, a1, a2, a3, -, a5⟩ := i 0 zero_le
    obtain ⟨-, b1, b2, b3, -, -⟩ := i 1 V1
    have n : ¬ kd T = L 3 := by rw [c]; exact one_ne' (by norm_num)
    unfold Sm
    rw [ch_R, if_pos c, lD_K, lR_K, wg_K, lD_R, lD_R, lR_R, lR_R, wg_R, wg_R, wg_R, H3, H1]
    refine ⟨zero_le, max_le a1 b1, max_le a2 b2, fun k => absurd rfl k, ?_, fun k => absurd k (one_ne' (by norm_num))⟩
    refine (add_le_add (add_le_add (add_le_add_left (a3 n) 1) (add_le_add_left (b3 n) 1)) (a5 c)).trans ((add_le_add_right (V_bd V D) _ |> fun q => add_le_add_right q _).trans ((le_iff _ _).mpr ⟨wg T + bd V D + (1 + 1), by unfold qd; ring⟩))
  · rw [if_neg c] at H
    obtain ⟨H1, H2, H3⟩ := hdr_same H
    obtain ⟨a0, a1, a2, a3, a4, -⟩ := i m hm
    unfold Sm
    rw [ch_R, if_neg c, lD_R, lR_R, wg_R, wg_R, H3, H1]
    exact ⟨a0, a1, a2, fun k => (add_le_add_left (a3 k) 1).trans_eq (by ring), (add_le_add_left a4 1).trans ((le_iff _ _).mpr ⟨1 + 1 + 1, by unfold qd; ring⟩), fun k => absurd k c⟩
/-- The step at `sE`: below a cut on D there are fr D new nodes `sR`. -/
theorem step_wgE {m : 𝔐.N} (i : ∀ m, m ≤ V → Sm V D T m) (V1 : 1 ≤ V) (hm : m ≤ V) : Sm V D (sE T) m := by
  have H := hdr_E (T := T)
  by_cases c : kd T = L 4
  · rw [if_pos c] at H
    obtain ⟨H1, -, H3⟩ := hdr_tri H
    obtain ⟨-, a1, a2, a3, -, a5⟩ := i 0 zero_le
    obtain ⟨-, b1, b2, b3, -, -⟩ := i 1 V1
    have n : ¬ kd T = L 3 := by rw [c]; exact one_ne' (by norm_num)
    obtain ⟨r1, r2, r3⟩ := ms_Rn (sK (pr T) (sE (ch 0 T)) (sE (ch 1 T))) (fr (pr T))
    unfold Sm
    rw [ch_E, if_pos c, r1, r2, r3, lD_K, lR_K, wg_K, lD_E, lD_E, lR_E, lR_E, wg_E, wg_E, wg_E, H3, H1]
    refine ⟨zero_le, max_le a1 b1, max_le a2 b2, fun k => absurd rfl k, ?_, fun k => absurd k (one_ne' (by norm_num))⟩
    have f := (a5 c).trans (add_le_add_right (V_bd V D) _)
    exact (add_le_add (add_le_add (add_le_add (add_le_add_left (a3 n) 1) (add_le_add_left (b3 n) 1)) f) f).trans ((le_iff _ _).mpr ⟨1 + 1, by unfold qd; ring⟩)
  · rw [if_neg c] at H
    obtain ⟨H1, H2, H3⟩ := hdr_same H
    obtain ⟨a0, a1, a2, a3, a4, -⟩ := i m hm
    unfold Sm
    rw [ch_E, if_neg c, lD_E, lR_E, wg_E, wg_E, H3, H1]
    exact ⟨a0, a1, a2, fun k => (add_le_add_left (a3 k) 1).trans_eq (by ring), (add_le_add_left a4 1).trans ((le_iff _ _).mpr ⟨1 + 1 + 1, by unfold qd; ring⟩), fun k => absurd k c⟩
/-- The step at a cut. -/
theorem step_wgK {s : Bool} {m : 𝔐.N} (gT : Gd s T) (dT : lD T ≤ D) (dU : lD U ≤ D) (rT : lR T ≤ V) (rU : lR U ≤ V) (i : ∀ m, m ≤ V → Sm V D T m) (j : ∀ m, m ≤ V → Sm V D U m) (hm : m ≤ V) :
    Sm V D (sK C T U) m := by
  have H := hdr_K (C := C) (T := T) (U := U)
  have K := ch_K (C := C) (T := T) (U := U) (m := m)
  have right {w : 𝔐.N} (s : Sm V D U w) : lD (sK C T (ch w U)) ≤ D ∧ lR (sK C T (ch w U)) ≤ V ∧ (¬ kd U = L 3 → wg (sK C T (ch w U)) ≤ wg (sK C T U) + bd V D) ∧ wg (sK C T (ch w U)) ≤ qd (wg (sK C T U) + bd V D) := by
    obtain ⟨-, a1, a2, a3, a4, -⟩ := s
    rw [lD_K, lR_K, wg_K, wg_K]
    refine ⟨max_le dT a1, max_le rT a2, fun k => (add_le_add_left (add_le_add_right (a3 k) _) _).trans_eq (by ring), (add_le_add_left (add_le_add_right a4 _) _).trans ?_⟩
    exact (le_iff _ _).mpr ⟨(1 + 1 + 1) * (wg T + fr C), by unfold qd; ring⟩
  have left {w : 𝔐.N} (s : Sm V D T w) : lD (sK C (ch w T) U) ≤ D ∧ lR (sK C (ch w T) U) ≤ V ∧ (¬ kd T = L 3 → wg (sK C (ch w T) U) ≤ wg (sK C T U) + bd V D) ∧ wg (sK C (ch w T) U) ≤ qd (wg (sK C T U) + bd V D) := by
    obtain ⟨-, a1, a2, a3, a4, -⟩ := s
    rw [lD_K, lR_K, wg_K, wg_K]
    refine ⟨max_le a1 dU, max_le a2 rU, fun k => (add_le_add_left (add_le_add_left (a3 k) _) _).trans_eq (by ring), (add_le_add_left (add_le_add_left a4 _) _).trans ?_⟩
    exact (le_iff _ _).mpr ⟨(1 + 1 + 1) * (wg U + fr C), by unfold qd; ring⟩
  by_cases c : Hit (hdr T) C
  · rw [if_pos c] at H K
    by_cases c0 : kd T = L 0
    · rw [if_pos c0] at H K
      obtain ⟨H1, -, H3⟩ := hdr_tri H
      refine sm_of (by rw [H3]; exact zero_le) (by rw [K]; exact dU) (by rw [K]; exact rU) ?_ (by rw [H1]; exact one_ne' (by norm_num))
      rw [K, wg_K]; exact (le_add_self.trans le_self_add).trans le_self_add
    rw [if_neg c0] at H K
    by_cases c' : Hit (hdr U) (ng C)
    · rw [if_pos c'] at H K
      obtain ⟨H1, H2, H3⟩ := hdr_tri H
      have hw : wit T U ≤ V := by unfold wit; split_ifs; exacts [(i 0 zero_le).1, (j 0 zero_le).1]
      have no {x : 𝔐.N} (g : fst x = L 0 ∨ fst x = L 1 ∨ fst x = L 2) : ¬ fst x = L 3 := by rcases g with g | g | g <;> (rw [g]; exact one_ne' (by norm_num))
      have cd : Cj C ∨ Dj C := by
        have e : pr T = C := c.2
        rcases (step T gT 0 0).1 with h | h | h | h | h
        · exact absurd h.1 c0
        · exact .inl (e ▸ h.2.1)
        · exact .inr (e ▸ h.2.1)
        · exact absurd h (no c.1)
        · rcases c.1 with g | g | g <;> exact absurd (g.symm.trans h.1) (one_ne' (by norm_num))
      have f : fr (pr (sK C T U)) ≤ wg (sK C T U) + V := by rw [H2, wg_K]; exact (fr_Sub cd _).trans (add_le_add le_add_self hw)
      unfold Sm
      rw [H3, H1, K]
      refine ⟨zero_le, ?_⟩
      by_cases m0 : m = 0
      · rw [if_pos m0]
        obtain ⟨b1, b2, b3, b4⟩ := left (i _ hw)
        exact ⟨b1, b2, fun _ => b3 (no c.1), b4, fun _ => f⟩
      · rw [if_neg m0]
        obtain ⟨b1, b2, b3, b4⟩ := right (j _ hw)
        exact ⟨b1, b2, fun _ => b3 (no c'.1), b4, fun _ => f⟩
    · rw [if_neg c'] at H K
      obtain ⟨H1, H2, H3⟩ := hdr_same H
      have a := j m hm
      obtain ⟨b1, b2, b3, b4⟩ := right a
      unfold Sm; rw [H1, H2, H3, K]
      exact ⟨a.1, b1, b2, b3, b4, fun k => (a.2.2.2.2.2 k).trans (add_le_add_left (by rw [wg_K]; exact le_add_self.trans le_self_add) _)⟩
  · rw [if_neg c] at H K
    obtain ⟨H1, H2, H3⟩ := hdr_same H
    have a := i m hm
    obtain ⟨b1, b2, b3, b4⟩ := left a
    unfold Sm; rw [H1, H2, H3, K]
    exact ⟨a.1, b1, b2, b3, b4, fun k => (a.2.2.2.2.2 k).trans (add_le_add_left (by rw [wg_K]; exact le_self_add.trans le_self_add) _)⟩

/-- **The step**, for both sorts of trees. -/
theorem step_wg (D R : 𝔐.N) {s : Bool} : ∀ T : 𝔐.N, Gd s T → ∀ m, lD T ≤ D → lR T ≤ R → m ≤ VV D R → Sm (VV D R) D T m := by
  have V1 : 1 ≤ VV D R := (le_self_add.trans (oneR R)).trans (le_VV D R).1
  have RV : R ≤ VV D R := le_self_add.trans (le_VV D R).1
  have K {s : Bool} (E : s = true → ∀ U : 𝔐.N, Gd false U → tb false U = 0 → ∀ m _y : 𝔐.N, lD (sE U) ≤ D → lR (sE U) ≤ R → m ≤ VV D R → Sm (VV D R) D (sE U) m) :
      ∀ T : 𝔐.N, Gd s T → ∀ m _y : 𝔐.N, lD T ≤ D → lR T ≤ R → m ≤ VV D R → Sm (VV D R) D T m := by
    refine tree_ind3 (R := fun T m _ => lD T ≤ D → lR T ≤ R → m ≤ VV D R → Sm (VV D R) D T m) (by ddd [fn_lD.app1, fn_lR.app1, sig_sm]) ?_ ?_ ?_ E ?_ ?_
    · intro _ d ρ h m _ hD hR hm; rw [lD_L] at hD; rw [lR_L] at hR; exact step_wgL h hD hR hm
    · intro _ C h _ m _ _ _ hm; exact step_wgI h hm
    · intro _ C c h s cj m _ _ hR _; rw [lR_J] at hR; exact step_wgJ s cj (hR.trans RV) m
    · intro U _ i m _ hD hR hm; rw [lD_R] at hD; rw [lR_R] at hR; exact step_wgR (fun m l => i m 0 hD hR l) V1 hm
    · intro C U W _ g _ i j m _ hD hR hm
      rw [lD_K] at hD; rw [lR_K] at hR
      have dT := (le_max_left _ _).trans hD; have dU := (le_max_right _ _).trans hD
      have rT := (le_max_left _ _).trans hR; have rU := (le_max_right _ _).trans hR
      exact step_wgK g dT dU (rT.trans RV) (rU.trans RV) (fun m l => i m 0 dT rT l) (fun m l => j m 0 dU rU l) hm
  intro T h m
  refine K ?_ T h m 0
  rintro rfl U h _ m _ hD hR hm
  rw [lD_E] at hD; rw [lR_E] at hR
  exact step_wgE (fun m l => K (s := false) (fun h => by cases h) U h m 0 hD hR l) V1 hm
end

/-! ### Along the sequence -/

/-- What k has to be, for derivations up to D. -/
noncomputable def kk (D : 𝔐.N) : 𝔐.N := (1 + 1 + 1 + 1) * pw bB D + cz + (1 + 1 + 1 + 1 + (1 + 1 + 1 + 1))
/-- The arithmetic of one step: from a bound 2^a to a bound 2^(k·a). -/
theorem two_step {D R a k s : 𝔐.N} (a1 : 1 ≤ a) (hk : kk D ≤ k) (hR : R + cz ≤ pw (1 + 1) a) (hs : (1 + 1 + 1) * s ≤ pw (1 + 1) a) :
    VV D R + cz ≤ pw (1 + 1) (k * a) ∧ (1 + 1 + 1) * qd (s + bd (VV D R) D) ≤ pw (1 + 1) (k * a) := by
  have T : (1 : 𝔐.N) + 1 ≤ 1 + 1 := le_rfl
  have T1 : (1 : 𝔐.N) ≤ 1 + 1 := le_self_add
  have E1 : 1 ≤ pw bB D := one_le_pw (le_self_add.trans oneB) D
  have DE : D ≤ pw bB D := le_self_add.trans (lt_pw oneB D)
  have v : VV D R ≤ pw (1 + 1) (a * pw bB D) := by unfold VV; rw [← pw_mul]; exact pw_base hR _
  unfold kk at hk
  generalize pw bB D = E at *
  generalize VV D R = V at *
  have aE : a ≤ a * E + E := ((mul_one a).symm.le.trans (mul_le _ _ _ _ le_rfl E1)).trans le_self_add
  have Ea : E ≤ E * a := (mul_one E).symm.le.trans (mul_le _ _ _ _ le_rfl a1)
  have p1 : 1 ≤ pw (1 + 1) (a * E + E) := one_le_pw T1 _
  have p2 : (1 + 1 + 1) * s ≤ pw (1 + 1) (a * E + E) := hs.trans (pw_le T1 aE)
  have p2 : s ≤ pw (1 + 1) (a * E + E) := ((le_iff _ _).mpr ⟨s + s, by ring⟩ : s ≤ (1 + 1 + 1) * s).trans p2
  have p3 : D ≤ pw (1 + 1) (a * E + E) := (DE.trans (le_self_add.trans (lt_pw T E))).trans (pw_le T1 le_add_self)
  have p4 : V ≤ pw (1 + 1) (a * E + E) := v.trans (pw_le T1 le_self_add)
  have e1 : a * E + E + cz + 1 ≤ k * a := by
    refine le_trans ?_ (mul_le _ _ _ _ hk (le_refl a))
    have x : cz ≤ cz * a := (mul_one _).symm.le.trans (mul_le _ _ _ _ le_rfl a1)
    calc a * E + E + cz + 1 ≤ a * E + E * a + cz * a + a := add_le_add (add_le_add (add_le_add_right Ea _) x) a1
      _ ≤ _ := (le_iff _ _).mpr ⟨(1 + 1) * (E * a) + (1 + 1 + 1 + 1 + (1 + 1 + 1)) * a, by ring⟩
  have e2 : a * E + E + (a * E + E) + (1 + 1 + 1 + 1 + (1 + 1 + 1 + 1)) ≤ k * a := by
    refine le_trans ?_ (mul_le _ _ _ _ hk (le_refl a))
    have x : (1 + 1 + 1 + 1 + (1 + 1 + 1 + 1) : 𝔐.N) ≤ (1 + 1 + 1 + 1 + (1 + 1 + 1 + 1)) * a := (mul_one _).symm.le.trans (mul_le _ _ _ _ le_rfl a1)
    calc _ ≤ a * E + E * a + (a * E + E * a) + (1 + 1 + 1 + 1 + (1 + 1 + 1 + 1)) * a := add_le_add (add_le_add (add_le_add_right Ea _) (add_le_add_right Ea _)) x
      _ ≤ _ := (le_iff _ _).mpr ⟨cz * a, by ring⟩
  constructor
  · refine le_trans ?_ (pw_le T1 e1)
    rw [pw_succ, pw_add]
    have c1 : 1 ≤ pw (1 + 1) (cz : 𝔐.N) := one_le_pw T1 _
    refine (add_le_add p4 (le_self_add.trans (lt_pw T cz))).trans ((Fnf.add_le_mul_succ p1 c1).trans ((add_le_add_right (Fnf.mul_one_le p1 c1) _).trans (le_of_eq (by ring))))
  · refine le_trans ?_ (pw_le T1 e2)
    rw [pw_add (1 + 1) _ (1 + 1 + 1 + 1 + (1 + 1 + 1 + 1)), pw_add (1 + 1) _ (a * E + E), pw_add (1 + 1) (1 + 1 + 1 + 1), pw_succ, pw_succ, pw_succ, pw_one]
    generalize pw (1 + 1) (a * E + E) = P at *
    have b : bd V D ≤ (P + P + (P + P)) * (P + (P + P)) := mul_le _ _ _ _ (add_le_add (add_le_add p4 p3) (add_le_add p1 p1)) (add_le_add p4 (add_le_add p1 p1))
    have q : s ≤ P * P := p2.trans ((mul_one P).symm.le.trans (mul_le _ _ _ _ le_rfl p1))
    refine (mul_le _ _ _ _ le_rfl (qd_mono (add_le_add q b))).trans ((le_iff _ _).mpr ⟨((1 + 1) * (1 + 1) * ((1 + 1 + 1 + 1 + 1) * (1 + 1 + 1 + 1 + 1))) * (P * P), ?_⟩)
    unfold qd; ring

/-- **The weight along the sequence of the reductions**: three times the weight of the tree number i is at most 2^(k^(i+1)). F is the sequence, and each of its trees is closed. -/
theorem seq_wg {s : Bool} {F : 𝔐.N → 𝔐.N} (hF : Fn fun v : Fin 1 → 𝔐.N => F (v 0)) (Fs : ∀ i, F (i + 1) = ch 0 (F i)) (hG : ∀ i, Gd s (F i)) {D k : 𝔐.N} (h1 : lD (F 0) ≤ D) (h2 : lR (F 0) = 0)
    (hk : kk D ≤ k) (hc : (1 + 1 + 1) * wg (F 0) ≤ k) (i : 𝔐.N) : (1 + 1 + 1) * wg (F i) ≤ pw (1 + 1) (pw k (i + 1)) := by
  have T : (1 : 𝔐.N) + 1 ≤ 1 + 1 := le_rfl
  have k1 : 1 ≤ k := ((le_add_self.trans le_add_self).trans le_add_self : (1 : 𝔐.N) ≤ kk D).trans hk
  have kz : cz ≤ k := (le_add_self.trans le_self_add : cz ≤ kk D).trans hk
  suffices lD (F i) ≤ D ∧ lR (F i) + cz ≤ pw (1 + 1) (pw k (i + 1)) ∧ (1 + 1 + 1) * wg (F i) ≤ pw (1 + 1) (pw k (i + 1)) from this.2.2
  refine strong1 (R := fun i => lD (F i) ≤ D ∧ lR (F i) + cz ≤ pw (1 + 1) (pw k (i + 1)) ∧ (1 + 1 + 1) * wg (F i) ≤ pw (1 + 1) (pw k (i + 1)))
    (by ddd [fn_lD.app1, fn_lR.app1, fn_wg.app1, fn_pw.app2, hF.app1]) (fun i ih => ?_) i
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [_root_.zero_add, pw_one, h2, _root_.zero_add]
    have := le_self_add.trans (lt_pw T k)
    exact ⟨h1, kz.trans this, hc.trans this⟩
  · obtain ⟨a, b, e⟩ := ih i (lt_succ_self i)
    obtain ⟨-, s1, s2, -, s3, -⟩ := step_wg D (lR (F i)) (F i) (hG i) 0 a le_rfl zero_le
    obtain ⟨t1, t2⟩ := two_step (one_le_pw k1 (i + 1)) hk b e
    rw [Fs, pw_succ k (i + 1), mul_comm (pw k (i + 1)) k]
    exact ⟨s1, (add_le_add_left s2 _).trans t1, (mul_le _ _ _ _ le_rfl s3).trans t2⟩
end LogicUnity.CrossRepo.WeakBase.Gts.Fns
