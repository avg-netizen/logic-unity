import LogicUnity.CrossRepo.RoadWeakBaseTibCCode

/-!
# WEAK BASE, the system S + TI along canonical codes: the size of the trees in the reduction, in every model of RCA₀

`RoadWeakBaseFiniteSetsTree` for the system S + TI along canonical codes. `lD T`: the largest code of a derivation at a leaf. `lR T`: the largest number in an assignment at a leaf, or at one of the three nodes for transfinite induction. `wg T`: the weight.
* New weights, for d = `dTi A a t N e`: d + n + 2 at `sT d ρ n` and `sW d ρ n`, d + m + 3 at `sU d ρ n m`. Here n and m are codes of notations.
* **`step_wgT`**: the step at these three nodes. At `sW d ρ n` (Γ, ∀y(y ≺ n → A(y))) the premise is `sU d ρ n m` for the number m that the assignment gives. That m ≺ n bounds nothing; what counts is m ≤ V, with
  V = (R + c₀)^(32^D), the bound for the values, because m is 0 or a value of a term of the derivation.
* **`step_wg`**, **`seq_wg`**: as for S. Along T, ch 0 T, … three times the weight of the tree number i is at most 2^(k^(i+1)), for one k.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rac.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open LogicUnity.CrossRepo.WeakBase.Gts.Fns (bB cz bd fn_bd VV bd_V bd_n V_bd oneR oneB le_VV p1_le qd qd_mono le_qd kk two_step)
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_zero pw_succ pw_one pw_add pw_mul one_le_pw pw_le pw_base pw_room lt_pw mx fn_mx mx_zero mx_upd dn_ge)
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The measures -/

/-- One step of the recursions: at a leaf, at `sR` and `sE`, at a cut, at C, ¬C and at its premise, at the three nodes for transfinite induction. -/
noncomputable def msT (l r : 𝔐.N → 𝔐.N) (k : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N) (i : 𝔐.N → 𝔐.N) (j : 𝔐.N → 𝔐.N → 𝔐.N) (g g' : 𝔐.N → 𝔐.N) (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 then l x else if hd x = L 1 ∨ hd x = L 3 then r (N (q4 x)) else if hd x = L 4 then i (q1 x) else if hd x = L 5 then j (q1 x) (q2 x) else if hd x = L 6 ∨ hd x = L 7 then g x else if hd x = L 8 then g' x else k (q1 x) (N (q4 x)) (N (q5 x))
theorem ms_ex {l r i g g' : 𝔐.N → 𝔐.N} {k : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} {j : 𝔐.N → 𝔐.N → 𝔐.N} (hl : Fn fun v : Fin 1 → 𝔐.N => l (v 0)) (hr : Fn fun v : Fin 1 → 𝔐.N => r (v 0)) (hk : Fn fun v : Fin 3 → 𝔐.N => k (v 0) (v 1) (v 2))
    (hi : Fn fun v : Fin 1 → 𝔐.N => i (v 0)) (hj : Fn fun v : Fin 2 → 𝔐.N => j (v 0) (v 1)) (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (hg' : Fn fun v : Fin 1 → 𝔐.N => g' (v 0)) :
    ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = msT l r k i j g g' F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => msT l r k i j g g' (fun y => ent s y) x) (by unfold msT; ddd [hl.app1, hr.app1, hk.app3, hi.app1, hj.app2, hg.app1, hg'.app1])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold msT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
theorem lD_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = msT q4 id (fun _ => max) (fun _ => 0) (fun _ _ => 0) q4 q4 F x :=
  ms_ex (by ddd) (by simp only [id]; ddd) (Fn.max (.var 1) (.var 2)) (by ddd) (by ddd) (by ddd) (by ddd)
theorem lR_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = msT (fun x => mx (q5 x)) id (fun _ => max) (fun _ => 0) (fun _ m => m) (fun x => max (q1 x) (mx (q5 x))) (fun x => max (max (q1 x) (q2 x)) (mx (q5 x))) F x :=
  ms_ex (by ddd [fn_mx.app1]) (by simp only [id]; ddd) (Fn.max (.var 1) (.var 2)) (by ddd) (by ddd) (by ddd [Fn.max, fn_mx.app1]) (by ddd [Fn.max, fn_mx.app1])
theorem wg_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = msT q4 (· + 1) (fun C a b => a + b + fr C) (fun C => fr C + fr C + (1 + 1)) (fun C _ => fr C + fr C + 1) (fun x => q4 x + q1 x + (1 + 1)) (fun x => q4 x + q2 x + (1 + 1 + 1)) F x :=
  ms_ex (by ddd) (by ddd) (by ddd [fn_fr.app1]) (by ddd [fn_fr.app1]) (by ddd [fn_fr.app1]) (by ddd) (by ddd)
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
variable (C T U d ρ n m : 𝔐.N)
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
@[simp] theorem lD_T : lD (sT d ρ n) = d := by rw [lD, lD_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem lD_W : lD (sW d ρ n) = d := by rw [lD, lD_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem lD_U : lD (sU d ρ n m) = d := by rw [lD, lD_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem lR_T : lR (sT d ρ n) = max n (mx ρ) := by rw [lR, lR_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem lR_W : lR (sW d ρ n) = max n (mx ρ) := by rw [lR, lR_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem lR_U : lR (sU d ρ n m) = max (max n m) (mx ρ) := by rw [lR, lR_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem wg_T : wg (sT d ρ n) = d + n + (1 + 1) := by rw [wg, wg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem wg_W : wg (sW d ρ n) = d + n + (1 + 1) := by rw [wg, wg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
@[simp] theorem wg_U : wg (sU d ρ n m) = d + m + (1 + 1 + 1) := by rw [wg, wg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), msT]; simp
/-- The node `sR` taken n times adds n to the weight. -/
theorem ms_Rn (n : 𝔐.N) : lD (Rn T n) = lD T ∧ lR (Rn T n) = lR T ∧ wg (Rn T n) = wg T + n := by
  refine strong1 (R := fun n => lD (Rn T n) = lD T ∧ lR (Rn T n) = lR T ∧ wg (Rn T n) = wg T + n) (by ddd [fn_Rn.app2, fn_lD.app1, fn_lR.app1, fn_wg.app1]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [rn_zero, _root_.add_zero]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨a, b, c⟩ := ih n (lt_succ_self n)
    rw [rn_succ, lD_R, lR_R, wg_R, a, b, c, add_assoc]; exact ⟨rfl, rfl, rfl⟩
end

/-! ### One step -/

section
variable {Λ V D R d ρ T U C w A a t N f : 𝔐.N}
/-- The values of the parts of a leaf are at most V. -/
theorem ev_VV {x : 𝔐.N} (hx : x ≤ D) (hR : mx ρ ≤ R) : ev ρ x ≤ VV D R :=
  (ev_leS ρ x).trans ((pw_base (add_le_add_left hR _) _).trans (pw_le (le_self_add.trans (oneR R)) (pw_le (le_self_add.trans oneB) hx)))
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

/-- What holds of the last rule of T and of the premise number m. -/
def Sm (V D T m : 𝔐.N) : Prop := wt T ≤ V ∧ lD (ch m T) ≤ D ∧ lR (ch m T) ≤ V ∧ (¬ kd T = L 3 → wg (ch m T) ≤ wg T + bd V D) ∧ wg (ch m T) ≤ qd (wg T + bd V D) ∧ (kd T = L 4 → fr (pr T) ≤ wg T + V)
theorem sig_sm {a b c d : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) (hc : Fn c) (hd : Fn d) : Sig0 𝔐 fun v => Sm (a v) (b v) (c v) (d v) := by
  unfold Sm qd; ddd [fn_wt.app1, fn_lD.app1, fn_lR.app1, fn_ch.app2, fn_wg.app1, fn_kd.app1, fn_bd.app2, fn_fr.app1, fn_pr.app1]
theorem sm_of {m : 𝔐.N} (h1 : wt T ≤ V) (h2 : lD (ch m T) ≤ D) (h3 : lR (ch m T) ≤ V) (h4 : wg (ch m T) ≤ wg T + bd V D) (h5 : ¬ kd T = L 4) : Sm V D T m :=
  ⟨h1, h2, h3, fun _ => h4, h4.trans (le_qd _), fun k => absurd k h5⟩

/-- The step at a leaf with a derivation. -/
theorem step_wgL (h : Der Λ d) (hD : d ≤ D) (hR : mx ρ ≤ R) {m : 𝔐.N} (hm : m ≤ VV D R) : Sm (VV D R) D (sL d ρ) m := by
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
  have P (x : 𝔐.N) (l : x ≤ d) : p1 (ev ρ x) ≤ V := (p1_le _).trans (hev l)
  suffices ¬ kd (sL d ρ) = L 4 ∧ wt (sL d ρ) ≤ V ∧ lD (chL m d ρ) ≤ D ∧ lR (chL m d ρ) ≤ V ∧ wg (chL m d ρ) ≤ d + bd V D by
    obtain ⟨a, b, c, e, f⟩ := this
    exact sm_of b (by rwa [ch_L]) (by rwa [ch_L]) (by rwa [ch_L, wg_L]) a
  have k {i : ℕ} (hi : i ≠ 4) (e : kd (sL d ρ) = L i) : ¬ kd (sL d ρ) = L 4 := by rw [e]; exact one_ne' hi
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨s, t, Y, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ | ⟨A, a, t, N, e, rfl⟩ | ⟨G, rfl⟩ <;>
    simp only [hdL, hd_dn, L_inj, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn, chL] at H h4 h5 ⊢ <;> norm_num [-ev_Or, -ev_An, -ev_Ex, -ev_Al, -ev_Es, -ev_As, -ev_El, -ev_Nl, -ev_Ne, -ev_Cm, -lD_L, -lR_L, -wg_L, -lD_K, -lR_K, -wg_K, -lD_I, -lR_I, -wg_I, -lD_T, -lR_T, -wg_T] at H ⊢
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
  · -- transfinite induction: a true literal, or the node for the value v of t
    have v := P t (dn_ge _ _ _ _ _ _).2.1
    have q : lD (sT (dTi A a t N e) ρ (p1 (ev ρ t))) ≤ D ∧ lR (sT (dTi A a t N e) ρ (p1 (ev ρ t))) ≤ V ∧ wg (sT (dTi A a t N e) ρ (p1 (ev ρ t))) ≤ dTi A a t N e + bd V D := by
      rw [lD_T, lR_T, wg_T]
      exact ⟨hD, max_le v rV, (add_le_add_left (add_le_add_right v _) _).trans ((le_of_eq (by ring)).trans (add_le_add_right (((le_iff _ _).mpr ⟨V + (1 + 1), by ring⟩ : V + (1 + 1) ≤ V + V + (1 + 1 + 1 + 1)).trans (bd_V V D)) _))⟩
    by_cases c : Tru (ev ρ (Nt' t (cst N)))
    · rw [if_pos c] at H; obtain ⟨H1, -, H3⟩ := hdr_tri H
      rw [H3]; exact ⟨k (by norm_num) H1, zero_le, q⟩
    · rw [if_neg c] at H; obtain ⟨H1, -, H3⟩ := hdr_tri H
      rw [H3]; exact ⟨k (by norm_num) H1, zero_le, q⟩
  · obtain ⟨H1, -, H3⟩ := hdr_tri H
    rw [H3]; exact ⟨k (by norm_num) H1, zero_le, one ρ rV h4⟩
/-- **The step at the three nodes for transfinite induction.** The premise number m of `sW d ρ n` is bounded because it is at most V, not because of m ≺ n. -/
theorem step_wgT {n : 𝔐.N} (hD : dTi A a t N f ≤ D) (hR : mx ρ ≤ V) (hn : n ≤ V) (V1 : 1 ≤ V) (hA : fr (ev ρ A) ≤ V) {m : 𝔐.N} (hm : m ≤ V) :
    Sm V D (sT (dTi A a t N f) ρ n) m ∧ Sm V D (sW (dTi A a t N f) ρ n) m ∧ ∀ m', m' ≤ V → Sm V D (sU (dTi A a t N f) ρ n m') m := by
  classical
  have hf : f ≤ D := (le_self_add.trans (dn_ge _ _ _ _ _ _).1).trans hD
  refine ⟨?_, ?_, fun m' hm' => ?_⟩
  · obtain ⟨H1, -, H3⟩ := hdr_tri (hdr_T (d := dTi A a t N f) (ρ := ρ) n)
    refine sm_of (by rw [H3]; exact zero_le) ?_ ?_ ?_ (by rw [H1]; exact one_ne' (by norm_num)) <;> rw [ch_T, q1_dn, q2_dn, q4_dn]
    · rw [lD_K, lD_W, lD_L]; exact max_le hD hf
    · rw [lR_K, lR_W, lR_L, mx_upd]; exact max_le (max_le hn hR) (max_le hn hR)
    · rw [wg_K, wg_W, wg_L, wg_T]
      have b : fr (Bf (ev ρ A) n) ≤ V + (1 + 1) := by rw [Bf, fr_Al, fr_Or, fr_Ne, max_eq_right zero_le, add_assoc]; exact add_le_add_left hA _
      refine (add_le_add (add_le_add_right hf _) b).trans ((le_iff _ _).mpr ⟨V * V + D * V + V + V + V + D + (1 + 1), by unfold bd; ring⟩)
  · obtain ⟨H1, -, H3⟩ := hdr_tri (hdr_W (d := dTi A a t N f) (ρ := ρ) n)
    refine sm_of (by rw [H3]; exact zero_le) ?_ ?_ ?_ (by rw [H1]; exact one_ne' (by norm_num)) <;> rw [ch_W]
    · rw [lD_U]; exact hD
    · rw [lR_U]; exact max_le (max_le hn hm) hR
    · rw [wg_U, wg_W]
      refine (add_le_add_left (add_le_add_right hm _) _).trans ((le_of_eq (by ring)).trans (add_le_add (le_self_add.trans le_self_add) (((le_iff _ _).mpr ⟨V + 1, by ring⟩ : V + (1 + 1 + 1) ≤ V + V + (1 + 1 + 1 + 1)).trans (bd_V V D))))
  · obtain ⟨H1, -, H3⟩ := hdr_tri (hdr_U (d := dTi A a t N f) (ρ := ρ) n m')
    refine sm_of (by rw [H3]; split_ifs; exacts [V1, zero_le]) ?_ ?_ ?_ (by rw [H1]; exact one_ne' (by norm_num)) <;> rw [ch_U] <;> split_ifs
    · rw [lD_T]; exact hD
    · rw [lD_I]; exact zero_le
    · rw [lR_T]; exact max_le hm' hR
    · rw [lR_I]; exact zero_le
    · rw [wg_T, wg_U]; exact (add_le_add_right le_self_add _).trans le_self_add
    · rw [wg_I, wg_U, fr_Ne]; exact ((le_iff _ _).mpr ⟨1, by ring⟩ : (0 : 𝔐.N) + 0 + (1 + 1) ≤ 1 + 1 + 1).trans (le_add_self.trans le_self_add)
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
theorem step_wgK (hΛ : Val Λ) {s : Bool} {m : 𝔐.N} (gT : Gd Λ s T) (dT : lD T ≤ D) (dU : lD U ≤ D) (rT : lR T ≤ V) (rU : lR U ≤ V) (i : ∀ m, m ≤ V → Sm V D T m) (j : ∀ m, m ≤ V → Sm V D U m) (hm : m ≤ V) :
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
        rcases (step hΛ T gT 0 0).1 with h | h | h | h | h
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
theorem step_wg (hΛ : Val Λ) (D R : 𝔐.N) {s : Bool} : ∀ T : 𝔐.N, Gd Λ s T → ∀ m, lD T ≤ D → lR T ≤ R → m ≤ VV D R → Sm (VV D R) D T m := by
  have V1 : 1 ≤ VV D R := (le_self_add.trans (oneR R)).trans (le_VV D R).1
  have RV : R ≤ VV D R := le_self_add.trans (le_VV D R).1
  have K {s : Bool} (E : s = true → ∀ U : 𝔐.N, Gd Λ false U → tb false U = 0 → ∀ m _y : 𝔐.N, lD (sE U) ≤ D → lR (sE U) ≤ R → m ≤ VV D R → Sm (VV D R) D (sE U) m) :
      ∀ T : 𝔐.N, Gd Λ s T → ∀ m _y : 𝔐.N, lD T ≤ D → lR T ≤ R → m ≤ VV D R → Sm (VV D R) D T m := by
    refine tree_ind3 (R := fun T m _ => lD T ≤ D → lR T ≤ R → m ≤ VV D R → Sm (VV D R) D T m) (by ddd [fn_lD.app1, fn_lR.app1, sig_sm]) ?_ ?_ ?_ ?_ E ?_ ?_
    · intro _ d ρ h m _ hD hR hm; rw [lD_L] at hD; rw [lR_L] at hR; exact step_wgL h hD hR hm
    · intro _ C h _ m _ _ _ hm; exact step_wgI h hm
    · intro _ C c h s cj m _ _ hR _; rw [lR_J] at hR; exact step_wgJ s cj (hR.trans RV) m
    · intro _ A a t N f ρ n _ _ m _
      have A1 (h : dTi A a t N f ≤ D) (r : mx ρ ≤ R) : fr (ev ρ A) ≤ VV D R := (fr_le _).trans (ev_VV ((dn_ge _ _ _ _ _ _).2.2.2.trans h) r)
      refine ⟨fun hD hR hm => ?_, fun hD hR hm => ?_, fun m' hD hR hm => ?_⟩
      · rw [lD_T] at hD; rw [lR_T] at hR
        have r := (le_max_right _ _).trans hR
        exact (step_wgT hD (r.trans RV) (((le_max_left _ _).trans hR).trans RV) V1 (A1 hD r) hm).1
      · rw [lD_W] at hD; rw [lR_W] at hR
        have r := (le_max_right _ _).trans hR
        exact (step_wgT hD (r.trans RV) (((le_max_left _ _).trans hR).trans RV) V1 (A1 hD r) hm).2.1
      · rw [lD_U] at hD; rw [lR_U] at hR
        have r := (le_max_right _ _).trans hR
        have r' := (le_max_left _ _).trans hR
        exact (step_wgT hD (r.trans RV) (((le_max_left _ _).trans r').trans RV) V1 (A1 hD r) hm).2.2 m' (((le_max_right _ _).trans r').trans RV)
    · intro U _ i m _ hD hR hm; rw [lD_R] at hD; rw [lR_R] at hR; exact step_wgR (fun m l => i m 0 hD hR l) V1 hm
    · intro C U W _ g _ i j m _ hD hR hm
      rw [lD_K] at hD; rw [lR_K] at hR
      have dT := (le_max_left _ _).trans hD; have dU := (le_max_right _ _).trans hD
      have rT := (le_max_left _ _).trans hR; have rU := (le_max_right _ _).trans hR
      exact step_wgK hΛ g dT dU (rT.trans RV) (rU.trans RV) (fun m l => i m 0 dT rT l) (fun m l => j m 0 dU rU l) hm
  intro T h m
  refine K ?_ T h m 0
  rintro rfl U h _ m _ hD hR hm
  rw [lD_E] at hD; rw [lR_E] at hR
  exact step_wgE (fun m l => K (s := false) (fun h => by cases h) U h m 0 hD hR l) V1 hm
end

/-! ### Along the sequence -/

/-- **The weight along the sequence of the reductions**: three times the weight of the tree number i is at most 2^(k^(i+1)). F is the sequence, and each of its trees is closed. -/
theorem seq_wg {Λ : 𝔐.N} (hΛ : Val Λ) {s : Bool} {F : 𝔐.N → 𝔐.N} (hF : Fn fun v : Fin 1 → 𝔐.N => F (v 0)) (Fs : ∀ i, F (i + 1) = ch 0 (F i)) (hG : ∀ i, Gd Λ s (F i)) {D k : 𝔐.N} (h1 : lD (F 0) ≤ D) (h2 : lR (F 0) = 0)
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
    obtain ⟨-, s1, s2, -, s3, -⟩ := step_wg hΛ D (lR (F i)) (F i) (hG i) 0 a le_rfl zero_le
    obtain ⟨t1, t2⟩ := two_step (one_le_pw k1 (i + 1)) hk b e
    rw [Fs, pw_succ k (i + 1), mul_comm (pw k (i + 1)) k]
    exact ⟨s1, (add_le_add_left s2 _).trans t1, (mul_le _ _ _ _ le_rfl s3).trans t2⟩
end LogicUnity.CrossRepo.WeakBase.Rac.Tib
