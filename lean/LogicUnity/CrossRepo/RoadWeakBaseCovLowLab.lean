import LogicUnity.CrossRepo.RoadWeakBaseCovLowSrc

/-!
# WEAK BASE, a well-order below the covering, part 3: exponents for the terms over o, p and v_m, in every model of RCA₀

* `gl_sum`: if P and b are good and the last exponent of P is not below b, then P + ω^b is good: the word of its value is the join of the words.
* `fL x` = ω^(x+1); `PI B S` = ω^(B+1) + ω^(S+1); `srt x y`: the same with the larger one first; `tow c`: the tower of ω's of the length given by the comb c.
* Terms: o = c, p(x,y) = b₀(x,y,c), v_c(x) = b₁(x,c,c) with a comb c for the number m; `Tt t`: t is such a term. `ta t`, its exponent: o ↦ `PI` 0 0, p(x,y) ↦ `srt` of the two, v_c(x) ↦ ω^(`srt` (ta x) (tow c) + 1) + tow c.
* `gl_ta`: these exponents are good. **`ta_refl`** (Lemma 8 of the paper proof): if `ta s` is embedded in `ta t`, then s is embedded in t, where the two places of p may be exchanged.
-/

namespace LogicUnity.CrossRepo.WeakBase.NxE.Clo
variable {𝔐 : Model.{0}} [RCA0 𝔐] {x y z a b r s t u v w n m p q c d e k P T j B S X Y : 𝔐.N}
open RCA0 Ktc Skl
open Ksw (Exm sig_exm exm_nn exm_atom exm_in emb_exm)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Joining is associative -/

theorem wsh_app (h : Wl u) (d n z : 𝔐.N) : wsh d n (app u z) = app (wsh d n u) (wsh d n z) := by
  refine strong1 (R := fun u => Wl u → wsh d n (app u z) = app (wsh d n u) (wsh d n z)) (by rdd [sig_wl.ap1, fn_wsh.app3, fn_app.app2]) (fun u ih h => ?_) u h
  by_cases u0 : u = 0
  · rw [u0, app_nil, wsh_nil, app_nil]
  · obtain ⟨e, h'⟩ := h.eq u0
    have k := ih _ (tl_lt u0) h'
    rw [e, app_cons, wsh_cons, wsh_cons, app_cons, k]
theorem wsh_wsh (h : Wl u) (d n m : 𝔐.N) : wsh d n (wsh d m u) = wsh d (n + m) u := by
  refine strong1 (R := fun u => Wl u → wsh d n (wsh d m u) = wsh d (n + m) u) (by rdd [sig_wl.ap1, fn_wsh.app3]) (fun u ih h => ?_) u h
  by_cases u0 : u = 0
  · rw [u0, wsh_nil, wsh_nil, wsh_nil]
  · obtain ⟨e, h'⟩ := h.eq u0
    have k := ih _ (tl_lt u0) h'
    rw [e, wsh_cons, wsh_cons, wsh_cons, k]
    refine congrArg (cons · _) ?_
    by_cases l : hd u < d
    · rw [if_pos l, if_pos l, if_pos l]
    · rw [if_neg l, if_neg (((not_lt.mp l).trans le_self_add).not_gt), if_neg l]; ac_rfl
theorem wsh_zero (h : Wl u) (d : 𝔐.N) : wsh d 0 u = u := by
  refine strong1 (R := fun u => Wl u → wsh d 0 u = u) (by rdd [sig_wl.ap1, fn_wsh.app3]) (fun u ih h => ?_) u h
  by_cases u0 : u = 0
  · rw [u0, wsh_nil]
  · obtain ⟨e, h'⟩ := h.eq u0
    have k := ih _ (tl_lt u0) h'
    conv_lhs => rw [e, wsh_cons, k, _root_.add_zero, ite_self, ← e]
theorem wjoin_as (hv : Wl v) (hw : Wl w) (d u : 𝔐.N) : wjoin d u (wjoin d v w) = wjoin d (wjoin d u v) w := by
  rw [wjoin, wjoin, wjoin, wjoin, wsh_app hv, wsh_wsh hw, Urd.app_as, Skl.leng_app, (wsh_spec d _ hv).2.1]

/-! ### Sums of labels -/

open Classical in
theorem la_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = if x = 0 then 0 else if re x = 0 then ex x else F (re x) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else if re x = 0 then ex x else ent s (re x)) (by tdd [Fn.re, Fn.ex])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; split_ifs with h k
  · rfl
  · rfl
  · rw [val _ (re_lt h)]
/-- **The last exponent of a normal form.** -/
noncomputable def la (x : 𝔐.N) : 𝔐.N := la_ex.choose x
theorem fn_la : Fn fun v : Fin 1 → 𝔐.N => la (v 0) := la_ex.choose_spec.1
theorem la_om0 (e k : 𝔐.N) : la (om e k 0) = e := by rw [la, la_ex.choose_spec.2, if_neg (om_ne _ _ _), re_om, if_pos rfl, ex_om]
theorem la_om (h : r ≠ 0) (e k : 𝔐.N) : la (om e k r) = la r := by rw [la, la_ex.choose_spec.2, if_neg (om_ne _ _ _), re_om, if_neg h]; rfl

/-- **The word of p + ω^b**, if the last exponent of p is not below b. -/
theorem pw_sum (nb : NF b) (hp : NF p) (p0 : p ≠ 0) (h : cN (la p) b ≠ .lt) :
    pwW (ad p (om b 0 0)) = wjoin thr (pwW p) (cons 0 (whi (pwW b))) ∧ ex (ad p (om b 0 0)) = ex p ∧ ad p (om b 0 0) ≠ 0 := by
  refine strong1 (R := fun p => NF p → p ≠ 0 → cN (la p) b ≠ .lt → pwW (ad p (om b 0 0)) = wjoin thr (pwW p) (cons 0 (whi (pwW b))) ∧ ex (ad p (om b 0 0)) = ex p ∧ ad p (om b 0 0) ≠ 0)
    (by simp only [ne_eq]; odd [sig_nf.ap1, OFn.sig, ofn_cN.app2, fn_la.app1, fn_pwW.app1, fn_wjoin.app3, fn_whi.app1, fn_ad.app2, Fn.ex, Fn.om]) (fun p ih hp p0 h => ?_) p hp p0 h
  obtain ⟨e, he, hr, hb⟩ := (nf_iff.mp hp).resolve_left p0
  have jh := ih (re p) (re_lt p0) hr
  clear ih
  generalize ex p = f, co p = k, re p = r at *
  subst e
  have wb : Wl (cons 0 (whi (pwW b))) := (raise_spec (pwW_spec nb).1).1.1
  have w1 : pwW (om b 0 0) = cons 0 (whi (pwW b)) := by
    rw [pwW_om, pwW_zero, cps_succ, cps_zero, wjoin_nil (wl_join wb _ _), wjoin, app_nil, leng_nil]
    exact wsh_zero wb _
  have wf : Wl (cons 0 (whi (pwW f))) := (raise_spec (pwW_spec he).1).1.1
  have wc (k : 𝔐.N) : Wl (cps (cons 0 (whi (pwW f))) (k + 1)) := by rw [cps_succ]; exact wl_join wf _ _
  rw [ad_om]
  by_cases r0 : r = 0
  · subst r0
    rw [la_om0] at h
    have wp : pwW (om f k 0) = cps (cons 0 (whi (pwW f))) (k + 1) := by rw [pwW_om, pwW_zero, wjoin_nil (wc k)]
    rw [ad_zero, wp]
    rcases c : cN f b with _ | _ | _
    · exact absurd c h
    · have e := eq_of_cN he nb c
      subst e
      rw [ins_same, _root_.add_zero, pwW_om, pwW_zero, wjoin_nil (wc _), cps_succ (k := k + 1), ex_om]
      exact ⟨rfl, rfl, om_ne _ _ _⟩
    · rw [ins_top (.inr (by rw [ex_om, cN_swap, c]; rfl)), pwW_om, w1, ex_om]
      exact ⟨rfl, rfl, om_ne _ _ _⟩
  · rw [la_om r0] at h
    obtain ⟨i1, i2, i3⟩ := jh r0 h
    rw [ins_top (.inr (by rw [i2]; exact hb.resolve_left r0)), pwW_om, pwW_om, i1, ex_om]
    exact ⟨wjoin_as (pwW_spec hr).1.1 wb _ _, rfl, om_ne _ _ _⟩
/-- **P + ω^b is good.** -/
theorem gl_sum (hP : Gl P) (hb : Gl b) (h : xl P = 0 ∨ cN (la (xl P)) (xl b) ≠ .lt) : Gl (Kl P b) := by
  refine ⟨lb_Kl.mpr ⟨hP.1, hb.1⟩, by rw [xl_Kl]; exact nf_ad hP.2.1 (nf_pow hb), ?_⟩
  by_cases p0 : xl P = 0
  · have e : ww P = 0 := by rw [← hP.2.2, p0, pwW_zero]
    have := (gl_pow hb).2.2
    rw [xl_pow, ww_Kl, ww_L0] at this
    rw [xl_Kl, ww_Kl, p0, ad_zero, e, this]
  · rw [xl_Kl, ww_Kl, (pw_sum hb.2.1 hP.2.1 p0 (h.resolve_left p0)).1, hP.2.2, hb.2.2]
theorem cN_nlt0 (x : 𝔐.N) : cN x 0 ≠ .lt := by rw [cN_swap]; rcases cN_zero x with h | h <;> rw [h.1] <;> simp
/-- x + 1. -/
theorem gl_succ (h : Gl x) : Gl (Kl x L0) := gl_sum h gl_L0 (.inr (by rw [xl_L0]; exact cN_nlt0 _))

/-! ### The exponents -/

/-- ω^(x+1). -/
noncomputable def fL (x : 𝔐.N) : 𝔐.N := Kl L0 (Kl x L0)
/-- ω^(B+1) + ω^(S+1). -/
noncomputable def PI (B S : 𝔐.N) : 𝔐.N := Kl (fL B) (Kl S L0)
theorem gl_fL (h : Gl x) : Gl (fL x) := gl_pow (gl_succ h)
theorem xl_fL (x : 𝔐.N) : xl (fL x) = om (ad (xl x) (om 0 0 0)) 0 0 := by rw [fL, xl_pow, xl_Kl, xl_L0]
theorem nf1 : NF (om 0 0 0 : 𝔐.N) := nf_om.mpr ⟨nf_zero, nf_zero, .inl rfl⟩
theorem cN_nlt (h : cN y x ≠ .gt) : cN x y ≠ .lt := by rw [cN_swap]; revert h; cases cN y x <;> simp
theorem ad1_mono (hx : NF x) (hy : NF y) (h : cN x y ≠ .gt) : cN (ad x (om 0 0 0)) (ad y (om 0 0 0)) ≠ .gt :=
  NT.add_mono_left (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) h ⟨_, nf1⟩
theorem gl_PI (hB : Gl B) (hS : Gl S) (h : cN (xl S) (xl B) ≠ .gt) : Gl (PI B S) :=
  gl_sum (gl_fL hB) (gl_succ hS) (.inr (by rw [xl_fL, la_om0, xl_Kl, xl_L0]; exact cN_nlt (ad1_mono hS.2.1 hB.2.1 h)))
theorem om_mono (h : cN x y ≠ .gt) : cN (om x 0 0) (om y 0 0) ≠ .gt := by
  rw [cN_om]
  have : sel (cO (0 : 𝔐.N) 0) .lt (cN (0 : 𝔐.N) 0) .gt ≠ .gt := by rw [cN_refl]; unfold cO; simp
  revert h; cases cN x y <;> simp_all
/-- The sum with the larger one first. -/
noncomputable def srt (x y : 𝔐.N) : 𝔐.N := sel (cN (xl x) (xl y)) (PI y x) (PI x y) (PI x y)
theorem fn_fL : Fn fun v : Fin 1 → 𝔐.N => fL (v 0) := by unfold fL L0; rdd [fn_Kl.app2]
theorem fn_PI : Fn fun v : Fin 2 → 𝔐.N => PI (v 0) (v 1) := by unfold PI L0; rdd [fn_Kl.app2, fn_fL.app1]
theorem fn_srt : Fn fun v : Fin 2 → 𝔐.N => srt (v 0) (v 1) := by unfold srt; odd [Fn.sel, ofn_cN.app2, fn_xl.app1, fn_PI.app2, fn_fL.app1, fn_Kl.app2, fn_tb.app1, fn_fp.app2]
theorem srt_cases (x y : 𝔐.N) : ∃ B S, (B = x ∧ S = y ∨ B = y ∧ S = x) ∧ srt x y = PI B S ∧ cN (xl S) (xl B) ≠ .gt := by
  cases h : cN (xl x) (xl y)
  · exact ⟨y, x, .inr ⟨rfl, rfl⟩, by rw [srt, h]; rfl, by rw [h]; simp⟩
  · exact ⟨x, y, .inl ⟨rfl, rfl⟩, by rw [srt, h]; rfl, by rw [cN_swap, h]; simp⟩
  · exact ⟨x, y, .inl ⟨rfl, rfl⟩, by rw [srt, h]; rfl, by rw [cN_swap, h]; simp⟩

/-! ### Towers -/

open Classical in
theorem tow_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = node 0 (atom 0) (t2 t) (atom 0) then Kl L0 (F (t2 t)) else Kl L0 L0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = node 0 (atom 0) (t2 t) (atom 0) then Kl L0 (ent s (t2 t)) else Kl L0 L0) (by unfold L0; tdd [fn_Kl.app2, fn_tb.app1, fn_fp.app2])
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]; split_ifs with h
  · rw [val _ (t2_lt (by rw [h]; exact node_ne _ _ _ _))]
  · rfl
/-- **The tower of ω's whose tail is the comb t.** -/
noncomputable def tow (t : 𝔐.N) : 𝔐.N := tow_ex.choose t
theorem fn_tow : Fn fun v : Fin 1 → 𝔐.N => tow (v 0) := tow_ex.choose_spec.1
theorem tow_cases (t : 𝔐.N) : (t = node 0 (atom 0) (t2 t) (atom 0) ∧ tow t = Kl L0 (tow (t2 t))) ∨ tow t = Kl L0 L0 := by
  by_cases h : t = node 0 (atom 0) (t2 t) (atom 0)
  · exact .inl ⟨h, by rw [tow, tow_ex.choose_spec.2, if_pos h]; rfl⟩
  · exact .inr (by rw [tow, tow_ex.choose_spec.2, if_neg h])
/-- Towers are good, and x ≤ ω^x for them. -/
theorem tow_good (t : 𝔐.N) : Gl (tow t) ∧ cN (xl (tow t)) (om (xl (tow t)) 0 0) ≠ .gt := by
  refine strong1 (R := fun t => Gl (tow t) ∧ cN (xl (tow t)) (om (xl (tow t)) 0 0) ≠ .gt) (by simp only [ne_eq]; odd [sig_gl.ap1, OFn.sig, ofn_cN.app2, fn_xl.app1, fn_tow.app1, Fn.om]) (fun t ih => ?_) t
  rcases tow_cases t with ⟨h, e⟩ | e <;> rw [e]
  · obtain ⟨a, b⟩ := ih (t2 t) (t2_lt (by rw [h]; exact node_ne _ _ _ _))
    exact ⟨gl_pow a, by rw [xl_pow]; exact om_mono b⟩
  · exact ⟨gl_pow gl_L0, by rw [xl_pow, xl_L0]; exact om_mono (by rcases cN_zero (om 0 0 0 : 𝔐.N) with h | h <;> rw [h.1] <;> simp)⟩
theorem tow_ne (t : 𝔐.N) : tow t ≠ L0 := by rcases tow_cases t with ⟨-, e⟩ | e <;> rw [e] <;> exact Kl_ne

/-! ### The exponents of the terms -/

/-- ω^(P+1) + T. -/
noncomputable def VV (P T : 𝔐.N) : 𝔐.N := Kl (fL P) T
theorem gl_VV (hx : Gl x) (c : 𝔐.N) : Gl (VV (srt x (tow c)) (tow c)) := by
  obtain ⟨gT, lT⟩ := tow_good c
  obtain ⟨B, S, h, e, k⟩ := srt_cases x (tow c)
  have gB : Gl B := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have gS : Gl S := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  have gP : Gl (PI B S) := gl_PI gB gS k
  have TB : cN (xl (tow c)) (xl B) ≠ .gt := by
    rcases h with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact k
    · rw [cN_refl]; simp
  rw [e]
  refine gl_sum (gl_fL gP) gT (.inr ?_)
  rw [xl_fL, la_om0]
  refine cN_nlt ?_
  -- T ≤ ω^T ≤ ω^(B+1) ≤ Π ≤ Π + 1
  let one : NT 𝔐 := ⟨_, nf1⟩
  let b : NT 𝔐 := ⟨_, gB.2.1⟩
  let s : NT 𝔐 := ⟨_, gS.2.1⟩
  let q : NT 𝔐 := ⟨_, gP.2.1⟩
  let t : NT 𝔐 := ⟨_, gT.2.1⟩
  have h1 : t ≤ NT.pw t := lT
  have h2 : NT.pw t ≤ NT.pw (b + one) := om_mono (show t ≤ b + one from le_trans (show t ≤ b from TB) (NT.le_add_r _ _))
  have h3 : q = NT.pw (b + one) + NT.pw (s + one) := NT.ext (by change xl (PI B S) = ad (om (ad (xl B) (om 0 0 0)) 0 0) (om (ad (xl S) (om 0 0 0)) 0 0); rw [PI, xl_Kl, xl_fL, xl_Kl, xl_L0])
  have h4 : q ≤ q + one := NT.le_add_r _ _
  exact (h1.trans h2).trans ((h3 ▸ NT.le_add_r _ _).trans h4)

/-! ### The terms -/

/-- c is a comb of length at least 1, the tail of a tower. -/
def Cb (c : 𝔐.N) : Prop := tb (tow c) = c ∧ c ≠ atom 0
theorem sig_cb : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Cb (v 0) := by unfold Cb; simp only [ne_eq]; tdd [fn_tb.app1, fn_tow.app1]
theorem cb_node (h : Cb c) : ∃ d, c = node 0 (atom 0) d (atom 0) := by
  rcases tow_cases c with ⟨e, -⟩ | e
  · exact ⟨_, e⟩
  · have := h.1; rw [e, tb_Kl, if_pos rfl] at this; exact absurd this.symm h.2
open Classical in
theorem tt_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = cc then 1 else if t = hh (t1 t) (t2 t) ∧ F (t1 t) = 1 ∧ F (t2 t) = 1 then 1 else if t = kk (t1 t) (t2 t) ∧ Cb (t2 t) ∧ F (t1 t) = 1 then 1 else 0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = cc then 1 else if t = hh (t1 t) (t2 t) ∧ ent s (t1 t) = 1 ∧ ent s (t2 t) = 1 then 1 else if t = kk (t1 t) (t2 t) ∧ Cb (t2 t) ∧ ent s (t1 t) = 1 then 1 else 0) (by unfold hh kk cc; tdd [sig_cb.ap1])
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  by_cases t0 : t = 0
  · have k (j x y z : 𝔐.N) : t ≠ node j x y z := fun h => node_ne j x y z (h.symm.trans t0)
    simp only [hh, kk, k, false_and, if_false]
  · rw [val _ (t1_lt t0), val _ (t2_lt t0)]
/-- **The terms over o, p and the v_c.** -/
def Tt (t : 𝔐.N) : Prop := tt_ex.choose t = 1
theorem sig_tt : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Tt (v 0) := by unfold Tt; rdd [(tt_ex (𝔐 := 𝔐)).choose_spec.1.app1]
theorem tt_iff : Tt t ↔ t = cc ∨ (∃ x y, t = hh x y ∧ Tt x ∧ Tt y) ∨ ∃ x c, t = kk x c ∧ Cb c ∧ Tt x := by
  have h1 : (0 : 𝔐.N) ≠ 1 := one_ne.symm
  have e := tt_ex.choose_spec.2 t
  constructor
  · intro h
    rw [Tt, e] at h
    split_ifs at h with a b c
    · exact .inl a
    · exact .inr (.inl ⟨_, _, b⟩)
    · exact .inr (.inr ⟨_, _, c⟩)
    · exact absurd h h1
  · intro h
    rw [Tt, e]
    split_ifs with a b c
    all_goals first | rfl | skip
    exfalso
    rcases h with h | ⟨x, y, rfl, h⟩ | ⟨x, y, rfl, h⟩
    · exact a h
    · exact b (by rw [hh, t1_node, t2_node]; exact ⟨rfl, h⟩)
    · exact c (by rw [kk, t1_node, t2_node]; exact ⟨rfl, h⟩)

open Classical in
theorem ta_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ t, F t = if t = node 0 (t1 t) (t2 t) (t3 t) then srt (F (t1 t)) (F (t2 t)) else
    if t = node 1 (t1 t) (t2 t) (t3 t) then VV (srt (F (t1 t)) (tow (t2 t))) (tow (t2 t)) else PI L0 L0 := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun t s => if t = node 0 (t1 t) (t2 t) (t3 t) then srt (ent s (t1 t)) (ent s (t2 t)) else
    if t = node 1 (t1 t) (t2 t) (t3 t) then VV (srt (ent s (t1 t)) (tow (t2 t))) (tow (t2 t)) else PI L0 L0) (by unfold VV L0; tdd [fn_srt.app2, fn_tow.app1, fn_PI.app2, fn_fL.app1, fn_Kl.app2, fn_tb.app1, fn_fp.app2])
  refine ⟨F, hF, fun t => ?_⟩
  obtain ⟨s, h, val⟩ := e t
  rw [h]
  have h0 {j : 𝔐.N} (b : t = node j (t1 t) (t2 t) (t3 t)) : t ≠ 0 := by rw [b]; exact node_ne _ _ _ _
  split_ifs with a b
  · rw [val _ (t1_lt (h0 a)), val _ (t2_lt (h0 a))]
  · rw [val _ (t1_lt (h0 b))]
  · rfl
/-- **The exponent of a term.** -/
noncomputable def ta (t : 𝔐.N) : 𝔐.N := ta_ex.choose t
theorem fn_ta : Fn fun v : Fin 1 → 𝔐.N => ta (v 0) := ta_ex.choose_spec.1
theorem ta_cc : ta (cc : 𝔐.N) = PI L0 L0 := by rw [ta, ta_ex.choose_spec.2, if_neg cc_node, if_neg cc_node]
theorem ta_hh (x y : 𝔐.N) : ta (hh x y) = srt (ta x) (ta y) := by rw [ta, ta_ex.choose_spec.2, hh, t1_node, t2_node, t3_node, if_pos rfl]; rfl
theorem ta_kk (x c : 𝔐.N) : ta (kk x c) = VV (srt (ta x) (tow c)) (tow c) := by
  rw [ta, ta_ex.choose_spec.2, kk, t1_node, t2_node, t3_node, if_neg fun h => one_ne (node_inj.mp h).1, if_pos rfl]; rfl
theorem gl_PI0 : Gl (PI L0 L0 : 𝔐.N) := gl_PI gl_L0 gl_L0 (by rw [cN_refl]; simp)
theorem gl_srt (hx : Gl x) (hy : Gl y) : Gl (srt x y) := by
  obtain ⟨B, S, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, e, k⟩ := srt_cases x y <;> rw [e] <;> exact gl_PI ‹_› ‹_› k
/-- **The exponents of the terms are good.** -/
theorem gl_ta (h : Tt t) : Gl (ta t) := by
  refine strong1 (R := fun t => Tt t → Gl (ta t)) (by rdd [sig_tt.ap1, sig_gl.ap1, fn_ta.app1]) (fun t ih h => ?_) t h
  rcases tt_iff.mp h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, c, rfl, -, a⟩
  · rw [ta_cc]; exact gl_PI0
  · rw [ta_hh]; exact gl_srt (ih _ (lt_node _ _ _ _).1 a) (ih _ (lt_node _ _ _ _).2.1 b)
  · rw [ta_kk]; exact gl_VV (ih _ (lt_node _ _ _ _).1 a) c

/-! ### Shapes -/

/-- b₀ over a b₁. -/
def Nsh (X : 𝔐.N) : Prop := ∃ a b c y z, X = node 0 (node 1 a b c) y z
/-- b₁ over such a b₀, with a node in the second place. -/
def Ksh (X : 𝔐.N) : Prop := ∃ N j a b c z, Nsh N ∧ X = node 1 N (node j a b c) z
theorem fL_eq (x : 𝔐.N) : fL x = node 1 (node 0 (atom 1) (atom 0) (atom 0)) (node 1 x (atom 1) (atom 0)) (atom 0) := by
  rw [fL, Kl, fp_ne Kl_ne, tb_Kl, if_pos rfl, Kl, fp_L0]; rfl
theorem PI_eq (B S : 𝔐.N) : PI B S = node 1 (node 0 (fL B) (atom 0) (atom 0)) (node 1 S (atom 1) (atom 0)) (atom 0) := by
  rw [PI, Kl, fp_ne Kl_ne, tb_Kl, if_pos rfl, Kl, fp_L0]; rfl
theorem VV_eq (h : T ≠ L0) (P : 𝔐.N) : VV P T = node 1 (node 0 (fL P) (tb T) (atom 0)) T (atom 0) := by rw [VV, Kl, fp_ne h]
theorem nsh_fL (B y z : 𝔐.N) : Nsh (node 0 (fL B) y z) := ⟨_, _, _, _, _, by rw [fL_eq]⟩
theorem ksh_PI (B S : 𝔐.N) : Ksh (PI B S) := ⟨_, _, _, _, _, _, nsh_fL _ _ _, PI_eq B S⟩
theorem ksh_VV (c P : 𝔐.N) : Ksh (VV P (tow c)) := by
  have e := VV_eq (tow_ne c) P
  obtain ⟨d, h⟩ : ∃ d, tow c = Kl L0 d := by rcases tow_cases c with ⟨-, e⟩ | e; exacts [⟨_, e⟩, ⟨_, e⟩]
  have h' : tow c = node 1 (fp L0 d) d (atom 0) := h
  rw [e]; exact ⟨node 0 (fL P) (tb (tow c)) (atom 0), 1, _, _, _, _, nsh_fL _ _ _, congrArg (fun T => node 1 (node 0 (fL P) (tb (tow c)) (atom 0)) T (atom 0)) h'⟩
theorem no1 {i : 𝔐.N} (h : Nsh X ∨ Ksh X) : ¬ Emb X (atom i) := by
  rcases h with ⟨a, b, c, y, z, rfl⟩ | ⟨N, j, a, b, c, z, -, rfl⟩ <;> exact not_atom
/-- They go into b₁(y, a₁, a₀) only through y. -/
theorem in_u (h : Nsh X ∨ Ksh X) (k : Emb X (node 1 y (atom 1) (atom 0))) : Emb X y := by
  have n := no1 h (i := 1); have n' := no1 h (i := 0)
  rcases h with ⟨a, b, c, y, z, rfl⟩ | ⟨N, j, a, b, c, z, -, rfl⟩
  · rcases emb_nn.mp k with (k | k | k) | ⟨k, -⟩
    exacts [k, absurd k n, absurd k n', absurd k one_ne.symm]
  · rcases emb_nn.mp k with (k | k | k) | ⟨-, -, k, -⟩
    exacts [k, absurd k n, absurd k n', absurd k not_atom]
/-- They go into ω^(y+1) only through y. -/
theorem in_f (h : Nsh X ∨ Ksh X) (k : Emb X (fL y)) : Emb X y := by
  rw [fL_eq] at k
  have n := no1 h (i := 1); have n' := no1 h (i := 0); have u := in_u (y := y) h
  have low : ¬ Emb X (node 0 (atom 1) (atom 0) (atom 0)) := fun k => by
    rcases h with ⟨a, b, c, y, z, rfl⟩ | ⟨N, j, a, b, c, z, -, rfl⟩
    · rcases emb_nn.mp k with (k | k | k) | ⟨-, k, -⟩
      exacts [n k, n' k, n' k, not_atom k]
    · rcases emb_nn.mp k with (k | k | k) | ⟨k, -⟩
      exacts [n k, n' k, n' k, one_ne k]
  rcases h with ⟨a, b, c, y, z, rfl⟩ | ⟨N, j, a, b, c, z, hN, rfl⟩
  · rcases emb_nn.mp k with (k | k | k) | ⟨k, -⟩
    exacts [absurd k low, u k, absurd k n', absurd k one_ne.symm]
  · rcases emb_nn.mp k with (k | k | k) | ⟨-, k, -⟩
    · exact absurd k low
    · exact u k
    · exact absurd k n'
    · obtain ⟨a, b, c, y, z, rfl⟩ := hN
      rcases emb_nn.mp k with (k | k | k) | ⟨-, k, -⟩ <;> exact absurd k not_atom
/-- ω^(x+1) into ω^(y+1) only if x into y. -/
theorem f_f (h : Emb (fL x) (fL y)) : Emb x y := by
  rw [fL_eq, fL_eq] at h
  have sub {t : 𝔐.N} (h : Emb (node 1 (node 0 (atom 1) (atom 0) (atom 0)) (node 1 x (atom 1) (atom 0)) (atom 0)) t) : Emb x t := (emb_sub (emb_sub h).2.1).1
  have uu (h : Emb (node 1 x (atom 1) (atom 0)) (node 1 y (atom 1) (atom 0))) : Emb x y := by
    rcases emb_nn.mp h with (h | h | h) | ⟨-, h, -⟩
    exacts [(emb_sub h).1, absurd h not_atom, absurd h not_atom, h]
  rcases emb_nn.mp h with (h | h | h) | ⟨-, -, h, -⟩
  · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
    exacts [absurd h not_atom, absurd h not_atom, absurd h not_atom, absurd h one_ne]
  · rcases emb_nn.mp h with (h | h | h) | ⟨-, -, h, -⟩
    exacts [sub h, absurd h not_atom, absurd h not_atom, absurd h not_atom]
  · exact absurd h not_atom
  · exact uu h
/-- They do not go into a comb. -/
theorem no_tb (t : 𝔐.N) (h : Nsh X ∨ Ksh X) : ¬ Emb X (tb t) := by
  have one : ∀ t a b c : 𝔐.N, ¬ Emb (node 1 a b c) (tb t) := fun t a b c => by
    refine strong1 (R := fun t => ¬ Emb (node 1 a b c) (tb t)) (by tdd [sig_emb.ap2, fn_tb.app1]) (fun t ih => ?_) t
    rw [tb, tb_ex.choose_spec.2]
    split_ifs with h k
    · exact not_atom
    · intro e
      rcases emb_nn.mp e with (e | e | e) | ⟨e, -⟩
      exacts [not_atom e, ih _ (t2_lt (by rw [h]; exact node_ne _ _ _ _)) e, not_atom e, one_ne e]
    · exact not_atom
  rcases h with ⟨a, b, c, y, z, rfl⟩ | ⟨N, j, a, b, c, z, -, rfl⟩
  · exact fun k => one _ _ _ _ (emb_sub k).1
  · exact one _ _ _ _
/-- **They do not go into a tower.** -/
theorem no_tow (t : 𝔐.N) (h : Nsh X ∨ Ksh X) : ¬ Emb X (tow t) := by
  have N0 : ∀ t a b c y z : 𝔐.N, ¬ Emb (node 0 (node 1 a b c) y z) (tow t) := fun t a b c y z => by
    refine strong1 (R := fun t => ¬ Emb (node 0 (node 1 a b c) y z) (tow t)) (by tdd [sig_emb.ap2, fn_tow.app1]) (fun t ih => ?_) t
    have nt (t : 𝔐.N) := no_tb (X := node 0 (node 1 a b c) y z) t (.inl ⟨_, _, _, _, _, rfl⟩)
    rcases tow_cases t with ⟨h, e⟩ | e <;> rw [e]
    · rw [Kl, fp_ne (tow_ne _)]; intro k
      rcases emb_nn.mp k with (k | k | k) | ⟨k, -⟩
      · rcases emb_nn.mp k with (k | k | k) | ⟨-, k, -⟩
        exacts [not_atom k, nt _ k, not_atom k, not_atom k]
      · exact ih _ (t2_lt (by rw [h]; exact node_ne _ _ _ _)) k
      · exact not_atom k
      · exact one_ne k.symm
    · rw [Kl, fp_L0]; intro k
      rcases emb_nn.mp k with (k | k | k) | ⟨k, -⟩
      exacts [not_atom k, not_atom k, not_atom k, one_ne k.symm]
  rcases h with ⟨a, b, c, y, z, rfl⟩ | ⟨N, j, a, b, c, z, ⟨a', b', c', y', z', rfl⟩, rfl⟩
  · exact N0 _ _ _ _ _ _
  · exact fun k => N0 _ _ _ _ _ _ (emb_sub k).1
/-- A b₀ over ω^(x+1) with the comb t beside it, into a b₀ of the same kind. -/
theorem in_0 {a y : 𝔐.N} (h : Emb (node 0 (fL x) a (atom 0)) (node 0 (fL y) (tb t) (atom 0))) : Emb (node 0 (fL x) a (atom 0)) y ∨ (Emb x y ∧ Emb a (tb t)) := by
  have N : Nsh (node 0 (fL x) a (atom 0)) := nsh_fL _ _ _
  rcases emb_nn.mp h with (h | h | h) | ⟨-, h, h', -⟩
  exacts [.inl (in_f (.inl N) h), absurd h (no_tb _ (.inl N)), absurd h (no1 (.inl N)), .inr ⟨f_f h, h'⟩]
theorem tb_L0 : tb (L0 : 𝔐.N) = atom 0 := by rw [tb, tb_ex.choose_spec.2, if_neg L0_ne]
/-- A b₀ into ω^(B+1) + ω^(S+1). -/
theorem N_PI (h : Nsh X) (k : Emb X (PI B S)) : Emb X (node 0 (fL B) (tb L0) (atom 0)) ∨ Emb X S := by
  rw [PI_eq] at k; rw [tb_L0]
  have u := in_u (y := S) (.inl h); have n := no1 (.inl h) (i := 0)
  obtain ⟨a, b, c, y, z, rfl⟩ := h
  rcases emb_nn.mp k with (k | k | k) | ⟨k, -⟩
  exacts [.inl k, .inr (u k), absurd k n, absurd k one_ne.symm]
/-- A b₀ into ω^(P+1) + T, T a tower. -/
theorem N_VV (h : Nsh X) (k : Emb X (VV P (tow c))) : Emb X (node 0 (fL P) (tb (tow c)) (atom 0)) := by
  rw [VV_eq (tow_ne c)] at k
  have u := no_tow c (.inl h); have n := no1 (.inl h) (i := 0)
  obtain ⟨a, b, d, y, z, rfl⟩ := h
  rcases emb_nn.mp k with (k | k | k) | ⟨k, -⟩
  exacts [k, absurd k u, absurd k n, absurd k one_ne.symm]
/-- ω^(B+1) + ω^(S+1) into another such sum. -/
theorem PI_PI {B' S' : 𝔐.N} (h : Emb (PI B S) (PI B' S')) : Emb (PI B S) B' ∨ Emb (PI B S) S' ∨ Emb B B' ∧ Emb S S' := by
  have K := ksh_PI B S
  have i0 := in_f (y := B') (.inr K); have u := in_u (y := S') (.inr K); have n := no1 (.inr K) (i := 0)
  have sB {t : 𝔐.N} (h : Emb (node 0 (fL B) (atom 0) (atom 0)) t) : Emb B t := by
    have := (emb_sub h).1; rw [fL_eq] at this; exact (emb_sub (emb_sub this).2.1).1
  rw [PI_eq B' S'] at h
  rw [PI_eq B S] at h i0 u n ⊢
  rcases emb_nn.mp h with (h | h | h) | ⟨-, h, h', -⟩
  · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
    exacts [.inl (i0 h), absurd h n, absurd h n, absurd h one_ne]
  · exact .inr (.inl (u h))
  · exact absurd h n
  · refine .inr (.inr ⟨?_, ?_⟩)
    · have k : Emb (node 0 (fL B) (atom 0) (atom 0)) (node 0 (fL B') (tb L0) (atom 0)) := by rw [tb_L0]; exact h
      exact (in_0 k).elim sB And.left
    · rcases emb_nn.mp h' with (h | h | h) | ⟨-, h, -⟩
      exacts [(emb_sub h).1, absurd h not_atom, absurd h not_atom, h]
/-- ω^(B+1) + ω^(S+1) into ω^(P+1) + T. -/
theorem PI_VV (h : Emb (PI B S) (VV P (tow c))) : Emb (PI B S) P ∨ Emb S (tow c) := by
  have K := ksh_PI B S
  have i0 := in_f (y := P) (.inr K); have u := no_tow c (.inr K); have n := no1 (.inr K) (i := 0); have b := no_tb (tow c) (.inr K)
  rw [VV_eq (tow_ne c)] at h
  rw [PI_eq B S] at h i0 u n b ⊢
  generalize tow c = T, tb (tow c) = D at *
  rcases emb_nn.mp h with (h | h | h) | ⟨-, -, h, -⟩
  · rcases emb_nn.mp h with (h | h | h) | ⟨h, -⟩
    · exact .inl (i0 h)
    · exact absurd h b
    · exact absurd h n
    · exact absurd h one_ne
  · exact absurd h u
  · exact absurd h n
  · exact .inr (emb_sub h).1

/-! ### Lemma 8 -/

theorem ksh_srt (x y : 𝔐.N) : Ksh (srt x y) := by obtain ⟨B, S, -, e, -⟩ := srt_cases x y; rw [e]; exact ksh_PI _ _
theorem ksh_ta (t : 𝔐.N) : Ksh (ta t) := by
  rw [ta, ta_ex.choose_spec.2]; split_ifs
  · exact ksh_srt _ _
  · exact ksh_VV (t2 t) _
  · exact ksh_PI _ _
theorem cc_tt (h : Tt t) : Exm cc t := by
  refine strong1 (R := fun t => Tt t → Exm cc t) (by unfold cc; tdd [sig_tt.ap1, sig_exm.ap2]) (fun t ih h => ?_) t h
  rcases tt_iff.mp h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, c, rfl, -, a⟩
  exacts [exm_atom.mpr rfl, exm_in (.inl (ih _ (lt_node _ _ _ _).1 a)), exm_in (.inl (ih _ (lt_node _ _ _ _).1 a))]
theorem ta_both (t s : 𝔐.N) : Tt t → Tt s → Emb (ta s) (ta t) → Exm s t := by
  refine strong2 (R := fun t s => Tt t → Tt s → (Emb (ta s) (ta t) → Exm s t) ∧ (s = node 1 (t1 s) (t2 s) (t3 s) → Emb (t1 (ta s)) (ta t) → Exm s t)) (by tdd [sig_tt.ap1, sig_emb.ap2, sig_exm.ap2, fn_ta.app1])
    (fun t ih s ht hs => ?_) t s |> fun h a b => (h a b).1
  have cc' : Exm (cc : 𝔐.N) cc := exm_atom.mpr rfl
  have iA {t' s' : 𝔐.N} (l : t' < t) (ht : Tt t') (hs : Tt s') (h : Emb (ta s') (ta t')) : Exm s' t' := (ih t' l s' ht hs).1 h
  have nt (x c : 𝔐.N) : ¬ Emb (ta x) (tow c) := no_tow c (.inr (ksh_ta x))
  have nl (x : 𝔐.N) : ¬ Emb (ta x) L0 := no1 (.inr (ksh_ta x))
  rcases tt_iff.mp hs with rfl | ⟨x, y, rfl, hx, hy⟩ | ⟨x, c, rfl, hc, hx⟩
  · exact ⟨fun _ => cc_tt ht, fun h => absurd h cc_node⟩
  · -- p(x,y)
    refine ⟨fun h => ?_, fun h => absurd (node_inj.mp h).1 one_ne.symm⟩
    have iS {t' : 𝔐.N} (l : t' < t) (ht : Tt t') (h : Emb (ta (hh x y)) (ta t')) : Exm (hh x y) t' := iA l ht hs h
    rw [ta_hh] at h iS
    obtain ⟨B, S, hBS, e, -⟩ := srt_cases (ta x) (ta y)
    have K := ksh_PI B S
    rw [e] at h iS
    have nB (c : 𝔐.N) : ¬ Emb B (tow c) ∧ ¬ Emb S (tow c) := by rcases hBS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨nt _ _, nt _ _⟩
    rcases tt_iff.mp ht with rfl | ⟨a, b, rfl, ha, hb⟩ | ⟨a, d, rfl, hd, ha⟩
    · rw [ta_cc] at h
      rcases PI_PI h with h | h | ⟨h, -⟩
      · exact absurd h (no1 (.inr K))
      · exact absurd h (no1 (.inr K))
      · rcases hBS with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact absurd h (nl _)
    · obtain ⟨la, lb, -⟩ : a < hh a b ∧ b < hh a b ∧ _ := lt_node _ _ _ _
      rw [ta_hh] at h
      obtain ⟨B', S', hBS', e', -⟩ := srt_cases (ta a) (ta b)
      rw [e'] at h
      rcases PI_PI h with h | h | ⟨h1, h2⟩
      · rcases hBS' with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [exm_in (.inl (iS la ha h)), exm_in (.inr (.inl (iS lb hb h)))]
      · rcases hBS' with ⟨-, rfl⟩ | ⟨-, rfl⟩
        exacts [exm_in (.inr (.inl (iS lb hb h))), exm_in (.inl (iS la ha h))]
      · rcases hBS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hBS' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact exm_nn.mpr (.inr (.inl ⟨rfl, iA la ha hx h1, iA lb hb hy h2, cc'⟩))
        · exact exm_nn.mpr (.inr (.inr ⟨rfl, rfl, iA lb hb hx h1, iA la ha hy h2, cc'⟩))
        · exact exm_nn.mpr (.inr (.inr ⟨rfl, rfl, iA lb hb hx h2, iA la ha hy h1, cc'⟩))
        · exact exm_nn.mpr (.inr (.inl ⟨rfl, iA la ha hx h2, iA lb hb hy h1, cc'⟩))
    · have la : a < kk a d := (lt_node _ _ _ _).1
      rw [ta_kk] at h
      rcases PI_VV h with h | h
      · obtain ⟨B', S', hBS', e', -⟩ := srt_cases (ta a) (tow d)
        rw [e'] at h
        rcases PI_PI h with h | h | ⟨h, h'⟩
        · rcases hBS' with ⟨rfl, -⟩ | ⟨rfl, -⟩
          exacts [exm_in (.inl (iS la ha h)), absurd h (no_tow _ (.inr K))]
        · rcases hBS' with ⟨-, rfl⟩ | ⟨-, rfl⟩
          exacts [absurd h (no_tow _ (.inr K)), exm_in (.inl (iS la ha h))]
        · rcases hBS' with ⟨-, rfl⟩ | ⟨rfl, -⟩
          exacts [absurd h' (nB d).2, absurd h (nB d).1]
      · exact absurd h (nB d).2
  · -- v_c(x): it is enough to follow the b₀
    obtain ⟨c', ec⟩ := cb_node hc
    have ca {i : 𝔐.N} : ¬ Emb c (atom i) := by rw [ec]; exact not_atom
    obtain ⟨B, S, hBS, e, -⟩ := srt_cases (ta x) (tow c)
    have eT : ta (kk x c) = node 1 (node 0 (fL (PI B S)) c (atom 0)) (tow c) (atom 0) := by rw [ta_kk, e, VV_eq (tow_ne c), hc.1]
    have N : Nsh (node 0 (fL (PI B S)) c (atom 0)) := nsh_fL _ _ _
    have xP {t : 𝔐.N} (h : Emb (PI B S) t) : Emb (ta x) t := by
      rw [PI_eq] at h
      rcases hBS with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · have := (emb_sub (emb_sub h).1).1; rw [fL_eq] at this; exact (emb_sub (emb_sub this).2.1).1
      · exact (emb_sub (emb_sub h).2.1).1
    have beta : Emb (node 0 (fL (PI B S)) c (atom 0)) (ta t) → Exm (kk x c) t := by
      intro h
      have iN {t' : 𝔐.N} (l : t' < t) (ht : Tt t') (h : Emb (node 0 (fL (PI B S)) c (atom 0)) (ta t')) : Exm (kk x c) t' :=
        (ih t' l _ ht hs).2 (by simp [kk]) (by rw [eT, t1_node]; exact h)
      -- into a sum: into one of the two
      have NP {B' S' : 𝔐.N} (h : Emb (node 0 (fL (PI B S)) c (atom 0)) (PI B' S')) : Emb (node 0 (fL (PI B S)) c (atom 0)) B' ∨ Emb (node 0 (fL (PI B S)) c (atom 0)) S' := by
        rcases N_PI N h with h | h
        · rcases in_0 h with h | ⟨-, h⟩
          · exact .inl h
          · rw [tb_L0] at h; exact absurd h ca
        · exact .inr h
      rcases tt_iff.mp ht with rfl | ⟨a, b, rfl, ha, hb⟩ | ⟨a, d, rfl, hd, ha⟩
      · rw [ta_cc] at h
        exact (NP h).elim (fun h => absurd h (no1 (.inl N))) fun h => absurd h (no1 (.inl N))
      · obtain ⟨la, lb, -⟩ : a < hh a b ∧ b < hh a b ∧ _ := lt_node _ _ _ _
        rw [ta_hh] at h
        obtain ⟨B', S', hBS', e', -⟩ := srt_cases (ta a) (ta b)
        rw [e'] at h
        rcases hBS' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases NP h with h | h
        exacts [exm_in (.inl (iN la ha h)), exm_in (.inr (.inl (iN lb hb h))), exm_in (.inr (.inl (iN lb hb h))), exm_in (.inl (iN la ha h))]
      · have la : a < kk a d := (lt_node _ _ _ _).1
        rw [ta_kk] at h
        obtain ⟨B', S', hBS', e', -⟩ := srt_cases (ta a) (tow d)
        rw [e'] at h
        rcases in_0 (N_VV N h) with h | ⟨h, k⟩
        · rcases hBS' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases NP h with h | h
          exacts [exm_in (.inl (iN la ha h)), absurd h (no_tow _ (.inl N)), absurd h (no_tow _ (.inl N)), exm_in (.inl (iN la ha h))]
        · rw [hd.1] at k
          have xa : Emb (ta x) (ta a) := by
            rcases PI_PI h with h | h | ⟨h1, h2⟩
            · rcases hBS' with ⟨rfl, -⟩ | ⟨rfl, -⟩
              exacts [xP h, absurd (xP h) (nt _ _)]
            · rcases hBS' with ⟨-, rfl⟩ | ⟨-, rfl⟩
              exacts [absurd (xP h) (nt _ _), xP h]
            · rcases hBS with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> rcases hBS' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [h1, absurd h1 (nt _ _), absurd h2 (nt _ _), h2]
          exact exm_nn.mpr (.inr (.inl ⟨rfl, iA la ha hx xa, emb_exm k, cc'⟩))
    exact ⟨fun h => beta (by rw [eT] at h; exact (emb_sub h).1), fun _ h => beta (by rw [eT, t1_node] at h; exact h)⟩
/-- **Lemma 8**: if the exponent of s goes into that of t, as trees, then s is embedded in t, where the two places of p may be exchanged. -/
theorem ta_refl (hs : Tt s) (ht : Tt t) (h : Emb (ta s) (ta t)) : Exm s t := ta_both t s ht hs h
/-- The label ω^(a+1) of a term is one of those used in part 2, and it is embedded only if the exponents are. -/
theorem fb_ta (h : Tt t) : Fb (fL (ta t)) := ⟨gl_fL (gl_ta h), by rw [fL, tb_Kl, if_neg Kl_ne, tb_Kl, if_pos rfl]; rfl⟩

end LogicUnity.CrossRepo.WeakBase.NxE.Clo
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.Clo.gl_ta
#print axioms LogicUnity.CrossRepo.WeakBase.NxE.Clo.ta_refl
