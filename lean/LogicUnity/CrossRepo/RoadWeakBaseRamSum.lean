import LogicUnity.CrossRepo.RoadWeakBaseGtsSum

/-!
# WEAK BASE: the natural sum, ω^(a+1) and ε_(a+1) on all notations with the ternary Veblen function, in every model of RCA₀

`RoadWeakBaseGtsSum` has this for the notations with first arguments 0 (below Γ₀). Here it is for all notations of `RoadWeakBaseLopNot` (below φ(1,0,0,0)); the functions `vs`, `vS`, `vw`, `ve`, `vk` are those of that file.
* `Vn x`: x is a notation. `vn_vs`, `vs_l`, `vs_r`: the sum is one, and strictly monotone in both arguments.
* `vn_vw`, `vn_ve`, `vw_lt`, `ve_lt`, `below_vw`, `below_ve`, `lt_vw_vs`, `vw_lt_ve`: as there. New in the proofs: terms with a first argument that is not 0 (`tv_less1`, `tv_more1`).
* **`tiJ δ n`, `tiW δ n`**: the notations for transfinite induction up to n, where the premise has the notation δ. **`ti_cut`**, **`tiJ_lt`**: the two comparisons which that reduction needs.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ram
open LogicUnity.CrossRepo.WeakBase RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐] {x y z a b c p q r s : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false


/-! ### Notations -/

/-- **x is a notation**: a normal form of `RoadWeakBaseLopNot`; the first arguments need not be 0. -/
abbrev Vn (x : 𝔐.N) : Prop := NFV x
theorem sig_vn : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Vn (v 0) := sig_nfv
theorem vn_zero : Vn (0 : 𝔐.N) := nfv_zero
theorem vn_tv {d : 𝔐.N} : Vn (tv d b c r) ↔ (Vn d ∧ vLt d (tv d b c 0)) ∧ Vn b ∧ Vn c ∧ Vn r ∧ vLt b (tv d b c 0) ∧ vLt c (tv d b c 0) ∧ Hle r (cons d (cons b c)) := by
  have e : pt r = cons (hd r) 0 := rfl
  rw [Vn, nfv_tv, e]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, ⟨h7, h4, h5⟩, h6⟩; exact ⟨⟨h0, h7⟩, h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨⟨h0, h7⟩, h1, h2, h3, h4, h5, h6⟩; exact ⟨⟨h0, h1, h2, h3⟩, ⟨h7, h4, h5⟩, h6⟩
theorem vn_tv0 : Vn (tv 0 b c r) ↔ Vn b ∧ Vn c ∧ Vn r ∧ vLt b (tv 0 b c 0) ∧ vLt c (tv 0 b c 0) ∧ Hle r (cons 0 (cons b c)) := vn_tv.trans (and_iff_right ⟨vn_zero, zero_vLt⟩)
theorem vn_out (h : Vn x) : x = 0 ∨ ∃ d b c r, x = tv d b c r := (nfv_iff.mp h).imp id fun h => ⟨_, _, _, _, h.1⟩
/-- A notation is 0 or `cons p r`. -/
theorem vn_cases (h : Vn x) : x = 0 ∨ ∃ p r, x = cons p r ∧ Vn (cons p 0) ∧ Vn r ∧ Hle r p := by
  rcases vn_out h with e | ⟨d, b, c, r, rfl⟩
  · exact .inl e
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := vn_tv.mp h
    exact .inr ⟨_, r, rfl, vn_tv.mpr ⟨h0, h1, h2, vn_zero, h4, h5, .inl rfl⟩, h3, h6⟩
theorem vn_cons (h : Vn (cons p 0)) (k : Vn r) (l : Hle r p) : Vn (cons p r) := by
  rcases vn_out h with e | ⟨d, b, c, r', e⟩
  · exact absurd e (cons_ne _ _)
  · obtain ⟨rfl, rfl⟩ := cons_inj.mp e
    obtain ⟨h0, h1, h2, -, h4, h5, -⟩ := vn_tv.mp h
    exact vn_tv.mpr ⟨h0, h1, h2, k, h4, h5, l⟩
theorem vn_list (h : Vn x) : x = 0 ∨ ∃ q r, x = cons q r := (vn_cases h).imp id fun ⟨p, r, e, _⟩ => ⟨p, r, e⟩
/-- Below a term, for notations: the first term is below it. -/
theorem vlt_iff (h : Vn x) : vLt x (cons p 0) ↔ Hlt x p := by
  rcases vn_cases h with rfl | ⟨q, r, rfl, -, k, l⟩
  · exact iff_of_true zero_vLt (.inl rfl)
  · rw [vLt_cons, hlt_cons]
    refine ⟨fun h => h.elim id fun h => absurd h.2 ?_, .inl⟩
    rcases vn_list k with rfl | ⟨q, r, rfl⟩
    · exact vLt_irr
    · unfold vLt; rw [cV_cons_zero]; simp
/-- **The rest of a notation is smaller.** -/
theorem tail_lt : ∀ r p : 𝔐.N, Vn r → Hle r p → vLt r (cons p r) := by
  refine strong2 (R := fun r p => Vn r → Hle r p → vLt r (cons p r)) (by unfold Hle; odd [sig_vn.ap1, OFn.sig, ofn_cV.app2, sig_vLt.ap2]) fun r ih p h l => ?_
  rcases vn_cases h with rfl | ⟨q, s, rfl, -, k, m⟩
  · exact zero_vLt
  · rw [hle_cons] at l
    rw [vLt_cons]
    cases e : cV (cons q 0) (cons p 0)
    · exact .inl e
    · exact .inr ⟨rfl, ih _ (lt_cons_r _ _) q k m⟩
    · exact absurd e l

/-! ### The natural sum -/

/-- The same on the right, also for equal first terms. -/
theorem vs_right (hb : Hle b p) (hp : Vn (cons p 0)) : ∀ a : 𝔐.N, Vn a → Hle a p → vs a (cons p b) = cons p (vs a b) := by
  refine strong1 (R := fun a => Vn a → Hle a p → vs a (cons p b) = cons p (vs a b)) (by unfold Hle; odd [sig_vn.ap1, OFn.sig, ofn_cV.app2, fn_vs.app2]) fun a ih h l => ?_
  rcases vn_cases h with rfl | ⟨q, a', rfl, hq, k, m⟩
  · rw [vs_zl, vs_zl]
  · rw [hle_cons] at l
    cases e : cV (cons q 0) (cons p 0)
    · exact vs_right_lt (hlt_cons.mpr e)
    · obtain ⟨rfl, -⟩ := cons_inj.mp (eq_of_cV hq hp e)
      rw [vs_left (hle_cons.mpr l), ih _ (lt_cons_r _ _) k m, vs_left hb]
    · exact absurd e l
/-- **The sum of two notations is a notation**; its first term is the larger one. -/
theorem vn_vs' : ∀ a b : 𝔐.N, Vn a → Vn b → Vn (vs a b) ∧ (vs a b = 0 ∨ vs a b = cons (hd a) (tl (vs a b)) ∧ a ≠ 0 ∨ vs a b = cons (hd b) (tl (vs a b)) ∧ b ≠ 0) := by
  refine ind_sum2 (R := fun a b => Vn a → Vn b → Vn (vs a b) ∧ (vs a b = 0 ∨ vs a b = cons (hd a) (tl (vs a b)) ∧ a ≠ 0 ∨ vs a b = cons (hd b) (tl (vs a b)) ∧ b ≠ 0)) (by simp only [ne_eq]; odd [sig_vn.ap1, fn_vs.app2]) fun a b ih ha hb => ?_
  rcases vn_cases ha with rfl | ⟨p, a', rfl, hp, ha', la⟩
  · rw [vs_zl]; refine ⟨hb, ?_⟩
    rcases vn_list hb with rfl | ⟨q, r, rfl⟩; exacts [.inl rfl, .inr (.inr (by simp))]
  rcases vn_cases hb with rfl | ⟨q, b', rfl, hq, hb', lb⟩
  · rw [vs_zr]; exact ⟨ha, .inr (.inl (by simp))⟩
  rcases cV_total (cons q 0) (cons p 0) with l | l
  · obtain ⟨i1, i2⟩ := ih a' (cons q b') (add_lt_add_left (lt_cons_r _ _) _) ha' hb
    rw [vs_left (hle_cons.mpr l)]
    refine ⟨vn_cons hp i1 ?_, .inr (.inl (by simp))⟩
    rcases i2 with e | ⟨e, a0⟩ | ⟨e, -⟩
    · rw [e]; exact hle_zero
    · rw [e, hle_cons]; exact la.resolve_left a0
    · rw [e, hle_cons, hd_cons]; exact l
  · obtain ⟨i1, i2⟩ := ih (cons p a') b' (add_lt_add_right (lt_cons_r _ _) _) ha hb'
    rw [vs_right_lt (hlt_cons.mpr l)]
    refine ⟨vn_cons hq i1 ?_, .inr (.inr (by simp))⟩
    rcases i2 with e | ⟨e, -⟩ | ⟨e, b0⟩
    · rw [e]; exact hle_zero
    · rw [e, hle_cons, hd_cons]; exact l.le
    · rw [e, hle_cons]; exact lb.resolve_left b0
theorem vn_vs (h : Vn a) (k : Vn b) : Vn (vs a b) := (vn_vs' a b h k).1
theorem hlt_vs (h : Vn a) (k : Vn b) (l : Hlt a p) (m : Hlt b p) : Hlt (vs a b) p := by
  rcases (vn_vs' a b h k).2 with e | ⟨e, a0⟩ | ⟨e, b0⟩
  · exact .inl e
  · rw [e, hlt_cons]; exact l.resolve_left a0
  · rw [e, hlt_cons]; exact m.resolve_left b0
/-- **Below a single term the notations are closed under the sum.** -/
theorem below_vs (h : Vn a) (k : Vn b) (l : vLt a (cons p 0)) (m : vLt b (cons p 0)) : vLt (vs a b) (cons p 0) :=
  (vlt_iff (vn_vs h k)).mpr (hlt_vs h k ((vlt_iff h).mp l) ((vlt_iff k).mp m))

/-- **The sum is strictly monotone in both arguments.** -/
theorem vs_mono : ∀ a c b : 𝔐.N, Vn a → Vn c → Vn b → vLt a c → vLt (vs a b) (vs c b) ∧ vLt (vs b a) (vs b c) := by
  refine ind_sum3 (R := fun a c b => Vn a → Vn c → Vn b → vLt a c → vLt (vs a b) (vs c b) ∧ vLt (vs b a) (vs b c)) (by unfold vLt; odd [sig_vn.ap1, OFn.sig, ofn_cV.app2, fn_vs.app2]) fun a c b ih ha hc hb l => ?_
  rcases vn_cases hc with rfl | ⟨q, c', rfl, hq, hc', lc⟩
  · rcases vn_list ha with rfl | ⟨p, r, rfl⟩
    · exact absurd l vLt_irr
    · rw [vLt, cV_cons_zero] at l; cases l
  rcases vn_cases hb with rfl | ⟨f, b', rfl, hf, hb', lb⟩
  · simpa using l
  -- the first term of a is at most q
  have aq : Hle a q := by
    rcases vn_list ha with rfl | ⟨p, r, rfl⟩
    · exact hle_zero
    · rw [hle_cons]; rcases vLt_cons.mp l with h | h; exacts [h.le, by rw [h.1]; simp]
  rcases cV_total (cons q 0) (cons f 0) with m | m
  · -- the first term of b is the largest
    have i := ih a (cons q c') b' (add_lt_add_right (lt_cons_r _ _) _) ha hc hb' l
    rw [vs_right lb hf a ha (aq.tr m), vs_right lb hf _ hc (hle_cons.mpr m), vs_left (aq.tr m), vs_left (hle_cons.mpr m), vLt_same, vLt_same]
    exact i
  · -- the first term of c is the largest
    rw [vs_left (hle_cons.mpr m.le), vs_right lc hq _ hb (hle_cons.mpr m.le)]
    have small (h : Hlt a q) : vLt (vs a (cons f b')) (cons q (vs c' (cons f b'))) ∧ vLt (vs (cons f b') a) (cons q (vs (cons f b') c')) :=
      ⟨(hlt_vs ha hb h (hlt_cons.mpr m)).vlt (vn_list (vn_vs ha hb)), (hlt_vs hb ha (hlt_cons.mpr m) h).vlt (vn_list (vn_vs hb ha))⟩
    rcases vn_cases ha with rfl | ⟨p, a', rfl, hp, ha', la⟩
    · exact small hlt_zero
    · rcases vLt_cons.mp l with h | ⟨h, h'⟩
      · exact small (hlt_cons.mpr h)
      · obtain ⟨rfl, -⟩ := cons_inj.mp (eq_of_cV hp hq h)
        rw [vs_left (hle_cons.mpr m.le), vs_right la hp _ hb (hle_cons.mpr m.le), vLt_same, vLt_same]
        exact ih a' c' _ (add_lt_add_left (add_lt_add (lt_cons_r _ _) (lt_cons_r _ _)) _) ha' hc' hb h'
theorem vs_l (ha : Vn a) (hb : Vn b) (hc : Vn c) (h : vLt a c) : vLt (vs a b) (vs c b) := (vs_mono a c b ha hc hb h).1
theorem vs_r (ha : Vn a) (hb : Vn b) (hc : Vn c) (h : vLt a c) : vLt (vs b a) (vs b c) := (vs_mono a c b ha hc hb h).2
theorem zero_le_vn (h : Vn a) : cV 0 a ≠ .gt := by rcases vn_list h with rfl | ⟨p, r, rfl⟩; exacts [by rw [cV_refl]; simp, by rw [cV_zero_cons]; simp]
theorem pos_vn (h : Vn a) (a0 : a ≠ 0) : vLt 0 a := by rcases vn_list h with rfl | ⟨p, r, rfl⟩; exacts [absurd rfl a0, zero_vLt]
theorem lt_pos (ha : Vn a) (hb : Vn b) (h : vLt 0 a) : vLt b (vs a b) := by have := vs_l vn_zero hb ha h; rwa [vs_zl] at this
theorem lt_pos' (ha : Vn a) (hb : Vn b) (h : vLt 0 b) : vLt a (vs a b) := by have := vs_r vn_zero ha hb h; rwa [vs_zr] at this
theorem le_vs (ha : Vn a) (hb : Vn b) : cV a (vs a b) ≠ .gt := by
  by_cases b0 : b = 0
  · rw [b0, vs_zr, cV_refl]; simp
  · exact (lt_pos' ha hb (pos_vn hb b0)).le
theorem le_vs' (ha : Vn a) (hb : Vn b) : cV b (vs a b) ≠ .gt := by
  by_cases a0 : a = 0
  · rw [a0, vs_zl, cV_refl]; simp
  · exact (lt_pos ha hb (pos_vn ha a0)).le

/-! ### Successors, ω^(a+1) and ε_(a+1) -/

theorem vn_one : Vn (one' : 𝔐.N) := vn_tv0.mpr ⟨vn_zero, vn_zero, vn_zero, zero_vLt, zero_vLt, hle_zero⟩
theorem vn_vS (h : Vn a) : Vn (vS a) := vn_vs h vn_one
theorem lt_vS (h : Vn a) : vLt a (vS a) := lt_pos' h vn_one zero_vLt
theorem pos_vS (h : Vn a) : vLt 0 (vS a) := le_vLt (zero_le_vn h) (lt_vS h)
theorem vS_lt (h : Vn a) (k : Vn b) (l : vLt a b) : vLt (vS a) (vS b) := vs_l h vn_one k l
/-- Terms with first argument 0 against terms with another one. -/
theorem tv_less1 {d b b' c c' : 𝔐.N} (l : vLt 0 d) (hb : vLt b (tv d b' c' 0)) (hc : vLt c (tv d b' c' 0)) : vLt (tv 0 b c 0) (tv d b' c' 0) := by
  classical
  have e := cV_pt (tv 0 b c 0) (tv d b' c' 0); rw [pt_tv, pt_tv] at e
  rw [vLt, e, TV]; simp [U2, show cV 0 d = .lt from l, show cV b (tv d b' c' 0) = .lt from hb, show cV c (tv d b' c' 0) = .lt from hc]
theorem tv_more1 {d b b' c c' : 𝔐.N} (l : vLt 0 d) (h : vLt (tv d b c 0) c') : vLt (tv d b c 0) (tv 0 b' c' 0) := by
  classical
  have e := cV_pt (tv d b c 0) (tv 0 b' c' 0); rw [pt_tv, pt_tv] at e
  have h' : cV c' (tv d b c 0) = .gt := cV_gt.mpr h
  have c0 : c' ≠ 0 := by rintro rfl; rw [vLt, tv, cV_cons_zero] at h; cases h
  rw [vLt, e, TV]; simp only [a1_tv, a2_tv, a3_tv, pt_tv, cV_gt.mpr l, sel_gt, U2]
  cases cV b' (tv d b c 0) <;> simp [h', c0]
/-- a + 1 is no single term with a function other than φ_0. -/
theorem vS_term (h : Vn a) {d b c r : 𝔐.N} (e : vS a = tv d b c r) : (d = 0 ∧ b = 0) ∨ vLt (tv d b c 0) (vS a) := by
  by_cases r0 : r = 0
  · left
    rcases vn_cases h with rfl | ⟨p, a', rfl, hp, ha, l⟩
    · rw [vS, vs_zl, one', r0] at e; simp only [tv, cons_inj] at e; exact ⟨e.1.1.symm, e.1.2.1.symm⟩
    · have o : Hle (one' : 𝔐.N) p := by
        rcases vn_out hp with e | ⟨d, b, c, r, e⟩
        · exact absurd e (cons_ne _ _)
        · obtain ⟨rfl, -⟩ := cons_inj.mp e
          rw [one', tv, hle_cons]
          by_cases d0 : d = 0
          · rw [d0] at hp ⊢
            by_cases b0 : b = 0
            · rw [b0]; change cV (tv 0 0 0 0) (tv 0 0 c 0) ≠ .gt; rw [tv_same]; exact zero_le_vn (vn_tv0.mp hp).2.1
            · exact (tv_less (pos_vn (vn_tv0.mp hp).1 b0) zero_vLt).le
          · exact (tv_less1 (pos_vn (vn_tv.mp hp).1.1 d0) zero_vLt zero_vLt).le
      rw [vS, vs_left o] at e
      have k := (cons_inj.mp e).2
      have := pos_vS ha; rw [vS, k, r0] at this; exact absurd this vLt_irr
  · right
    have v := vn_vS h; rw [e] at v ⊢
    exact vLt_same.mpr (pos_vn (vn_tv.mp v).2.2.2.1 r0)
/-- **Each notation up to a+1 is below φ_b(a+1).** -/
theorem lt_tv {b : 𝔐.N} (hb : Vn b) (h : Vn a) : ∀ x, Vn x → cV x (vS a) ≠ .gt → vLt x (tv 0 b (vS a) 0) := by
  have hs := vn_vS h
  refine strong1 (R := fun x => Vn x → cV x (vS a) ≠ .gt → vLt x (tv 0 b (vS a) 0)) (by odd [sig_vn.ap1, OFn.sig, ofn_cV.app2, sig_vLt.ap2]) fun x ih hx l => ?_
  rcases vn_out hx with rfl | ⟨d', b', c', r, rfl⟩
  · exact zero_vLt
  obtain ⟨⟨v0, v0'⟩, v1, v2, v3, v4, v5, v6⟩ := vn_tv.mp hx
  have t : cV (tv d' b' c' 0) (tv d' b' c' r) ≠ .gt := by rw [tv, tv, cV_cons, cV_refl]; exact zero_le_vn v3
  have g := cV_le_tr t l
  have c1 : vLt c' (vS a) := vLt_le v5 g
  have hv := vn_tv.mpr ⟨⟨v0, v0'⟩, v1, v2, vn_zero, v4, v5, hle_zero⟩
  -- the first term is below a+1, or it is a power of ω
  have m : (d' = 0 ∧ b' = 0) ∨ vLt (tv d' b' c' 0) (vS a) := by
    cases e' : cV (tv d' b' c' 0) (vS a)
    · exact .inr e'
    · exact vS_term h (eq_of_cV hv hs e').symm
    · exact absurd e' g
  have k : vLt (tv d' b' c' 0) (tv 0 b (vS a) 0) := by
    by_cases d0 : d' = 0
    · subst d0
      cases e : cV b' b
      · refine tv_less e (ih c' ?_ v2 c1.le)
        have := a3_lt (tv_ne 0 b' c' r); rwa [a3_tv] at this
      · rw [eq_of_cV v1 hb e]; rw [vLt, tv_same]; exact c1
      · refine tv_more (cV_gt.mp e) (m.resolve_left fun q => ?_)
        rw [q.2] at e; exact absurd e (zero_le_vn hb)
    · exact tv_more1 (pos_vn v0 d0) (m.resolve_left fun q => d0 q.1)
  exact vLt_cons.mpr (.inl k)
theorem vn_vw (h : Vn a) : Vn (vw a) := vn_tv0.mpr ⟨vn_zero, vn_vS h, vn_zero, zero_vLt, lt_tv vn_zero h _ (vn_vS h) (by rw [cV_refl]; simp), hle_zero⟩
theorem vn_ve (h : Vn a) : Vn (ve a) :=
  vn_tv0.mpr ⟨vn_one, vn_vS h, vn_zero, tv_less (show vLt 0 one' from zero_vLt) zero_vLt, lt_tv vn_one h _ (vn_vS h) (by rw [cV_refl]; simp), hle_zero⟩
theorem lt_vw (h : Vn a) : vLt a (vw a) := lt_tv vn_zero h a h (lt_vS h).le
theorem lt_ve (h : Vn a) : vLt a (ve a) := lt_tv vn_one h a h (lt_vS h).le
/-- **The notations below ω^(c+1) are closed under the sum.** -/
theorem below_vw (h : Vn a) (k : Vn b) (l : vLt a (vw c)) (m : vLt b (vw c)) : vLt (vs a b) (vw c) := below_vs h k l m
theorem below_ve (h : Vn a) (k : Vn b) (l : vLt a (ve c)) (m : vLt b (ve c)) : vLt (vs a b) (ve c) := below_vs h k l m
/-- **a and b are below ω^(a#b+1).** -/
theorem lt_vw_vs (h : Vn a) (k : Vn b) : vLt a (vw (vs a b)) ∧ vLt b (vw (vs a b)) := ⟨le_vLt (le_vs h k) (lt_vw (vn_vs h k)), le_vLt (le_vs' h k) (lt_vw (vn_vs h k))⟩
theorem vw_lt (h : Vn a) (k : Vn b) (l : vLt a b) : vLt (vw a) (vw b) := by rw [vLt, vw, vw, tv_same]; exact vS_lt h k l
theorem ve_lt (h : Vn a) (k : Vn b) (l : vLt a b) : vLt (ve a) (ve b) := by rw [vLt, ve, ve, tv_same]; exact vS_lt h k l
/-- **The notations below ε_(c+1) are closed under a ↦ ω^(a+1).** -/
theorem vw_lt_ve (h : Vn a) (l : vLt a (ve c)) : vLt (vw a) (ve c) :=
  tv_less zero_vLt (below_ve h vn_one l (tv_less zero_vLt zero_vLt))

/-! ### Numbers -/

theorem vn_vk (n : 𝔐.N) : Vn (vk n) ∧ Hle (vk n) (cons 0 (cons 0 0)) := by
  refine strong1 (R := fun n => Vn (vk n) ∧ Hle (vk n) (cons 0 (cons 0 0))) (by unfold Hle; odd [sig_vn.ap1, OFn.sig, ofn_cV.app2, fn_vk.app1]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [vk_zero]; exact ⟨vn_zero, hle_zero⟩
  · rw [vk_succ, tv, hle_cons, cV_refl]
    exact ⟨vn_cons vn_one (ih n (lt_succ_self n)).1 (ih n (lt_succ_self n)).2, by simp⟩
theorem vn_vom : Vn (vom : 𝔐.N) := vn_tv0.mpr ⟨vn_zero, vn_one, vn_zero, zero_vLt, by rw [vLt, one', tv_same]; exact zero_vLt, hle_zero⟩
theorem vk_om (n : 𝔐.N) : vLt (vk n) vom := (vlt_iff (vn_vk n).1).mpr ((vn_vk n).2.elim .inl fun h => .inr (le_vLt h (show vLt (tv 0 0 0 0) (tv 0 0 one' 0) by rw [vLt, tv_same]; exact zero_vLt)))


/-! ### The ordinals for transfinite induction -/

/-- **The notation of the node "A(n) by induction up to n"**, for a premise with the notation δ; and that of the inference for all m below n. -/
noncomputable def tiJ (δ n : 𝔐.N) : 𝔐.N := vw (vs δ (vS (vw n)))
noncomputable def tiW (δ n : 𝔐.N) : 𝔐.N := vw (vs δ (vw n))
theorem fn_tiJ : Fn fun v : Fin 2 → 𝔐.N => tiJ (v 0) (v 1) := by unfold tiJ; rdd [fn_vw.app1, fn_vS.app1, fn_vs.app2]
theorem fn_tiW : Fn fun v : Fin 2 → 𝔐.N => tiW (v 0) (v 1) := by unfold tiW; rdd [fn_vw.app1, fn_vs.app2]
section
variable {δ m n : 𝔐.N}
theorem vn_tiJ (hd : Vn δ) (hn : Vn n) : Vn (tiJ δ n) := vn_vw (vn_vs hd (vn_vS (vn_vw hn)))
theorem vn_tiW (hd : Vn δ) (hn : Vn n) : Vn (tiW δ n) := vn_vw (vn_vs hd (vn_vw hn))
theorem lt_tiW (hd : Vn δ) (hn : Vn n) : vLt δ (tiW δ n) := (lt_vw_vs hd (vn_vw hn)).1
theorem tiW_lt (hd : Vn δ) (hn : Vn n) : vLt (tiW δ n) (tiJ δ n) :=
  vw_lt (vn_vs hd (vn_vw hn)) (vn_vs hd (vn_vS (vn_vw hn))) (vs_r (vn_vw hn) hd (vn_vS (vn_vw hn)) (lt_vS (vn_vw hn)))
theorem one_vw (h : Vn a) : vLt one' (vw a) := by rw [vLt, one', vw, tv_same]; exact pos_vS h
/-- **The cut of the step at n is below the node n.** -/
theorem ti_cut (hd : Vn δ) (hn : Vn n) : vLt (vs (tiW δ n) δ) (tiJ δ n) := below_vw (vn_tiW hd hn) hd (tiW_lt hd hn) (vLt_tr (lt_tiW hd hn) (tiW_lt hd hn))
/-- **For m below n the node m, also with 1 added, is below the inference at n.** -/
theorem tiJ_lt (hd : Vn δ) (hm : Vn m) (hn : Vn n) (l : vLt m n) : vLt (vS (tiJ δ m)) (tiW δ n) := by
  have w : vLt (vS (vw m)) (vw n) := below_vw (vn_vw hm) vn_one (vw_lt hm hn l) (one_vw hn)
  have k := vn_vs hd (vn_vw hn)
  exact below_vw (vn_tiJ hd hm) vn_one (vw_lt (vn_vs hd (vn_vS (vn_vw hm))) k (vs_r (vn_vS (vn_vw hm)) hd (vn_vw hn) w)) (one_vw k)
theorem tiJ_mono (hd : Vn δ) (hm : Vn m) (hn : Vn n) (l : vLt m n) : vLt (tiJ δ m) (tiJ δ n) :=
  vLt_tr (lt_vS (vn_tiJ hd hm)) (vLt_tr (tiJ_lt hd hm hn l) (tiW_lt hd hn))
end

end LogicUnity.CrossRepo.WeakBase.Ram
