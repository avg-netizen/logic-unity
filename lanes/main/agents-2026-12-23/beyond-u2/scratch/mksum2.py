import re
s=open('sum_body.txt').read()
i=s.index("/-- a + 1 is no single term with a function other than φ_0. -/"); j=s.index("theorem vn_vw (h")
new="""/-- Terms with first argument 0 against terms with another one. -/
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
"""
s=s[:i]+new+s[j:]
s=s.replace("vn_tv.mpr ⟨","vn_tv0.mpr ⟨").replace("hp.1 e)","hp e)").replace("eq_of_cV hq.1 hp.1","eq_of_cV hq hp").replace("hq.1 hf.1","hq hf").replace("ha.1","ha").replace("hf.1 ","hf ").replace("eq_of_cV hp.1 hq.1","eq_of_cV hp hq")
# restore the general uses
s=s.replace("vn_tv0.mpr ⟨⟨","vn_tv.mpr ⟨⟨").replace("vn_tv0.mpr ⟨h0","vn_tv.mpr ⟨⟨h0") if False else s.replace("vn_tv0.mpr ⟨⟨","vn_tv.mpr ⟨⟨").replace("vn_tv0.mpr ⟨h0","vn_tv.mpr ⟨h0")
tail="""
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
"""
open('tail.txt','w').write(tail)
head='''import LogicUnity.CrossRepo.RoadWeakBaseGtsSum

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

'''
s=s.replace('eq_of_cV hq.1 hp e','eq_of_cV hq hp e').replace('eq_of_cV hp.1 hq h','eq_of_cV hp hq h').replace('eq_of_cV hq.1','eq_of_cV hq').replace('eq_of_cV hp.1','eq_of_cV hp').replace('hp.1 e))','hp e))').replace('hq.1 h))','hq h))')
open('RoadWeakBaseRamSum.lean','w').write(head+s+tail+"\nend LogicUnity.CrossRepo.WeakBase.Ram\n")
