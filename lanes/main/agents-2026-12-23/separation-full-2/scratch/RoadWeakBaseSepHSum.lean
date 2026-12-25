import RoadWeakBaseSepHDrv
import LogicUnity.CrossRepo.RoadWeakBaseRasSum
import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysSen

/-!
# WEAK BASE: the heights of the reduction in M_ℓ, in every model of RCA₀

The functions of `RoadWeakBaseRasSum` on sums (`vs`, the natural sum; `vw`, `ve`, in place of ω^x and ε_x; `vS`, `vk`, `vom`, `tiJ`, `tiW`) with the heights **`Vn x`: x is a sorted sum of atoms of M_ℓ** (`Cml.Mls`) in place of the sums over the canonical expressions.
The functions and the laws that do not speak of heights are those of that module; the laws with `Vn` are proved again, with the same names and proofs, since a height in M_ℓ is not a height there: in M_ℓ the stages may go down.
* `GG`: a height that is closed under `vs`, `vS`, `vw`, above `vom`. `KK`: the atom ⟨2; 0, G([]); 0⟩, above all of M (`Cml.mo_top`).
* **`pos n`**: the member n of M as a height; no map is needed, since M is a part of M_ℓ. **`pos_lt`**: Λ(m,n) gives `pos m` < `pos n`; `pos_KK`.
* `tU δ n m`: the height of the node Λ(m,n) → A(m); `tU_lt`: it is below that of the node ∀y(Λ(y,n) → A(y)).
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepH
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Swo (Mo sig_mo)
open LogicUnity.CrossRepo.WeakBase.Cml (Ml Mls Om ell ml_mv mls_iff ml_seed mls_nil sig_mls mo_ml mo_top)
export LogicUnity.CrossRepo.WeakBase.Ras (vLt sig_vLt cC_zero_cons cC_cons_zero cC_one cC_cons vLt_tr vLt_le le_vLt cC_le_tr vLt_irr cC_gt' cC_total' vLt_cons vLt_same zero_vLt Hle Hlt hle_zero hlt_zero hle_cons hlt_cons lt_cons_r
  vs fn_vs vs_zl vs_zr vs_left vs_right_lt eqc cons_eq cons_lt eq_tr one' vS sg vw ve fn_vS fn_vw fn_ve sg_ne zero_sg cC_sg pos_vw pos_ve le_mv seed_mv vk fn_vk vk_zero vk_succ vk_lt_succ
  vk_lt vom one_sg vk_om tiJ tiW fn_tiJ fn_tiW)
variable {𝔐 : Model.{0}} [RCA0 𝔐] {x y z a b c p q r s : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Expressions with one part -/

theorem mls_sg {x : 𝔐.N} : Mls (sg x) ↔ Ml x := by rw [mls_iff]; simp [sg, one_ne]
/-- ⟨0; 0, 0; s⟩ for a sum s. -/
def uS (s : 𝔐.N) : 𝔐.N := mv 0 0 0 s
theorem cE_uS (s t : 𝔐.N) : cE (uS s) (uS t) = cC s t := by rw [uS, uS, cE_def]; simp [SE, cE_refl]
theorem ml_uS {s : 𝔐.N} : Ml (uS s) ↔ Mls s := by rw [uS, ml_mv]; simp

/-! ### The sums -/

/-- **x is a height**: a sorted sum of atoms of M_ℓ. -/
abbrev Vn (x : 𝔐.N) : Prop := Mls x
theorem sig_vn : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Vn (v 0) := sig_mls
theorem vn_zero : Vn (0 : 𝔐.N) := mls_nil
theorem vn_iff : Vn (cons p r) ↔ Vn (cons p 0) ∧ Vn r ∧ Hle r p := by
  have e (r : 𝔐.N) : op (cons p r) = op (cons p 0) := (op_congr (by simp)).1
  have e' (r : 𝔐.N) : ato (cons p r) = ato (cons p 0) := by rw [ato, ato, e]
  have g (r : 𝔐.N) : cons p r = tm (op (cons p r)) 0 (tl (cons p r)) ↔ p = cons (op (cons p 0)) 0 := by rw [e r, tl_cons, tm, cons_inj]; simp
  have h : (r = 0 ∨ ST cE r (cons p r) ≠ .gt) ↔ Hle r p := by
    rw [Hle, cC_one, ST_congr (x := r) (x' := cons (hd r) 0) (y := cons p r) (y' := cons p 0) (by simp) (by simp)]
  rw [Vn, Vn, Vn, mls_iff (s := cons p r), mls_iff (s := cons p 0), g, g, tl_cons, tl_cons, e r, e' r, h]
  have z := mls_nil (𝔐 := 𝔐)
  simp only [cons_ne, false_or, true_or, true_and, z, and_true]; tauto
/-- A sum is 0 or `cons p r`. -/
theorem vn_cases (h : Vn x) : x = 0 ∨ ∃ p r, x = cons p r ∧ Vn (cons p 0) ∧ Vn r ∧ Hle r p := by
  by_cases x0 : x = 0
  · exact .inl x0
  · have e := ((mls_iff.mp h).resolve_left x0).2.1
    rw [tm] at e; rw [e] at h; exact .inr ⟨_, _, e, vn_iff.mp h⟩
theorem vn_cons (h : Vn (cons p 0)) (k : Vn r) (l : Hle r p) : Vn (cons p r) := vn_iff.mpr ⟨h, k, l⟩
theorem vn_list (h : Vn x) : x = 0 ∨ ∃ q r, x = cons q r := (vn_cases h).imp id fun ⟨p, r, e, _⟩ => ⟨p, r, e⟩
/-- Below a term, for notations: the first term is below it. -/
theorem vlt_iff (h : Vn x) : vLt x (cons p 0) ↔ Hlt x p := by
  rcases vn_cases h with rfl | ⟨q, r, rfl, -, k, l⟩
  · exact iff_of_true zero_vLt (.inl rfl)
  · rw [vLt_cons, hlt_cons]
    refine ⟨fun h => h.elim id fun h => absurd h.2 ?_, .inl⟩
    rcases vn_list k with rfl | ⟨q, r, rfl⟩
    · exact vLt_irr
    · unfold vLt; rw [cC_cons_zero]; simp
/-- **The rest of a notation is smaller.** -/
theorem tail_lt : ∀ r p : 𝔐.N, Vn r → Hle r p → vLt r (cons p r) := by
  refine strong2 (R := fun r p => Vn r → Hle r p → vLt r (cons p r)) (by unfold Hle; odd [sig_vn.ap1, OFn.sig, ofn_cC.app2, sig_vLt.ap2]) fun r ih p h l => ?_
  rcases vn_cases h with rfl | ⟨q, s, rfl, -, k, m⟩
  · exact zero_vLt
  · rw [hle_cons] at l
    rw [vLt_cons]
    cases e : cC (cons q 0) (cons p 0)
    · exact .inl e
    · exact .inr ⟨rfl, ih _ (lt_cons_r _ _) q k m⟩
    · exact absurd e l

/-! ### The natural sum -/

/-- The same on the right, also for equal first terms: **up to ≡**. -/
theorem vs_right (hb : Hle b p) : ∀ a : 𝔐.N, Vn a → Hle a p → cC (vs a (cons p b)) (cons p (vs a b)) = .eq := by
  refine strong1 (R := fun a => Vn a → Hle a p → cC (vs a (cons p b)) (cons p (vs a b)) = .eq) (by unfold Hle; odd [sig_vn.ap1, OFn.sig, ofn_cC.app2, fn_vs.app2]) fun a ih h l => ?_
  rcases vn_cases h with rfl | ⟨q, a', rfl, hq, k, m⟩
  · rw [vs_zl, vs_zl, cC_refl]
  · rw [hle_cons] at l
    cases e : cC (cons q 0) (cons p 0)
    · rw [vs_right_lt (hlt_cons.mpr e), cC_refl]
    · have e' := cC_eq_symm e
      rw [vs_left (hle_cons.mpr (eqc e').1), vs_left (hb.tr (eqc e').1)]
      refine eq_tr (cons_eq (cC_refl _) (ih _ (lt_cons_r _ _) k (m.tr l))) ?_
      rw [cC_cons, e, cC_cons, e', cC_refl]; rfl
    · exact absurd e l
/-- **The sum of two notations is a notation**; its first term is the larger one. -/
theorem vn_vs' : ∀ a b : 𝔐.N, Vn a → Vn b → Vn (vs a b) ∧ (vs a b = 0 ∨ vs a b = cons (hd a) (tl (vs a b)) ∧ a ≠ 0 ∨ vs a b = cons (hd b) (tl (vs a b)) ∧ b ≠ 0) := by
  refine ind_sum2 (R := fun a b => Vn a → Vn b → Vn (vs a b) ∧ (vs a b = 0 ∨ vs a b = cons (hd a) (tl (vs a b)) ∧ a ≠ 0 ∨ vs a b = cons (hd b) (tl (vs a b)) ∧ b ≠ 0)) (by simp only [ne_eq]; odd [sig_vn.ap1, fn_vs.app2]) fun a b ih ha hb => ?_
  rcases vn_cases ha with rfl | ⟨p, a', rfl, hp, ha', la⟩
  · rw [vs_zl]; refine ⟨hb, ?_⟩
    rcases vn_list hb with rfl | ⟨q, r, rfl⟩; exacts [.inl rfl, .inr (.inr (by simp))]
  rcases vn_cases hb with rfl | ⟨q, b', rfl, hq, hb', lb⟩
  · rw [vs_zr]; exact ⟨ha, .inr (.inl (by simp))⟩
  rcases cC_total' (cons q 0) (cons p 0) with l | l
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
  refine ind_sum3 (R := fun a c b => Vn a → Vn c → Vn b → vLt a c → vLt (vs a b) (vs c b) ∧ vLt (vs b a) (vs b c)) (by unfold vLt; odd [sig_vn.ap1, OFn.sig, ofn_cC.app2, fn_vs.app2]) fun a c b ih ha hc hb l => ?_
  have sw {a b c d : 𝔐.N} (h : cC a b = .eq) (k : cC c d = .eq) (l : vLt b d) : vLt a c := vLt_le (le_vLt (eqc h).1 l) (eqc k).2
  rcases vn_cases hc with rfl | ⟨q, c', rfl, hq, hc', lc⟩
  · rcases vn_list ha with rfl | ⟨p, r, rfl⟩
    · exact absurd l vLt_irr
    · rw [vLt, cC_cons_zero] at l; cases l
  rcases vn_cases hb with rfl | ⟨f, b', rfl, hf, hb', lb⟩
  · simpa using l
  -- the first term of a is at most q
  have aq : Hle a q := by
    rcases vn_list ha with rfl | ⟨p, r, rfl⟩
    · exact hle_zero
    · rw [hle_cons]; rcases vLt_cons.mp l with h | h; exacts [h.le, by rw [h.1]; simp]
  rcases cC_total' (cons q 0) (cons f 0) with m | m
  · -- the first term of b is the largest
    have i := ih a (cons q c') b' (add_lt_add_right (lt_cons_r _ _) _) ha hc hb' l
    refine ⟨sw (vs_right lb a ha (aq.tr m)) (vs_right lb _ hc (hle_cons.mpr m)) (vLt_same.mpr i.1), ?_⟩
    rw [vs_left (aq.tr m), vs_left (hle_cons.mpr m), vLt_same]
    exact i.2
  · -- the first term of c is the largest
    have R := vs_right lc _ hb (hle_cons.mpr m.le)
    suffices H : vLt (vs a (cons f b')) (cons q (vs c' (cons f b'))) ∧ vLt (vs (cons f b') a) (cons q (vs (cons f b') c')) by
      rw [vs_left (hle_cons.mpr m.le)]; exact ⟨H.1, vLt_le H.2 (eqc R).2⟩
    have small (h : Hlt a q) : vLt (vs a (cons f b')) (cons q (vs c' (cons f b'))) ∧ vLt (vs (cons f b') a) (cons q (vs (cons f b') c')) :=
      ⟨(hlt_vs ha hb h (hlt_cons.mpr m)).vlt (vn_list (vn_vs ha hb)), (hlt_vs hb ha (hlt_cons.mpr m) h).vlt (vn_list (vn_vs hb ha))⟩
    rcases vn_cases ha with rfl | ⟨p, a', rfl, hp, ha', la⟩
    · exact small hlt_zero
    · rcases vLt_cons.mp l with h | ⟨h, h'⟩
      · exact small (hlt_cons.mpr h)
      · have i := ih a' c' _ (add_lt_add_left (add_lt_add (lt_cons_r _ _) (lt_cons_r _ _)) _) ha' hc' hb h'
        have mp : vLt (cons f 0) (cons p 0) := vLt_le m (eqc h).2
        rw [vs_left (hle_cons.mpr mp.le)]
        exact ⟨cons_lt h i.1, le_vLt (eqc (vs_right la _ hb (hle_cons.mpr mp.le))).1 (cons_lt h i.2)⟩
theorem vs_l (ha : Vn a) (hb : Vn b) (hc : Vn c) (h : vLt a c) : vLt (vs a b) (vs c b) := (vs_mono a c b ha hc hb h).1
theorem vs_r (ha : Vn a) (hb : Vn b) (hc : Vn c) (h : vLt a c) : vLt (vs b a) (vs b c) := (vs_mono a c b ha hc hb h).2
theorem zero_le_vn (h : Vn a) : cC 0 a ≠ .gt := by rcases vn_list h with rfl | ⟨p, r, rfl⟩; exacts [by rw [cC_refl]; simp, by rw [cC_zero_cons]; simp]
theorem pos_vn (h : Vn a) (a0 : a ≠ 0) : vLt 0 a := by rcases vn_list h with rfl | ⟨p, r, rfl⟩; exacts [absurd rfl a0, zero_vLt]
theorem lt_pos (ha : Vn a) (hb : Vn b) (h : vLt 0 a) : vLt b (vs a b) := by have := vs_l vn_zero hb ha h; rwa [vs_zl] at this
theorem lt_pos' (ha : Vn a) (hb : Vn b) (h : vLt 0 b) : vLt a (vs a b) := by have := vs_r vn_zero ha hb h; rwa [vs_zr] at this
theorem le_vs (ha : Vn a) (hb : Vn b) : cC a (vs a b) ≠ .gt := by
  by_cases b0 : b = 0
  · rw [b0, vs_zr, cC_refl]; simp
  · exact (lt_pos' ha hb (pos_vn hb b0)).le
theorem le_vs' (ha : Vn a) (hb : Vn b) : cC b (vs a b) ≠ .gt := by
  by_cases a0 : a = 0
  · rw [a0, vs_zl, cC_refl]; simp
  · exact (lt_pos ha hb (pos_vn ha a0)).le

/-! ### Successors and the two functions -/

theorem vn_sg {u : 𝔐.N} (h : Ml u) : Vn (sg u) := mls_sg.mpr h
theorem vn_one : Vn (one' : 𝔐.N) := vn_sg ml_seed
theorem vn_vS (h : Vn a) : Vn (vS a) := vn_vs h vn_one
theorem lt_vS (h : Vn a) : vLt a (vS a) := lt_pos' h vn_one zero_sg
theorem pos_vS (h : Vn a) : vLt 0 (vS a) := le_vLt (zero_le_vn h) (lt_vS h)
theorem vS_lt (h : Vn a) (k : Vn b) (l : vLt a b) : vLt (vS a) (vS b) := vs_l h vn_one k l
theorem vn_vw (h : Vn a) : Vn (vw a) := vn_sg (ml_mv.mpr ⟨.inl rfl, ml_seed, ml_seed, vn_vS h⟩)
theorem vn_ve (h : Vn a) : Vn (ve a) := vn_sg (ml_mv.mpr ⟨.inl rfl, ml_seed, ml_mv.mpr ⟨.inl rfl, ml_seed, ml_seed, mls_nil⟩, vn_vS h⟩)
theorem lt_vw (h : Vn a) : vLt a (vw a) := vLt_le (lt_vS h) (le_mv _ _ _)
theorem lt_ve (h : Vn a) : vLt a (ve a) := vLt_le (lt_vS h) (le_mv _ _ _)
/-- **The heights below one atom are closed under the sum.** -/
theorem below_vw (h : Vn a) (k : Vn b) (l : vLt a (vw c)) (m : vLt b (vw c)) : vLt (vs a b) (vw c) := below_vs h k l m
theorem below_ve (h : Vn a) (k : Vn b) (l : vLt a (ve c)) (m : vLt b (ve c)) : vLt (vs a b) (ve c) := below_vs h k l m
theorem lt_vw_vs (h : Vn a) (k : Vn b) : vLt a (vw (vs a b)) ∧ vLt b (vw (vs a b)) := ⟨le_vLt (le_vs h k) (lt_vw (vn_vs h k)), le_vLt (le_vs' h k) (lt_vw (vn_vs h k))⟩
theorem vw_lt (h : Vn a) (k : Vn b) (l : vLt a b) : vLt (vw a) (vw b) := by
  have l := vS_lt h k l
  rw [vLt, vw, vw, cC_sg, cE_def]; simp [SE, cE_refl]; exact l
theorem ve_lt (h : Vn a) (k : Vn b) (l : vLt a b) : vLt (ve a) (ve b) := by
  have l := vS_lt h k l
  rw [vLt, ve, ve, cC_sg, cE_def]; simp [SE, cE_refl]; exact l
/-- **The heights below ve c are closed under vw.** -/
theorem vw_lt_ve (h : Vn a) (l : vLt a (ve c)) : vLt (vw a) (ve c) := by
  have k := below_ve h vn_one l (show vLt one' (ve c) by rw [vLt, one', ve]; exact (cC_sg 0 _).trans (seed_mv _ _ _ _))
  rw [vLt, vw, ve, cC_sg, cE_def]
  have e : S3 cE (mv 0 0 0 (vS a)) (mv 0 0 (mv 0 0 0 0) (vS c)) = .lt := by
    have := s3_eq (mv 0 0 0 (vS a)) (mv 0 0 (mv 0 0 0 0) (vS c)); rw [t3_mv] at this; exact this.trans k
  simp [SE, cE_refl, seed_mv, e]

/-! ### Numbers -/

theorem vn_vk (n : 𝔐.N) : Vn (vk n) ∧ Hle (vk n) (cons (0 + 1) 0) := by
  refine strong1 (R := fun n => Vn (vk n) ∧ Hle (vk n) (cons (0 + 1) 0)) (by unfold Hle; odd [sig_vn.ap1, OFn.sig, ofn_cC.app2, fn_vk.app1]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [vk_zero]; exact ⟨vn_zero, hle_zero⟩
  · rw [vk_succ, tm, hle_cons, cC_refl]
    exact ⟨vn_cons vn_one (ih n (lt_succ_self n)).1 (ih n (lt_succ_self n)).2, by simp⟩
theorem vn_vom : Vn (vom : 𝔐.N) := vn_sg (ml_mv.mpr ⟨.inl rfl, ml_seed, ml_seed, mls_nil⟩)

/-! ### The heights for transfinite induction -/

section
variable {δ m n : 𝔐.N}
theorem vn_tiJ (hd : Vn δ) (hn : Vn n) : Vn (tiJ δ n) := vn_vw (vn_vs hd (vn_vS (vn_vw hn)))
theorem vn_tiW (hd : Vn δ) (hn : Vn n) : Vn (tiW δ n) := vn_vw (vn_vs hd (vn_vw hn))
theorem lt_tiW (hd : Vn δ) (hn : Vn n) : vLt δ (tiW δ n) := (lt_vw_vs hd (vn_vw hn)).1
theorem tiW_lt (hd : Vn δ) (hn : Vn n) : vLt (tiW δ n) (tiJ δ n) :=
  vw_lt (vn_vs hd (vn_vw hn)) (vn_vs hd (vn_vS (vn_vw hn))) (vs_r (vn_vw hn) hd (vn_vS (vn_vw hn)) (lt_vS (vn_vw hn)))
theorem one_vw (h : Vn a) : vLt one' (vw a) := one_sg _ _ _ _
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

/-! ### Two bounds, and the members of M as heights -/

/-- A height above those of all derivations without the rule TI. -/
noncomputable def GG : 𝔐.N := ve 0
theorem vn_GG : Vn (GG : 𝔐.N) := vn_ve vn_zero
theorem pos_GG : vLt 0 (GG : 𝔐.N) := pos_ve _
theorem one_GG : vLt one' (GG : 𝔐.N) := one_sg _ _ _ _
theorem GG_vs (h : Vn a) (k : Vn b) (l : vLt a GG) (m : vLt b GG) : vLt (vs a b) GG := below_ve h k l m
theorem GG_vS (h : Vn a) (l : vLt a GG) : vLt (vS a) GG := GG_vs h vn_one l one_GG
theorem GG_vw (h : Vn a) (l : vLt a GG) : vLt (vw a) GG := vw_lt_ve h l
/-- A height above all of M. -/
noncomputable def KK : 𝔐.N := sg (mv (1 + 1) 0 (mv 0 0 0 0) 0)
theorem g_ell : cE (mv 0 0 0 0) (ell : 𝔐.N) = .lt := by
  have e : S3 cE (mv 0 0 0 0) (mv 0 0 Om 0 : 𝔐.N) = .lt := by have := s3_eq (mv 0 0 0 0) (mv 0 0 Om 0 : 𝔐.N); rw [t3_mv] at this; exact this.trans zero_sg
  rw [Cml.ell_eq, cE_def]; simp [SE, cE_refl, e, show cE 0 (Om : 𝔐.N) = .lt from seed_mv _ _ _ _]
theorem vn_KK : Vn (KK : 𝔐.N) := vn_sg (ml_mv.mpr ⟨.inr (.inr ⟨rfl, rfl, by rw [g_ell]; simp⟩), ml_seed, ml_mv.mpr ⟨.inl rfl, ml_seed, ml_seed, mls_nil⟩, mls_nil⟩)
/-- **The member n of M as a height**; 0 if n is not in M. -/
noncomputable def pos (n : 𝔐.N) : 𝔐.N := open Classical in sg (if Mo n then n else 0)
theorem fn_pos : Fn fun v : Fin 1 → 𝔐.N => pos (v 0) := by classical unfold pos sg; simp only [tm]; rdd [Fn.ite (sig_mo.ap1 (.var 0)) (.var 0) (.const (0 : 𝔐.N))]
theorem pos_mo {n : 𝔐.N} (h : Mo n) : pos n = sg n := by rw [pos, if_pos h]
theorem vn_pos (n : 𝔐.N) : Vn (pos n) := by unfold pos; split_ifs with h; exacts [vn_sg (mo_ml h), vn_sg ml_seed]
/-- **The order is kept.** -/
theorem pos_lt {m n : 𝔐.N} (h : Lam m n) : vLt (pos m) (pos n) := by rw [vLt, pos_mo h.1, pos_mo h.2.1, cC_sg]; exact h.2.2
theorem pos_KK (n : 𝔐.N) : vLt (pos n) KK := by
  unfold pos; rw [vLt, KK, cC_sg]; split_ifs with h; exacts [mo_top h (mv_ne _ _ _ _), seed_mv _ _ _ _]
theorem sig_Lam : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Lam (v 0) (v 1) := by unfold Lam; odd [sig_mo.ap1, OFn.sig, ofn_cE.app2]
/-- The heights of the nodes for TI, where δ is the height of the premise: Γ, A(n); Γ, ∀y(Λ(y,n) → A(y)); Γ, Λ(m,n) → A(m). -/
noncomputable def tT (δ n : 𝔐.N) : 𝔐.N := tiJ (vs δ GG) (pos n)
noncomputable def tW (δ n : 𝔐.N) : 𝔐.N := tiW (vs δ GG) (pos n)
open Classical in
noncomputable def tU (δ n m : 𝔐.N) : 𝔐.N := if Lam m n then vS (tT δ m) else vS GG
/-- The height of the rule. -/
noncomputable def tD (δ : 𝔐.N) : 𝔐.N := tiJ (vs δ GG) KK
theorem fn_tT : Fn fun v : Fin 2 → 𝔐.N => tT (v 0) (v 1) := by unfold tT; exact fn_tiJ.app2 (fn_vs.app2 (.var 0) (.const _)) (fn_pos.app1 (.var 1))
theorem fn_tW : Fn fun v : Fin 2 → 𝔐.N => tW (v 0) (v 1) := by unfold tW; exact fn_tiW.app2 (fn_vs.app2 (.var 0) (.const _)) (fn_pos.app1 (.var 1))
theorem fn_tD : Fn fun v : Fin 1 → 𝔐.N => tD (v 0) := by unfold tD; exact fn_tiJ.app2 (fn_vs.app2 (.var 0) (.const _)) (.const _)
open Classical in
theorem fn_tU : Fn fun v : Fin 3 → 𝔐.N => tU (v 0) (v 1) (v 2) := by
  unfold tU; exact .ite (sig_Lam.ap2 (.var 2) (.var 1)) (fn_vS.app1 (fn_tT.app2 (.var 0) (.var 2))) (.const _)
section
variable {δ m n : 𝔐.N}
theorem vn_dG (h : Vn δ) : Vn (vs δ GG) := vn_vs h vn_GG
theorem vn_tT (h : Vn δ) (n : 𝔐.N) : Vn (tT δ n) ∧ vLt 0 (tT δ n) := ⟨vn_tiJ (vn_dG h) (vn_pos n), pos_vw _⟩
theorem vn_tW (h : Vn δ) (n : 𝔐.N) : Vn (tW δ n) ∧ vLt 0 (tW δ n) := ⟨vn_tiW (vn_dG h) (vn_pos n), pos_vw _⟩
theorem vn_tD (h : Vn δ) : Vn (tD δ) ∧ vLt 0 (tD δ) := ⟨vn_tiJ (vn_dG h) vn_KK, pos_vw _⟩
theorem vn_tU (h : Vn δ) (n m : 𝔐.N) : Vn (tU δ n m) ∧ vLt 0 (tU δ n m) := by
  unfold tU; split_ifs
  · exact ⟨vn_vS (vn_tT h m).1, pos_vS (vn_tT h m).1⟩
  · exact ⟨vn_vS vn_GG, pos_vS vn_GG⟩
/-- **The cut at n is below the node n.** -/
theorem tT_cut (h : Vn δ) (n : 𝔐.N) : vLt (vs (tW δ n) δ) (tT δ n) :=
  vLt_tr (vs_r h (vn_tW h n).1 (vn_dG h) (lt_pos' h vn_GG (pos_ve _))) (ti_cut (vn_dG h) (vn_pos n))
/-- **The premises of the inference at n are below it.** -/
theorem tU_lt (h : Vn δ) (n m : 𝔐.N) : vLt (tU δ n m) (tW δ n) := by
  unfold tU; split_ifs with c
  · exact tiJ_lt (vn_dG h) (vn_pos m) (vn_pos n) (pos_lt c)
  · have w := lt_vw_vs (vn_dG h) (vn_vw (vn_pos n))
    exact below_vw vn_GG vn_one (le_vLt (le_vs' h vn_GG) w.1) (one_vw (vn_vs (vn_dG h) (vn_vw (vn_pos n))))
/-- **The node n is below the rule.** -/
theorem tT_D (h : Vn δ) (n : 𝔐.N) : vLt (tT δ n) (tD δ) := tiJ_mono (vn_dG h) (vn_pos n) vn_KK (pos_KK n)
end
end LogicUnity.CrossRepo.WeakBase.Gts.SepH
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepH.tU_lt
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepH.tT_cut
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepH.tT_D
