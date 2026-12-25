import LogicUnity.CrossRepo.RoadWeakBaseRacSum
import LogicUnity.CrossRepo.RoadWeakBaseSepFMap

/-!
# WEAK BASE: heights in the system M, with a point above all canonical codes, in every model of RCA₀

For A's calculus `RoadWeakBaseRac*` with these heights in place of the sums over canonical expressions.
* **`Vn x`: x is a sorted sum of atoms of M.** The laws of `vs`, `vw`, `ve`, `vk` for them; F's text (lane `separation-full`), after `RoadWeakBaseRasSum`.
* **`ix n`**: the number n + 1 stands for the canonical code n, with its image in M as height; the number 0 for a point above all of them, with the height ⟨2;0,0;0⟩. A number n + 1 where n is no code has the least height.
* `kLt m n`: `ix m` is below `ix n`. **`kLt_cod`**: if m, n are canonical codes and m is before n, then m + 1 is below n + 1. **`kLt_top`**: each n + 1 is below 0.
* `tiJ`, `tiW`: the heights for transfinite induction, as in `RoadWeakBaseRacSum`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fsp
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Swo (Mo Ms mo_mv ms_iff mo_seed ms_nil sig_mo sig_ms)
open LogicUnity.CrossRepo.WeakBase.Gts.SepF (jj fn_jj mo_jj jj_cmp jj_top KM mo_KM ms_sg)
export LogicUnity.CrossRepo.WeakBase.Rac (vLt sig_vLt cC_zero_cons cC_cons_zero cC_one cC_cons vLt_tr vLt_le le_vLt cC_le_tr vLt_irr cC_gt' cC_total' vLt_cons vLt_same zero_vLt Hle Hlt hle_zero hlt_zero hle_cons hlt_cons lt_cons_r
  vs_ex vs fn_vs vs_zl vs_zr vs_left vs_right_lt eqc cons_eq cons_lt eq_tr one' vS sg vw ve fn_vS fn_vw fn_ve sg_ne zero_sg cC_sg pos_vw pos_ve le_mv seed_mv vk fn_vk vk_zero vk_succ vom one_sg)
variable {𝔐 : Model.{0}} [RCA0 𝔐] {x y z a b c p q r s : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The sums -/

/-- **x is a height**: a sorted sum of atoms of M. -/
abbrev Vn (x : 𝔐.N) : Prop := Ms x
theorem sig_vn : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Vn (v 0) := sig_ms
theorem vn_zero : Vn (0 : 𝔐.N) := ms_nil
theorem vn_iff : Vn (cons p r) ↔ Vn (cons p 0) ∧ Vn r ∧ Hle r p := by
  have e (r : 𝔐.N) : op (cons p r) = op (cons p 0) := (op_congr (by simp)).1
  have e' (r : 𝔐.N) : ato (cons p r) = ato (cons p 0) := by rw [ato, ato, e]
  have g (r : 𝔐.N) : cons p r = tm (op (cons p r)) 0 (tl (cons p r)) ↔ p = cons (op (cons p 0)) 0 := by rw [e r, tl_cons, tm, cons_inj]; simp
  have h : (r = 0 ∨ ST cE r (cons p r) ≠ .gt) ↔ Hle r p := by
    rw [Hle, cC_one, ST_congr (x := r) (x' := cons (hd r) 0) (y := cons p r) (y' := cons p 0) (by simp) (by simp)]
  rw [Vn, Vn, Vn, ms_iff (s := cons p r), ms_iff (s := cons p 0), g, g, tl_cons, tl_cons, e r, e' r, h]
  have z := ms_nil (𝔐 := 𝔐)
  simp only [cons_ne, false_or, true_or, true_and, z, and_true]; tauto
/-- A sum is 0 or `cons p r`. -/
theorem vn_cases (h : Vn x) : x = 0 ∨ ∃ p r, x = cons p r ∧ Vn (cons p 0) ∧ Vn r ∧ Hle r p := by
  by_cases x0 : x = 0
  · exact .inl x0
  · have e := ((ms_iff.mp h).resolve_left x0).2.1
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

theorem vn_sg {u : 𝔐.N} (h : Mo u) : Vn (sg u) := ms_sg.mpr h
theorem vn_one : Vn (one' : 𝔐.N) := vn_sg mo_seed
theorem vn_vS (h : Vn a) : Vn (vS a) := vn_vs h vn_one
theorem lt_vS (h : Vn a) : vLt a (vS a) := lt_pos' h vn_one zero_sg
theorem pos_vS (h : Vn a) : vLt 0 (vS a) := le_vLt (zero_le_vn h) (lt_vS h)
theorem vS_lt (h : Vn a) (k : Vn b) (l : vLt a b) : vLt (vS a) (vS b) := vs_l h vn_one k l
theorem vn_vw (h : Vn a) : Vn (vw a) := vn_sg (mo_mv.mpr ⟨.inl rfl, mo_seed, mo_seed, vn_vS h⟩)
theorem vn_ve (h : Vn a) : Vn (ve a) := vn_sg (mo_mv.mpr ⟨.inl rfl, mo_seed, mo_mv.mpr ⟨.inl rfl, mo_seed, mo_seed, ms_nil⟩, vn_vS h⟩)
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
theorem vn_vom : Vn (vom : 𝔐.N) := vn_sg (mo_mv.mpr ⟨.inl rfl, mo_seed, mo_seed, ms_nil⟩)

theorem vk_lt_succ (n : 𝔐.N) : vLt (vk n) (vk (n + 1)) := by rw [vk_succ]; exact tail_lt _ _ (vn_vk n).1 (vn_vk n).2
/-- **The order of the numbers.** -/
theorem vk_lt {n m : 𝔐.N} (h : n < m) : vLt (vk n) (vk m) := by
  revert h
  refine strong1 (R := fun m => n < m → vLt (vk n) (vk m)) (by unfold vLt; odd [OFn.sig, ofn_cC.app2, fn_vk.app1]) (fun m ih h => ?_) m
  rcases zero_or_succ m with rfl | ⟨m, rfl⟩
  · exact absurd h (not_lt_zero _)
  · rcases ((lt_succ_le _ _).mp h).lt_or_eq with l | rfl
    · exact vLt_tr (ih m (lt_succ_self m) l) (vk_lt_succ m)
    · exact vk_lt_succ n
theorem vk_om (n : 𝔐.N) : vLt (vk n) vom := (vlt_iff (vn_vk n).1).mpr ((vn_vk n).2.elim .inl fun h => .inr (le_vLt h (one_sg 0 0 0 0)))

/-! ### The canonical codes, and a point above them -/

/-- Every number stands for a height. -/
def Kn (_ : 𝔐.N) : Prop := (0 : 𝔐.N) = 0
theorem kn (x : 𝔐.N) : Kn x := rfl
theorem sig_kn : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Kn (v 0) := Fn.eqF (.const _) (.const _)
/-- The code n as a height. -/
noncomputable def pos (n : 𝔐.N) : 𝔐.N := sg (jj 0 (cp 0 (srcT n)))
theorem fn_pos : Fn fun v : Fin 1 → 𝔐.N => pos (v 0) := by unfold pos sg; simp only [tm]; rdd [fn_jj.app2, fn_cp.app2, fn_srcT.app1]
theorem hp_src (n : 𝔐.N) : HP 0 (cp 0 (srcT n)) := hp_cp (srcT_leg n) 0
theorem vn_pos (n : 𝔐.N) : Vn (pos n) := vn_sg (mo_jj (hp_src n))
open Classical in
/-- **The height of a number**: 0 is above all codes, n + 1 is the code n. -/
noncomputable def ix (n : 𝔐.N) : 𝔐.N := if n = 0 then sg KM else if Cod (pd n) then pos (pd n) else one'
open Classical in
theorem fn_ix : Fn fun v : Fin 1 → 𝔐.N => ix (v 0) := by unfold ix; rdd [sig_cod.ap1, fn_pos.app1, fn_pd.app1]
theorem ix_top : ix (0 : 𝔐.N) = sg KM := by rw [ix, if_pos rfl]
theorem ix_cod {n : 𝔐.N} (h : Cod n) : ix (n + 1) = pos n := by rw [ix, if_neg (succ_ne_zero _), pd_succ, if_pos h]
theorem ix_not {n : 𝔐.N} (h : ¬ Cod n) : ix (n + 1) = one' := by rw [ix, if_neg (succ_ne_zero _), pd_succ, if_neg h]
theorem vn_ix (n : 𝔐.N) : Vn (ix n) := by unfold ix; split_ifs; exacts [vn_sg mo_KM, vn_pos _, vn_one]
/-- m is below n. -/
def kLt (m n : 𝔐.N) : Prop := vLt (ix m) (ix n)
theorem sig_kLt : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => kLt (v 0) (v 1) := sig_vLt.ap2 (fn_ix.app1 (.var 0)) (fn_ix.app1 (.var 1))
theorem ix_lt {m n : 𝔐.N} : vLt (ix m) (ix n) ↔ kLt m n := Iff.rfl
theorem kLt_irr {m : 𝔐.N} : ¬ kLt m m := vLt_irr
theorem kLt_tr {l m n : 𝔐.N} (h : kLt l m) (k : kLt m n) : kLt l n := vLt_tr h k
/-- **The order of the codes is kept.** -/
theorem kLt_cod {m n : 𝔐.N} (hm : Cod m) (hn : Cod n) (h : cLt m n) : kLt (m + 1) (n + 1) := by
  rw [kLt, ix_cod hm, ix_cod hn, vLt, pos, pos, cC_sg, jj_cmp (hp_src m) (hp_src n)]
  have := Rac.ix_lt.mpr h
  rw [Rac.vLt, Rac.ix, Rac.ix, cC_sg] at this; exact this
/-- **Every code is below the point 0.** -/
theorem kLt_top (n : 𝔐.N) : kLt (n + 1) 0 := by
  rw [kLt, ix_top]
  by_cases h : Cod n
  · rw [ix_cod h, vLt, pos, cC_sg]; exact jj_top _ _ (hp_src n)
  · rw [ix_not h]; exact one_sg _ _ _ _

/-! ### The heights for transfinite induction -/

/-- **The notation of the node "A(n) by induction up to n"**, for a premise with the notation δ; and that of the inference for all m below n. -/
noncomputable def tiJ (δ n : 𝔐.N) : 𝔐.N := vw (vs δ (vS (vw (ix n))))
noncomputable def tiW (δ n : 𝔐.N) : 𝔐.N := vw (vs δ (vw (ix n)))
theorem fn_tiJ : Fn fun v : Fin 2 → 𝔐.N => tiJ (v 0) (v 1) := by unfold tiJ; rdd [fn_vw.app1, fn_vS.app1, fn_vs.app2, fn_ix.app1]
theorem fn_tiW : Fn fun v : Fin 2 → 𝔐.N => tiW (v 0) (v 1) := by unfold tiW; rdd [fn_vw.app1, fn_vs.app2, fn_ix.app1]
section
variable {δ m n : 𝔐.N}
theorem vn_tiJ (hd : Vn δ)  : Vn (tiJ δ n) := vn_vw (vn_vs hd (vn_vS (vn_vw (vn_ix n))))
theorem vn_tiW (hd : Vn δ)  : Vn (tiW δ n) := vn_vw (vn_vs hd (vn_vw (vn_ix n)))
theorem lt_tiW (hd : Vn δ)  : vLt δ (tiW δ n) := (lt_vw_vs hd (vn_vw (vn_ix n))).1
theorem tiW_lt (hd : Vn δ)  : vLt (tiW δ n) (tiJ δ n) :=
  vw_lt (vn_vs hd (vn_vw (vn_ix n))) (vn_vs hd (vn_vS (vn_vw (vn_ix n)))) (vs_r (vn_vw (vn_ix n)) hd (vn_vS (vn_vw (vn_ix n))) (lt_vS (vn_vw (vn_ix n))))
theorem one_vw (h : Vn a) : vLt one' (vw a) := one_sg _ _ _ _
/-- **The cut of the step at n is below the node n.** -/
theorem ti_cut (hd : Vn δ)  : vLt (vs (tiW δ n) δ) (tiJ δ n) := below_vw (vn_tiW hd) hd (tiW_lt hd) (vLt_tr (lt_tiW hd) (tiW_lt hd))
/-- **For m below n the node m, also with 1 added, is below the inference at n.** -/
theorem tiJ_lt (hd : Vn δ)   (l : kLt m n) : vLt (vS (tiJ δ m)) (tiW δ n) := by
  have w : vLt (vS (vw (ix m))) (vw (ix n)) := below_vw (vn_vw (vn_ix m)) vn_one (vw_lt (vn_ix m) (vn_ix n) (ix_lt.mpr l)) (one_vw (vn_ix n))
  have k := vn_vs hd (vn_vw (vn_ix n))
  exact below_vw (vn_tiJ hd) vn_one (vw_lt (vn_vs hd (vn_vS (vn_vw (vn_ix m)))) k (vs_r (vn_vS (vn_vw (vn_ix m))) hd (vn_vw (vn_ix n)) w)) (one_vw k)
theorem tiJ_mono (hd : Vn δ)   (l : kLt m n) : vLt (tiJ δ m) (tiJ δ n) :=
  vLt_tr (lt_vS (vn_tiJ hd)) (vLt_tr (tiJ_lt hd l) (tiW_lt hd))
end

end LogicUnity.CrossRepo.WeakBase.Fsp
