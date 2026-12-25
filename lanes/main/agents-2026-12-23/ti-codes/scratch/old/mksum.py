L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
s=open(L+'RoadWeakBaseGtsSum.lean').read()
def cut(a,b):
    i=s.index(a); return s[i:s.index(b,i)]
o=cut("theorem vLt_tr","/-! ### Notations -/")
su=cut("open Classical in\ntheorem vs_ex","/-- The same on the right, also for equal first terms. -/")
su2=cut("/-- **The sum of two notations is a notation**; its","/-- **The sum is strictly monotone in both arguments.** -/")
su3=cut("theorem vs_l (ha","/-! ### Successors")
vl=cut("/-- Below a term, for notations: the first","/-! ### The natural sum")
nu=cut("/-- **The order of the numbers.** -/","/-- **ω = φ_0(1)**")
r=open(L+'RoadWeakBaseRamSum.lean').read()
i=r.index("/-- **The notation of the node \"A(n)"); ti=r[i:r.index("end LogicUnity",i)]
def f(t):
    for a,b in [("ofn_cV","ofn_cC"),("cV_T3","cC_T3"),("cV_refl","cC_refl"),("cV_swap","cC_swap"),("cV_total","cC_total'"),("cV_zero_cons","cC_zero_cons"),("cV_cons_zero","cC_cons_zero"),("cV_cons","cC_cons"),("cV_le_tr","cC_le_tr"),("cV_gt","cC_gt'")]:
        t=t.replace(a,b)
    import re
    return re.sub(r'\bcV\b','cC',t)
head='''import LogicUnity.CrossRepo.RoadWeakBaseRamSnt

/-!
# WEAK BASE: natural sum, and two functions that serve as ω^x and ε_x, on the sums of the comparator of the canonical codes, in every model of RCA₀

The heights of the reduction for transfinite induction along canonical codes. **`Vn x`: x is a sorted sum over printable expressions** (`HS 0 x ∧ Go x`), a list of terms atom·ω^e that do not increase; the order is the comparator `cC`: `vLt x y`. Here ≡ (`cC x y = .eq`) is not equality.
* `vs a b`: **the natural sum**, by merging. `vn_vs`; **`vs_l`, `vs_r`: strictly monotone in both arguments**, proved up to ≡ (`vs_right`).
* `vw a` = the one atom ⟨0; seed, seed; a+1⟩, `ve a` = the one atom ⟨0; seed, ⟨0; seed, seed; 0⟩; a+1⟩. They have the laws that the reduction needs of ω^(a+1) and ε_(a+1): `below_vw`, `vw_lt`, `lt_vw_vs`, `vw_lt_ve`, `ve_lt`. (Both are much larger than these.)
* `ix n`: **the canonical code n as a sum with one atom**; `ix_lt`: strictly monotone. `tiJ δ n`, `tiW δ n`, `ti_cut`, `tiJ_lt`: the heights for transfinite induction up to the code n.
* **`no_desc`**: if no sequence of canonical codes descends, then no sequence of these sums descends.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rac
open LogicUnity.CrossRepo.WeakBase RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐] {x y z a b c p q r s : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The order by the first terms -/

/-- The order of the sums. -/
def vLt (x y : 𝔐.N) : Prop := cC x y = .lt
theorem sig_vLt : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => vLt (v 0) (v 1) := ofn_cC.sig .lt
theorem cC_zero_cons : cC 0 (cons q s) = .lt := cC_zero (cons_ne _ _)
theorem cC_cons_zero : cC (cons p r) 0 = .gt := cC_nil _ (cons_ne _ _)
theorem cC_one : cC (cons p 0) (cons q 0) = ST cE (cons p 0) (cons q 0) := by
  rw [cC_ne (cons_ne _ _) (cons_ne _ _), tl_cons, tl_cons, cC_refl]; cases ST cE (cons p 0) (cons q 0) <;> rfl
theorem cC_cons : cC (cons p r) (cons q s) = sel (cC (cons p 0) (cons q 0)) .lt (cC r s) .gt := by
  rw [cC_ne (cons_ne _ _) (cons_ne _ _), tl_cons, tl_cons, cC_one, ST_congr (x' := cons p 0) (y' := cons q 0) (by simp) (by simp)]
'''
no='''/-! ### The sums -/

/-- **x is a height**: a sorted sum over printable expressions. -/
def Vn (x : 𝔐.N) : Prop := HS 0 x ∧ Go x
theorem sig_vn : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Vn (v 0) := by unfold Vn; rdd [sig_hs.ap2, sig_go.ap1]
theorem vn_zero : Vn (0 : 𝔐.N) := ⟨hs_nil _, go_nil⟩
theorem vn_iff : Vn (cons p r) ↔ Vn (cons p 0) ∧ Vn r ∧ Hle r p := by
  have e (r : 𝔐.N) : op (cons p r) = op (cons p 0) ∧ xp (cons p r) = xp (cons p 0) := op_congr (by simp)
  have g (r : 𝔐.N) : cons p r = tm (op (cons p r)) (xp (cons p r)) (tl (cons p r)) ↔ p = cons (op (cons p 0)) (xp (cons p 0)) := by rw [(e r).1, (e r).2, tl_cons, tm, cons_inj]; simp
  have h : (r = 0 ∨ ST cE r (cons p r) ≠ .gt) ↔ Hle r p := by
    rw [Hle, cC_one, ST_congr (x := r) (x' := cons (hd r) 0) (y := cons p r) (y' := cons p 0) (by simp) (by simp)]
  rw [Vn, Vn, Vn, hs_cons, hs_cons, go_iff (x := cons p r), go_iff (x := cons p 0), g, g, tl_cons, tl_cons, (e r).2, h]
  have z := hs_nil (𝔐 := 𝔐) 0; have z' := go_nil (𝔐 := 𝔐)
  simp only [cons_ne, false_or, true_or, true_and, z, z', and_true]; tauto
/-- A sum is 0 or `cons p r`. -/
theorem vn_cases (h : Vn x) : x = 0 ∨ ∃ p r, x = cons p r ∧ Vn (cons p 0) ∧ Vn r ∧ Hle r p := by
  by_cases x0 : x = 0
  · exact .inl x0
  · have e := h.2.eq x0
    rw [tm] at e; rw [e] at h; exact .inr ⟨_, _, e, vn_iff.mp h⟩
theorem vn_cons (h : Vn (cons p 0)) (k : Vn r) (l : Hle r p) : Vn (cons p r) := vn_iff.mpr ⟨h, k, l⟩
theorem vn_list (h : Vn x) : x = 0 ∨ ∃ q r, x = cons q r := (vn_cases h).imp id fun ⟨p, r, e, _⟩ => ⟨p, r, e⟩
theorem lt_cons_r (p r : 𝔐.N) : r < cons p r := by simpa using tl_lt (cons_ne p r)
'''
eq='''/-- ≡, and what respects it. -/
theorem eqc (h : cC a b = .eq) : cC a b ≠ .gt ∧ cC b a ≠ .gt := cC_le_of_eq h
theorem cons_eq (h : cC (cons p 0) (cons q 0) = .eq) (k : cC r s = .eq) : cC (cons p r) (cons q s) = .eq := by rw [cC_cons, h, k]; rfl
theorem cons_lt (h : cC (cons p 0) (cons q 0) = .eq) (k : vLt r s) : vLt (cons p r) (cons q s) := vLt_cons.mpr (.inr ⟨h, k⟩)
theorem eq_tr (h : cC a b = .eq) (k : cC b c = .eq) : cC a c = .eq := (cC_T3 a b c).2.2.2 h k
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
'''
mono='''/-- **The sum is strictly monotone in both arguments.** -/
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
        have m' := le_vLt (eqc h).1 (show vLt (cons q 0) (cons p 0) from absurd m (by intro m; exact absurd (vLt_le m (eqc h).2) (fun k => by exact False.elim (by sorry))))
        sorry
'''
succ='''/-! ### Successors and the two functions -/

/-- The least term: the seed. -/
def one' : 𝔐.N := tm (0 + 1) 0 0
/-- a + 1. -/
noncomputable def vS (a : 𝔐.N) : 𝔐.N := vs a one'
/-- The sum with the one atom u. -/
def sg (u : 𝔐.N) : 𝔐.N := tm (u + 1) 0 0
/-- **In place of ω^(a+1)**: the atom ⟨0; seed, seed; a+1⟩. **In place of ε_(a+1)**: the atom ⟨0; seed, ⟨0; seed, seed; 0⟩; a+1⟩. -/
noncomputable def vw (a : 𝔐.N) : 𝔐.N := sg (mv 0 0 0 (vS a))
noncomputable def ve (a : 𝔐.N) : 𝔐.N := sg (mv 0 0 (mv 0 0 0 0) (vS a))
theorem fn_vS : Fn fun v : Fin 1 → 𝔐.N => vS (v 0) := by unfold vS; rdd [fn_vs.app2]
theorem fn_vw : Fn fun v : Fin 1 → 𝔐.N => vw (v 0) := by unfold vw sg; simp only [tm]; rdd [fn_vS.app1, Fn.mv]
theorem fn_ve : Fn fun v : Fin 1 → 𝔐.N => ve (v 0) := by unfold ve sg; simp only [tm]; rdd [fn_vS.app1, Fn.mv]
theorem sg_ne (u : 𝔐.N) : sg u ≠ 0 := tm_ne _ _ _
theorem zero_sg {u : 𝔐.N} : vLt 0 (sg u) := cC_zero (tm_ne _ _ _)
/-- **Sums with one atom are compared as the atoms.** -/
theorem cC_sg (u v : 𝔐.N) : cC (sg u) (sg v) = cE u v := by
  rw [sg, sg, cC_ne (tm_ne _ _ _) (tm_ne _ _ _), tl_tm, tl_tm, cC_refl]
  simp only [ST, op_tm, succ_ne_zero, if_false, ato_tm, pd_succ, xp_tm, cN_refl]; cases cE u v <;> rfl
theorem vn_sg {u : 𝔐.N} (h : HP 0 u) : Vn (sg u) := ⟨hs_tm.mpr ⟨succ_ne_zero _, by rwa [pd_succ], hs_nil _⟩, go_one nf_zero⟩
theorem vn_one : Vn (one' : 𝔐.N) := vn_sg (hp_seed _)
theorem vn_vS (h : Vn a) : Vn (vS a) := vn_vs h vn_one
theorem lt_vS (h : Vn a) : vLt a (vS a) := lt_pos' h vn_one zero_sg
theorem pos_vS (h : Vn a) : vLt 0 (vS a) := le_vLt (zero_le_vn h) (lt_vS h)
theorem vS_lt (h : Vn a) (k : Vn b) (l : vLt a b) : vLt (vS a) (vS b) := vs_l h vn_one k l
theorem vn_vw (h : Vn a) : Vn (vw a) := vn_sg (hp_mv.mpr ⟨le_rfl, hp_seed _, hp_seed _, vn_vS h⟩)
theorem vn_ve (h : Vn a) : Vn (ve a) := vn_sg (hp_mv.mpr ⟨le_rfl, hp_seed _, hp_mv.mpr ⟨le_rfl, hp_seed _, hp_seed _, hs_nil _, go_nil⟩, vn_vS h⟩)
theorem pos_vw (a : 𝔐.N) : vLt 0 (vw a) := zero_sg
theorem pos_ve (a : 𝔐.N) : vLt 0 (ve a) := zero_sg
/-- **A sum is at most the atom that is made from it.** -/
theorem le_mv (p q s : 𝔐.N) : cC s (sg (mv 0 p q s)) ≠ .gt := by have := (parts (mv_ne 0 p q s)).2.2.2; rwa [t3_mv] at this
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
theorem seed_mv (n p q s : 𝔐.N) : cE 0 (mv n p q s) = .lt := by rw [cE_def]; simp [SE]
/-- **The heights below ve c are closed under vw.** -/
theorem vw_lt_ve (h : Vn a) (l : vLt a (ve c)) : vLt (vw a) (ve c) := by
  have k := below_ve h vn_one l (show vLt one' (ve c) by rw [vLt, one', ve]; exact (cC_sg 0 _).trans (seed_mv _ _ _ _))
  rw [vLt, vw, ve, cC_sg, cE_def]
  have e : S3 cE (mv 0 0 0 (vS a)) (mv 0 0 (mv 0 0 0 0) (vS c)) = .lt := by
    have := s3_eq (mv 0 0 0 (vS a)) (mv 0 0 (mv 0 0 0 0) (vS c)); rw [t3_mv] at this; exact this.trans k
  simp [SE, cE_refl, seed_mv, e]

/-! ### Numbers -/

theorem vk_ex : ∃ G : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => G (v 0)) ∧ G 0 = 0 ∧ ∀ n, G (n + 1) = tm (0 + 1) 0 (G n) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then 0 else tm (0 + 1) 0 (ent s (pd x))) (by simp only [tm]; tdd)
  refine ⟨F, hF, ?_, fun n => ?_⟩
  · obtain ⟨s, h, -⟩ := e 0; rw [h, if_pos rfl]
  · obtain ⟨s, h, val⟩ := e (n + 1)
    rw [h, if_neg (RCA0.succ_ne_zero _), pd_succ, val _ (lt_succ_self n)]
/-- **The sum of n seeds.** -/
noncomputable def vk (n : 𝔐.N) : 𝔐.N := vk_ex.choose n
theorem fn_vk : Fn fun v : Fin 1 → 𝔐.N => vk (v 0) := vk_ex.choose_spec.1
theorem vk_zero : vk (0 : 𝔐.N) = 0 := vk_ex.choose_spec.2.1
theorem vk_succ (n : 𝔐.N) : vk (n + 1) = tm (0 + 1) 0 (vk n) := vk_ex.choose_spec.2.2 n
theorem vn_vk (n : 𝔐.N) : Vn (vk n) ∧ Hle (vk n) (cons (0 + 1) 0) := by
  refine strong1 (R := fun n => Vn (vk n) ∧ Hle (vk n) (cons (0 + 1) 0)) (by unfold Hle; odd [sig_vn.ap1, OFn.sig, ofn_cC.app2, fn_vk.app1]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [vk_zero]; exact ⟨vn_zero, hle_zero⟩
  · rw [vk_succ, tm, hle_cons, cC_refl]
    exact ⟨vn_cons vn_one (ih n (lt_succ_self n)).1 (ih n (lt_succ_self n)).2, by simp⟩
theorem vk_lt_succ (n : 𝔐.N) : vLt (vk n) (vk (n + 1)) := by rw [vk_succ]; exact tail_lt _ _ (vn_vk n).1 (vn_vk n).2
'''
om='''/-- **An atom above each number**: ⟨0; seed, seed; 0⟩. -/
def vom : 𝔐.N := sg (mv 0 0 0 0)
theorem vn_vom : Vn (vom : 𝔐.N) := vn_sg (hp_mv.mpr ⟨le_rfl, hp_seed _, hp_seed _, hs_nil _, go_nil⟩)
theorem one_sg (n p q s : 𝔐.N) : vLt one' (sg (mv n p q s)) := (cC_sg 0 _).trans (seed_mv _ _ _ _)
theorem vk_om (n : 𝔐.N) : vLt (vk n) vom := (vlt_iff (vn_vk n).1).mpr ((vn_vk n).2.elim .inl fun h => .inr (le_vLt h (one_sg 0 0 0 0)))

/-! ### The canonical codes -/

/-- **x is a canonical code; x is before y.** -/
def Kn (x : 𝔐.N) : Prop := Cod x
def kLt (x y : 𝔐.N) : Prop := cLt x y
theorem sig_kn : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Kn (v 0) := sig_cod
theorem sig_kLt : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => kLt (v 0) (v 1) := sig_clt
/-- **The code n as a height**: the sum with the one atom "value of the source of n". -/
noncomputable def ix (n : 𝔐.N) : 𝔐.N := sg (cp 0 (srcT n))
theorem fn_ix : Fn fun v : Fin 1 → 𝔐.N => ix (v 0) := by unfold ix sg; simp only [tm]; rdd [fn_cp.app2, fn_srcT.app1]
theorem vn_ix (n : 𝔐.N) : Vn (ix n) := vn_sg (hp_cp (srcT_leg n) 0)
/-- **The order is kept, in both directions.** -/
theorem ix_lt {m n : 𝔐.N} : vLt (ix m) (ix n) ↔ kLt m n := by rw [vLt, ix, ix, cC_sg, kLt, cLt_iff, sLt]
theorem kLt_irr {m : 𝔐.N} : ¬ kLt m m := fun h => vLt_irr (ix_lt.mpr h)
theorem kLt_tr {l m n : 𝔐.N} (h : kLt l m) (k : kLt m n) : kLt l n := ix_lt.mp (vLt_tr (ix_lt.mpr h) (ix_lt.mpr k))

/-! ### The heights for transfinite induction -/

'''
desc='''
/-! ### Descending sequences -/

/-- **The canonical code of a sum.** -/
noncomputable def codT (x : 𝔐.N) : 𝔐.N := prt (rea 0 (gE x))
theorem fn_codT : Fn fun v : Fin 1 → 𝔐.N => codT (v 0) := by unfold codT gE; rdd [fn_prt.app1, fn_rea.app2, Fn.mv]
theorem hp_gE (h : Vn x) : HP 0 (gE x) := hp_mv.mpr ⟨le_rfl, hp_seed _, hp_seed _, h.1, h.2⟩
theorem cod_sh (h : Vn x) : Cod (codT x) := Urd.cod_print ((Urd.leg_rea_real _ _).1 (hp_gE h))
theorem cLt_sh (h : Vn x) (k : Vn y) : cLt (codT x) (codT y) ↔ vLt x y := by
  rw [codT, codT, Urd.cLt_print ((Urd.leg_rea_real _ _).1 (hp_gE h)) ((Urd.leg_rea_real _ _).1 (hp_gE k)), sLt, rea_eq (hp_gE h), rea_eq (hp_gE k), cE_gE, vLt]
end LogicUnity.CrossRepo.WeakBase.Rac

namespace LogicUnity.CrossRepo.WeakBase.Rac
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- **If no sequence of canonical codes descends, then no sequence of these sums descends**, in every model of RCA₀. -/
theorem no_desc (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n)) :
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Vn (f.val n)) ∧ ∀ n, vLt (f.val (n + 1)) (f.val n) := fun ⟨_, f, l, d⟩ => by
  obtain ⟨G, g, e⟩ := Uni.comp_fun f fn_codT
  exact w ⟨G, g, fun n => by rw [e]; exact cod_sh (l n), fun n => by rw [e, e]; exact (cLt_sh (l _) (l _)).mpr (d n)⟩
end LogicUnity.CrossRepo.WeakBase.Rac
'''
# ti part: vw n -> vw (ix n)
ti=ti.replace("vw n","vw (ix n)").replace("vw m","vw (ix m)").replace("(hn : Vn n)","").replace("(hm : Vn m)","").replace("vn_vw hn","vn_vw (vn_ix n)").replace("vn_vw hm","vn_vw (vn_ix m)").replace("(l : vLt m n)","(l : kLt m n)").replace("vw_lt hm hn l","vw_lt (vn_ix m) (vn_ix n) (ix_lt.mpr l)").replace("one_vw hn","one_vw (vn_ix n)").replace("tiJ hd hn","tiJ hd").replace("tiW hd hn","tiW hd").replace("tiW_lt hd hn","tiW_lt hd").replace("tiJ hd hm","tiJ hd").replace("tiJ_lt hd hm hn l","tiJ_lt hd l").replace("by rw [vLt, one', vw, tv_same]; exact pos_vS h","one_sg _ _ _ _").replace("fn_vs.app2]","fn_vs.app2, fn_ix.app1]")
# mono fix
i=mono.index("        have m' :="); 
mono=mono[:i]+'''        have mp : vLt (cons f 0) (cons p 0) := vLt_le m (eqc h).2
        rw [vs_left (hle_cons.mpr mp.le)]
        exact ⟨cons_lt h i.1, le_vLt (eqc (vs_right la _ hb (hle_cons.mpr mp.le))).1 (cons_lt h i.2)⟩
'''
t=head+f(o)+no+f(vl)+"/-! ### The natural sum -/\n\n"+f(su)+eq+f(su2)+mono+f(su3)+succ+f(nu)+om+ti.rstrip()+"\n"+desc
open('RoadWeakBaseRacSum.lean','w').write(t)
