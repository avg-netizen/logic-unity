# RoadWeakBaseFinSepDesc.lean: from RoadWeakBaseTibCDesc (the heights) and RoadWeakBaseFiniteEqSlow (slowing down), with new sizes
exec(open('/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/finite-separation/scratch/mk.py').read().split("if 'Sum' in sys.argv")[0])
s=rd('TibCDesc')
def Q(a,b,n=1):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
i=s.index('/-! ### The number of symbols -/'); j=s.index('/-- **Additive for the natural sum.** -/'); k=s.index('/-! ### The size of a canonical code -/'); l=s.index('/-! ### The heights -/'); m=s.index('/-! ### Descents of heights -/')
add=s[j:k]; hts=s[l:m]
add=add.replace('sy (QQ 0 (ato b)) + sy (WoK.EE (xp b))','sy (QM (ato b)) + 1')
s=add
Q('theorem lz_tm (u e r : 𝔐.N) : lz (tm (u + 1) e r) = 1 + sy (QQ 0 u) + sy (WoK.EE e) + lz r := by rw [lz_ne (tm_ne _ _ _), ato_tm, pd_succ, xp_tm, tl_tm]','theorem lz_tm (u e r : 𝔐.N) : lz (tm (u + 1) e r) = 1 + sy (QM u) + 1 + lz r := by rw [lz_ne (tm_ne _ _ _), ato_tm, pd_succ, tl_tm]')
Q('theorem lz_sg (u : 𝔐.N) : lz (sg u) = sy (QQ 0 u) + 3 := by rw [sg, lz_tm, WoK.EE_zero, Ftm.sy_cc, lz_zero]; ring','theorem lz_sg (u : 𝔐.N) : lz (sg u) = sy (QM u) + 3 := by rw [sg, lz_tm, lz_zero]; ring')
a=s.index('theorem sy_mv'); b=s.index('\n',a)
s=s[:a]+'theorem sy_mv (p q s : 𝔐.N) : sy (QM (mv 0 p q s)) = 1 + sy (QM p) + sy (QM q) + lz s := by rw [Swo.QM_mv0, Ftm.sy_ff]; rfl'+s[b:]
s=s.replace('Feq.sy_QQ0','sy_s0').replace('WoK.EE_zero, Ftm.sy_cc, ','').replace(', WoK.EE_zero, Ftm.sy_cc]',']')
add=s
s=hts
Q('(hZ (N) hN','(hZ (N) hN',0)
s=s.replace('Feq.si (gE (tO T))','si (gE (tO T))').replace('24 * (k * k)','24 * (k * k)')
Q('(Z := G (pw k (i + 1) + 1) + 3)','(Z := 14 * G (pw k (i + 1) + 1) + 10)')
Q('(lz_ix hn).trans (add_le_add_left (G_mono (leng_le l)) _)','(lz_ix n).trans (add_le_add_left (mul_le _ _ _ _ le_rfl (G_mono (Rac.Tib.leng_le ((pd_le n).trans l)))) _)')
Q('63 * (g * m) + 63 * g + 30 * m + 25','50 * (g * m) + 50 * g + 10 * m + 5')
hts=s
new='''/-! ### The number of symbols -/

/-- **The number of symbols of the term of the sum x of atoms of M.** -/
noncomputable def lz (x : 𝔐.N) : 𝔐.N := sy (LM x)
theorem fn_lz : Fn fun v : Fin 1 → 𝔐.N => lz (v 0) := by unfold lz; rdd [Ftm.fn_sy.app1, Swo.fn_LM.app1]
/-- The number of symbols of the term of an expression in M. -/
noncomputable def si (u : 𝔐.N) : 𝔐.N := sy (QM u)
theorem fn_si : Fn fun v : Fin 1 → 𝔐.N => si (v 0) := by unfold si; rdd [Ftm.fn_sy.app1, Swo.fn_QM.app1]
theorem sy_hh (x y : 𝔐.N) : sy (Ktc.hh x y) = 1 + sy x + sy y + 1 := by rw [Ktc.hh, Ftm.sy_def, lb_node, t1_node, t2_node, t3_node, if_pos rfl, if_neg fun h => three_ne.1 h.symm, Ftm.sy_cc]
theorem sy_z : sy (Swo.zz : 𝔐.N) = 2 := by rw [Swo.zz, Ftm.sy_gg, Ftm.sy_cc]; ring
theorem sy_s0 : sy (QM (0 : 𝔐.N)) = 2 := by rw [Swo.QM_seed, sy_z]
section
variable {Λ a b c d r x N u p q s k i Z T P Q C e : 𝔐.N}
theorem lz_zero : lz (0 : 𝔐.N) = 1 := by rw [lz, Swo.LM_nil, Ftm.sy_cc]
theorem lz_ne (h : x ≠ 0) : lz x = 1 + sy (QM (ato x)) + 1 + lz (tl x) := by rw [lz, Swo.LM_ne h, Ftm.sy_ff, Ftm.sy_cc]; rfl
theorem lz_pos (x : 𝔐.N) : 1 ≤ lz x := by
  by_cases h : x = 0
  · rw [h, lz_zero]
  · rw [lz_ne h]; exact (le_self_add.trans le_self_add).trans le_self_add
theorem lz_hd (b r : 𝔐.N) : lz (cons (hd b) r) = 1 + sy (QM (ato b)) + 1 + lz r := by
  rw [lz_ne (cons_ne _ _), show ato (cons (hd b) r) = ato b by simp [ato, op], tl_cons]
'''+add+'''theorem si_lz (x : 𝔐.N) : si (gE x) = 5 + lz x := by rw [si, gE, sy_mv, sy_s0]; ring

/-! ### The size of a canonical code -/

theorem rsg (x : 𝔐.N) : Ras.sg x = sg x := rfl
theorem sy_uS (s : 𝔐.N) : sy (QM (SepF.uS s)) = 5 + lz s := by rw [SepF.uS, sy_mv, sy_s0]; ring
theorem sy_up (x : 𝔐.N) : sy (QM (SepF.up x)) = 8 + sy (QM x) := by rw [SepF.up, sy_uS, rsg, lz_sg]; ring
theorem sy_wr (x : 𝔐.N) : sy (QM (SepF.wr x)) = 12 + sy (QM x) := by
  rw [SepF.wr, Swo.QM_1 (mv_ne _ _ _ _) (hd_mv _ _ _ _), t2_mv, t3_mv, sy_hh, Ftm.sy_ff, Swo.QM_seed, sy_z, rsg, show sy (LM (sg x)) = lz (sg x) from rfl, lz_sg]; ring
theorem sy_itw (k x : 𝔐.N) : sy (QM (SepF.itw k x)) = 12 * k + sy (QM x) := by
  refine strong1 (R := fun k => sy (QM (SepF.itw k x)) = 12 * k + sy (QM x)) (by gdd [Ftm.fn_sy.app1, Swo.fn_QM.app1, SepF.fn_itw.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [SepF.itw_zero]; ring
  · rw [SepF.itw_succ, sy_wr, ih k (lt_succ_self k)]; ring
theorem sy_num (k : 𝔐.N) : sy (QM (SepF.num k)) = 8 * k + 2 := by
  refine strong1 (R := fun k => sy (QM (SepF.num k)) = 8 * k + 2) (by gdd [Ftm.fn_sy.app1, Swo.fn_QM.app1, SepF.fn_num.app1]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [SepF.num_zero, sy_s0]; ring
  · rw [SepF.num_succ, sy_up, ih k (lt_succ_self k)]; ring
/-- The exponents. -/
theorem lz_EE (e : 𝔐.N) : lz (SepF.EE e) ≤ 14 * sy (WoK.EE e) := by
  refine strong1 (R := fun e => lz (SepF.EE e) ≤ 14 * sy (WoK.EE e)) (by gdd [Ftm.fn_sy.app1, WoK.fn_EE.app1, SepF.fn_EE.app1, Swo.fn_LM.app1, fn_lz.app1]) (fun e ih => ?_) e
  by_cases e0 : e = 0
  · rw [e0, SepF.EE_zero, WoK.EE_zero, lz_zero, Ftm.sy_cc]; exact le_wit 13 (by ring)
  rw [SepF.EE_ne e0, lz_tm, SepF.EA, sy_mv, sy_uS, sy_s0, rsg, lz_sg, sy_num, WoK.EE_ne e0, Ftm.sy_ff, Ftm.sy_NU]
  have i1 : lz (SepF.EE (hd e)) ≤ 14 * sy (WoK.EE (ex e)) := ih _ (hd_lt e0)
  have i2 : lz (SepF.EE (tl (tl e))) ≤ 14 * sy (WoK.EE (re e)) := ih _ ((tl_le _).trans_lt (tl_lt e0))
  have c : hd (tl e) ≤ co e + 1 := by
    unfold co
    rcases zero_or_succ (hd (tl e)) with h | ⟨y, h⟩
    · rw [h]; exact zero_le
    · rw [h, pd_succ]
  generalize co e = K at *
  refine (add_le_add (add_le_add_left (add_le_add_right (add_le_add (add_le_add_right (add_le_add_right i1 5) _) (add_le_add_left (add_le_add_left (mul_le _ _ _ _ le_rfl c) 2) 3)) 1) 1) i2).trans ?_
  exact le_wit (34 * K + 5) (by ring)
/-- **The image in M of an expression has at most 14 times as many symbols.** -/
theorem sy_jj (u i : 𝔐.N) : sy (QM (SepF.jj i u)) ≤ 14 * sy (QQ i u) ∧ lz (SepF.JJ i u) ≤ 14 * sy (QS i u) := by
  refine strong2 (R := fun u i => sy (QM (SepF.jj i u)) ≤ 14 * sy (QQ i u) ∧ lz (SepF.JJ i u) ≤ 14 * sy (QS i u))
    (by gdd [Ftm.fn_sy.app1, Swo.fn_QM.app1, SepF.fn_jj.app2, SepF.fn_JJ.app2, Swo.fn_LM.app1, fn_lz.app1, WoK.fn_QQ.app2, WoK.fn_QS.app2]) (fun u ih i => ?_) u i
  by_cases u0 : u = 0
  · rw [u0, SepF.jj_seed, SepF.JJ_nil, sy_s0, lz_zero, Feq.sy_QQ0, Feq.sy_QSn]; exact ⟨le_wit 26 (by ring), le_wit 13 (by ring)⟩
  constructor
  · have e : SepF.jj i u = SepF.itw (mns (hd u) i) (SepF.cr (SepF.jj (hd u) (t1 u)) (SepF.jj (hd u) (t2 u)) (SepF.JJ (hd u) (t3 u))) := by
      rw [SepF.jj, SepF.jj_ex.choose_spec.choose_spec.2.2.1, if_neg u0]; rfl
    rw [e, sy_itw, SepF.cr, sy_mv, sy_up, Feq.sy_QQ u0]
    refine (add_le_add_right (add_le_add (add_le_add (add_le_add_right (add_le_add_right (ih _ (t1_lt u0) _).1 8) 1) (ih _ (t2_lt u0) _).1) (ih _ (t3_lt u0) _).2) _).trans ?_
    exact le_wit (2 * mns (hd u) i + 5) (by ring)
  · rw [SepF.JJ_ne i u0, lz_tm, SepF.ta, sy_mv, sy_up, sy_s0, Feq.sy_QSc u0]
    refine (add_le_add (add_le_add_left (add_le_add_right (add_le_add (add_le_add_right (add_le_add_right (ih _ (ato_lt u0) i).1 8) _) (lz_EE (xp u))) 1) 1) (ih _ (tl_lt u0) i).2).trans ?_
    exact le_wit 1 (by ring)
/-- **The height of a number**: its size is bounded by the number of rows of the code. -/
theorem lz_ix (n : 𝔐.N) : lz (ix n) ≤ 14 * G (leng (pd n)) + 10 := by
  unfold ix; split_ifs with h c
  · rw [lz_sg, SepF.KM, Swo.QM_2 (mv_ne _ _ _ _) (hd_mv _ _ _ _), t3_mv, Swo.LM_nil, Ftm.sy_gg, Ftm.sy_ff, sy_z, Ftm.sy_cc]
    exact (le_of_eq (by ring)).trans (le_add_self : (10 : 𝔐.N) ≤ _)
  · have a := Rac.Tib.lz_ix (x := pd n) c
    rw [Rac.ix, Rac.Tib.lz_sg] at a
    rw [pos, lz_sg]
    exact (add_le_add_left ((sy_jj _ 0).1.trans (mul_le _ _ _ _ le_rfl (le_of_add_le_add_right a))) 3).trans (le_wit 7 (by ring))
  · rw [lz_one]; exact (le_wit 5 (by ring) : (5 : 𝔐.N) ≤ 10).trans le_add_self

'''
o=rd('FiniteEqSlow'); a=o.index('/-- **The size f grows by at most C for each new atom.** -/'); b=o.index('end LogicUnity.CrossRepo.WeakBase.Feq')
sl=o[a:b].replace('HP 0','Mo').replace('hp_X','mo_X').replace('desc','desc')
slow='''/-! ### Slowing down a descent in M -/

/-- n copies of an atom before a sum. -/
theorem vn_cq (hx : Mo x) (hs : Vn s) (l : Hle s (at' x)) (n : 𝔐.N) : Vn (cq x n s) ∧ Hle (cq x n s) (at' x) := by
  refine strong1 (R := fun n => Vn (cq x n s) ∧ Hle (cq x n s) (at' x)) (by unfold Hle at'; odd [sig_vn.ap1, OFn.sig, ofn_cC.app2, fn_cq.app3]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [cq_zero]; exact ⟨hs, l⟩
  · have i := ih n (lt_succ_self n)
    rw [cq_succ]; exact ⟨vn_cons (vn_sg hx) i.1 i.2, by rw [hle_cons, cC_refl]; simp⟩
theorem mo_gE : Mo (gE s) ↔ Vn s := by rw [gE, mo_mv]; simp
theorem mo_fup (h : Mo a) : Mo (Feq.up a) := mo_gE.mpr (vn_sg h)
theorem at_le (h : cE a b ≠ .gt) : cC (cons (at' a) 0) (cons (at' b) 0) ≠ .gt := (cC_sg a b).trans_ne h
theorem mo_X (h : Mo a) (P Q : 𝔐.N) : Mo (X a P Q) := by
  have g0 := vn_cq (x := (0 : 𝔐.N)) mo_seed vn_zero hle_zero Q
  have g1 := vn_cq (x := Feq.up (0 : 𝔐.N)) (mo_fup mo_seed) g0.1 (g0.2.tr (at_le (Feq.seed_le _))) P
  exact mo_gE.mpr (vn_cons (vn_sg (mo_fup h)) g1.1 (g1.2.tr (at_le (by rw [up_cmp]; exact Feq.seed_le _))))
theorem lz_cq (x s n : 𝔐.N) : lz (cq x n s) = n * (2 + sy (QM x)) + lz s := by
  refine strong1 (R := fun n => lz (cq x n s) = n * (2 + sy (QM x)) + lz s) (by gdd [fn_lz.app1, fn_cq.app3, Ftm.fn_sy.app1, Swo.fn_QM.app1]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [cq_zero]; ring
  · rw [cq_succ, show cons (at' x) (cq x n s) = tm (x + 1) 0 (cq x n s) from rfl, lz_tm, ih n (lt_succ_self n)]; ring
end
'''+'section\nvariable {C : 𝔐.N}\n'+sl.replace('/-- **A finite descent with sizes','/-- **In M: a finite descent with sizes')+'''end
theorem si_adds : Adds (𝔐 := 𝔐) si 16 := ⟨fn_si, fun a P Q _ => by
  rw [X, si_lz, si, show ∀ s, cons (at' (Feq.up a)) s = tm (Feq.up a + 1) 0 s from fun _ => rfl, lz_tm, zz, lz_cq, lz_cq, lz_zero, show ∀ x : 𝔐.N, Feq.up x = SepF.up x from fun _ => rfl, show Feq.up (0 : 𝔐.N) = SepF.up 0 from rfl, sy_up, sy_up, sy_s0]
  exact le_wit (4 * P + 12 * Q) (by ring)⟩

/-! ### Descents of heights -/

/-- **The finite form of Kruskal's theorem for terms over c, g, h, f excludes a descent of heights in M with sizes up to 2^(k^(i+1)).** -/
theorem dsc_of_ftm (w : Fin3 (𝔐 := 𝔐) Fou) {k : 𝔐.N} {H : 𝔐.N → 𝔐.N} (hH : Fn fun v : Fin 1 → 𝔐.N => H (v 0)) (nf : ∀ i, Vn (H i) ∧ vLt (H (i + 1)) (H i)) (sm : ∀ i, si (gE (H i)) ≤ Fnl.hh k i) : False := by
  obtain ⟨K, sl⟩ := slow si_adds k
  obtain ⟨n, hn⟩ := w K
  obtain ⟨B, hB, sz, dB⟩ := sl n (fun i => gE (H i)) (by unfold gE; rdd [Fn.mv, hH.app1]) (fun i _ => ⟨mo_gE.mpr (nf i).1, sm i⟩) fun i _ => by rw [cE_gE]; exact (nf i).2
  have hQ : Fn fun v : Fin 1 → 𝔐.N => QM (B (v 0)) := by rdd [Swo.fn_QM.app1, hB.app1]
  obtain ⟨-, -, val⟩ := mkS_spec (g := fun i => QM (B i)) hQ n
  obtain ⟨i, j, l, l', e⟩ := hn (mkS n fun i => QM (B i)) fun i hi => by rw [val i hi]; exact ⟨Swo.fou_QM _, (sz i hi).2⟩
  rw [val i (l.trans l'), val j l'] at e
  exact Swo.QM_refl (sz i (l.trans l')).1 (sz j l').1 (Ksw.emb_exm e) (by rw [cE_swap, Feq.desc_lt hB dB l l']; rfl)
end LogicUnity.CrossRepo.WeakBase.Fsp.Tib
'''
head='''import LogicUnity.CrossRepo.RoadWeakBaseFinSepTree
import LogicUnity.CrossRepo.RoadWeakBaseTibCDesc
import LogicUnity.CrossRepo.RoadWeakBaseSwapOrdSen

/-!
# WEAK BASE, transfinite induction along all canonical codes with heights in M: the sizes of the heights, in every model of RCA₀

* `lz x`, `si u`: the number of symbols of the term over c, g, h, f of a sum of atoms of M, of an expression in M (`Swo.LM`, `Swo.QM`). **`lz_vs`**: additive for the natural sum.
* **`sy_jj`**: the image in M of an expression has at most 14 times as many symbols as the expression. **`lz_ix`**: so the height of the number n + 1 has at most 14·G(|n|) + 10 symbols, G(r) = 2^(4r²), |n| the number of rows of n.
* **`si_tO`**: if weight and numbers of a tree T are at most 2^(k^(i+1)), then its height has at most 2^(k'^(i+1)) symbols, k' = 24k².
* **`slow`**: slowing down a finite descent in M, as `Feq.slow` for the canonical expressions.
* **`dsc_of_ftm`**: the finite form of Kruskal's theorem for the terms over c, g, h, f excludes descents of heights with such sizes.
-/

namespace LogicUnity.CrossRepo.WeakBase.Fsp.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_zero pw_succ pw_one pw_add pw_mul one_le_pw pw_le pw_base lt_pw mx_zero)
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3 sy)
open LogicUnity.CrossRepo.WeakBase.WoK (QQ QS)
open LogicUnity.CrossRepo.WeakBase.Swo (QM LM Mo mo_mv mo_seed)
open LogicUnity.CrossRepo.WeakBase.Uni (Fou)
open LogicUnity.CrossRepo.WeakBase.Gts
open LogicUnity.CrossRepo.WeakBase.Wob (at')
open LogicUnity.CrossRepo.WeakBase.Feq (G G_mono one_le_G le_wit cq fn_cq cq_zero cq_succ X fn_X X_a X_p X_q zz up_cmp)
variable {𝔐 : Model.{0}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

'''
wr('Desc',head+new+hts.replace('/-! ### The heights -/','/-! ### The heights -/').rstrip().removesuffix('end').rstrip()+'\n\n'+slow)
