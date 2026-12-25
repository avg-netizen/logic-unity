import re
R='/home/other/storage/projects/palace2/projects/logic-unity/'
S=R+'lanes/main/agents-2026-12-23/separation-lean/scratch/'
s=open(R+'lean/LogicUnity/CrossRepo/RoadWeakBaseGtzTre.lean').read()
s=s[s.index('/-! ### The notation and the rank bound of a derivation -/'):s.index('end LogicUnity.CrossRepo.WeakBase.Gtz')]
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
s=re.sub(r"om \(([^()]*(?:\([^()]*(?:\([^()]*(?:\([^()]*\)[^()]*)*\)[^()]*)*\)[^()]*)*)\) 0 0",r"ow (\1)",s)
s=s.replace('zero_lt_om _ _ _','w_pos _').replace('Fn.om','fn_ow.app1')
s=re.sub(r'\bNF\b','NFW',s); s=re.sub(r'\bsig_nf\b','sig_nfw',s); s=re.sub(r'\bnLt\b','NxE.nLt',s); s=re.sub(r'\bsig_nLt\b','NxE.sig_nLt',s)
s=re.sub(r"(?<![\w.'])ns(?![\w'])",'Sep.ns',s); s=re.sub(r'\bfn_ns\b','Sep.fn_ns',s)
# derivations
r("else if hd x = L 5 then ow (Sep.ns (N (q4 x)) (N (q5 x))) else Sep.ns (N (q4 x)) one'","else if hd x = L 5 then ow (Sep.ns (N (q4 x)) (N (q5 x))) else if hd x = L 7 then ow (Sep.ns (Sep.ns (N (q4 x)) Ka) Ka) else Sep.ns (N (q4 x)) one'")
r("(rk (q1 x)) else N (q4 x)\n","(rk (q1 x)) else if hd x = L 7 then max (N (q4 x)) (rk (hyp (q1 x) (fv (q2 x)))) else N (q4 x)\n")
r("unfold dgT; ddd [Fn.max, fn_rk.app1]","unfold dgT; ddd [Fn.max, fn_rk.app1, fn_hyp.app2]")
r("@[simp] theorem dg_or","@[simp] theorem dO_ti : dO (dTi A a t d) = ow (Sep.ns (Sep.ns (dO d) Ka) Ka) := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp\n@[simp] theorem dg_ti : dg (dTi A a t d) = max (dg d) (rk (hyp A (fv a))) := by rw [dg_def (dn_ne _ _ _ _ _ _), dgT]; simp\n@[simp] theorem dg_or")
r("| ⟨C, e, f, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5","| ⟨C, e, f, rfl⟩ | ⟨A, a, t, e, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5")
r("\n/-! ### Closed trees -/","  · have i := i4 (der_ti.mp h).2.2.1; rw [dO_ti]; exact ⟨nf_w (nf_ns (nf_ns i.1 nf_Ka) nf_Ka), w_pos _⟩\n\n/-! ### Closed trees -/")
# trees
r("def GdT (D","""/-- **The three nodes for transfinite induction**, for d = `dTi A a t e`, where Γ is its end sequent without A(t). `sT d ρ n`: Γ, A(n). `sW d ρ n`: Γ, ∀y(Λ(y,n) → A(y)). `sU d ρ n m`: Γ, Λ(m,n) → A(m). -/
abbrev sT (d ρ n : 𝔐.N) : 𝔐.N := dn 6 n 0 0 d ρ
abbrev sW (d ρ n : 𝔐.N) : 𝔐.N := dn 7 n 0 0 d ρ
abbrev sU (d ρ n m : 𝔐.N) : 𝔐.N := dn 8 n m 0 d ρ
/-- **The true formula ¬Λ(m,n)**, where m is not a notation below K before the notation n below K. -/
abbrev sN (ρ m n : 𝔐.N) : 𝔐.N := dn 9 ρ m n 0 0
/-- The values of ¬Λ(m,n), of ∀y(Λ(y,n) → A(y)) and of Λ(m,n) → A(m). -/
noncomputable def NL (ρ m n : 𝔐.N) : 𝔐.N := ng (num m 0 (num n 1 (ev ρ LC)))
noncomputable def HF (ρ A n : 𝔐.N) : 𝔐.N := Al (Or' (ng (num n 1 (ev ρ LC))) (ev ρ A))
noncomputable def OF (ρ A n m : 𝔐.N) : 𝔐.N := Or' (NL ρ m n) (num m 0 (ev ρ A))
theorem fn_NL : Fn fun v : Fin 3 → 𝔐.N => NL (v 0) (v 1) (v 2) := by unfold NL; gdd [fn_ng.app1, fn_num.app3, fn_ev.app2]
theorem fn_HF : Fn fun v : Fin 3 → 𝔐.N => HF (v 0) (v 1) (v 2) := by unfold HF; gdd [fn_ng.app1, fn_num.app3, fn_ev.app2]
theorem fn_OF : Fn fun v : Fin 4 → 𝔐.N => OF (v 0) (v 1) (v 2) (v 3) := by unfold OF; gdd [fn_NL.app3, fn_num.app3, fn_ev.app2]
theorem ev_hyp {ρ A t n : 𝔐.N} (h : ev ρ t = cst n) : ev ρ (hyp A t) = HF ρ A n := by rw [hyp, HF, ev_Al, ev_Or, ev_ng, lc, ev_ins h]
theorem rk_HF {ρ A a n : 𝔐.N} : rk (HF ρ A n) = rk (hyp A (fv a)) := by rw [← rk_ev (upd ρ a n) (hyp A (fv a)), ev_hyp (n := n) (by rw [ev_fv, get_same])]; unfold HF; simp only [rk_Al, rk_Or, rk_ng, rk_num, rk_ev]
attribute [local irreducible] NL HF OF
open Classical in
/-- n, if it is a notation below K, otherwise 0. -/
noncomputable def pos (n : 𝔐.N) : 𝔐.N := if N0 n then n else 0
open Classical in
theorem fn_pos : Fn fun v : Fin 1 → 𝔐.N => pos (v 0) := by unfold pos; exact .ite (sig_n0.ap1 (.var 0)) (.var 0) (.const _)
theorem nf_pos (n : 𝔐.N) : NFW (pos n) ∧ NxE.nLt (pos n) Ka := by
  unfold pos; split_ifs with h; exacts [h, ⟨nfw_zero, cW_left aA_ne⟩]
theorem pos_eq {n : 𝔐.N} (h : N0 n) : pos n = n := if_pos h
/-- The notations of `sW` and of `sT`, where δ is the notation of the premise. -/
noncomputable def tW (δ n : 𝔐.N) : 𝔐.N := ow (Sep.ns (Sep.ns δ Ka) (pos n))
noncomputable def tT (δ n : 𝔐.N) : 𝔐.N := Sep.ns (Sep.ns (tW δ n) δ) one'
theorem fn_tW : Fn fun v : Fin 2 → 𝔐.N => tW (v 0) (v 1) := by unfold tW; exact fn_ow.app1 (Sep.fn_ns.app2 (Sep.fn_ns.app2 (.var 0) (.const _)) (fn_pos.app1 (.var 1)))
theorem fn_tT : Fn fun v : Fin 2 → 𝔐.N => tT (v 0) (v 1) := by unfold tT; exact Sep.fn_ns.app2 (Sep.fn_ns.app2 (fn_tW.app2 (.var 0) (.var 1)) (.var 0)) (.const _)
theorem nf_tW {δ : 𝔐.N} (n : 𝔐.N) (h : NFW δ) : NFW (tW δ n) := nf_w (nf_ns (nf_ns h nf_Ka) (nf_pos n).1)
theorem nf_tT {δ : 𝔐.N} (n : 𝔐.N) (h : NFW δ) : NFW (tT δ n) ∧ NxE.nLt 0 (tT δ n) :=
  have a := nf_ns (nf_tW n h) h
  ⟨nf_ns a nf_one', pos_l a nf_one' (pos_l (nf_tW n h) h (w_pos _))⟩
open Classical in
/-- The notation of `sU`. -/
noncomputable def tU (δ n m : 𝔐.N) : 𝔐.N := if Lam m n then Sep.ns (tT δ m) one' else Sep.ns Ka one'
open Classical in
theorem fn_tU : Fn fun v : Fin 3 → 𝔐.N => tU (v 0) (v 1) (v 2) := by
  unfold tU; exact .ite (sig_Lam.ap2 (.var 2) (.var 1)) (Sep.fn_ns.app2 (fn_tT.app2 (.var 0) (.var 2)) (.const _)) (.const _)
attribute [local irreducible] pos tW tT tU

def GdT (D""")
r("(x = sK (q1 x) (q4 x) (q5 x) ∧ D (q4 x) ∧ D (q5 x))\n","""(x = sK (q1 x) (q4 x) (q5 x) ∧ D (q4 x) ∧ D (q5 x)) ∨
  ((x = sT (q4 x) (q5 x) (q1 x) ∨ x = sW (q4 x) (q5 x) (q1 x) ∨ x = sU (q4 x) (q5 x) (q1 x) (q2 x)) ∧ q4 x = dTi (q1 (q4 x)) (q2 (q4 x)) (q3 (q4 x)) (q4 (q4 x)) ∧ Der (q4 x)) ∨
  (x = sN (q1 x) (q2 x) (q3 x) ∧ ¬ Lam (q2 x) (q3 x))
""")
r("(by unfold GdT; ddd [sig_der.ap1])","(by unfold GdT; ddd [sig_der.ap1, sig_Lam.ap2])")
r("D X (q5 x) ∧ ¬ X = ng (q1 x)))\n","""D X (q5 x) ∧ ¬ X = ng (q1 x))) ∨
  (hd x = L 6 ∧ ¬ Fls X ∧ ((∃ Y, Y < tl (need (q4 x)) ∧ Mem Y (tl (need (q4 x))) ∧ X = ev (q5 x) Y) ∨ X = num (q1 x) 0 (ev (q5 x) (q1 (q4 x))))) ∨
  (hd x = L 7 ∧ ¬ Fls X ∧ ((∃ Y, Y < tl (need (q4 x)) ∧ Mem Y (tl (need (q4 x))) ∧ X = ev (q5 x) Y) ∨ X = HF (q5 x) (q1 (q4 x)) (q1 x))) ∨
  (hd x = L 8 ∧ ¬ Fls X ∧ ((∃ Y, Y < tl (need (q4 x)) ∧ Mem Y (tl (need (q4 x))) ∧ X = ev (q5 x) Y) ∨ X = OF (q5 x) (q1 (q4 x)) (q1 x) (q2 x))) ∨
  (hd x = L 9 ∧ ¬ Fls X ∧ X = NL (q1 x) (q2 x) (q3 x))
""")
r("fn_ev.app2, fn_ng.app1])\n  refine ⟨fun X x","fn_ev.app2, fn_ng.app1, fn_num.app3, fn_HF.app3, fn_OF.app4, fn_NL.app3])\n  refine ⟨fun X x")
new_tO="""else if hd x = L 6 then tT (dO (q4 (q4 x))) (q1 x) else if hd x = L 7 then tW (dO (q4 (q4 x))) (q1 x)
  else if hd x = L 8 then tU (dO (q4 (q4 x))) (q1 x) (q2 x) else if hd x = L 9 then Ka else """
r("else if hd x = L 1 then ow (N (q4 x)) else Sep.ns (N (q4 x)) (N (q5 x))\n","else if hd x = L 1 then ow (N (q4 x)) "+new_tO+"Sep.ns (N (q4 x)) (N (q5 x))\n")
r("else if hd x = L 1 then pd (N (q4 x)) else max","else if hd x = L 1 then pd (N (q4 x)) else if hd x = L 6 ∨ hd x = L 7 ∨ hd x = L 8 then dg (q4 x) else if hd x = L 9 then 0 else max")
r("unfold tOT; ddd [Sep.fn_ns.app2, fn_ow.app1, fn_dO.app1]","unfold tOT; ddd [Sep.fn_ns.app2, fn_ow.app1, fn_dO.app1, fn_tT.app2, fn_tW.app2, fn_tU.app3]")
r("theorem gd_cases (h : Gd T) : (∃ d ρ, T = sL d ρ) ∨ (∃ U, T = sR U) ∨ ∃ C U V, T = sK C U V := by\n","""@[simp] theorem gd_T : Gd (sT (dTi A a t d) ρ n) ↔ Der (dTi A a t d) := by rw [gd_iff]; simp [GdT]
@[simp] theorem gd_W : Gd (sW (dTi A a t d) ρ n) ↔ Der (dTi A a t d) := by rw [gd_iff]; simp [GdT]
@[simp] theorem gd_U : Gd (sU (dTi A a t d) ρ n m) ↔ Der (dTi A a t d) := by rw [gd_iff]; simp [GdT]
@[simp] theorem gd_N : Gd (sN ρ m n) ↔ ¬ Lam m n := by rw [gd_iff]; simp [GdT]
theorem gd_cases (h : Gd T) : (∃ d ρ, T = sL d ρ) ∨ (∃ U, T = sR U) ∨ (∃ C U V, T = sK C U V) ∨
    (∃ A a t d ρ n, Der (dTi A a t d) ∧ (T = sT (dTi A a t d) ρ n ∨ T = sW (dTi A a t d) ρ n ∨ ∃ m, T = sU (dTi A a t d) ρ n m)) ∨ ∃ ρ m n, T = sN ρ m n ∧ ¬ Lam m n := by
""")
r("  rcases gd_iff.mp h with h | h | h\n  exacts [.inl ⟨_, _, h.1⟩, .inr (.inl ⟨_, h.1⟩), .inr (.inr ⟨_, _, _, h.1⟩)]\n","""  rcases gd_iff.mp h with h | h | h | ⟨h, e, k⟩ | h
  · exact .inl ⟨_, _, h.1⟩
  · exact .inr (.inl ⟨_, h.1⟩)
  · exact .inr (.inr (.inl ⟨_, _, _, h.1⟩))
  · refine .inr (.inr (.inr (.inl ⟨q1 (q4 T), q2 (q4 T), q3 (q4 T), q4 (q4 T), q5 T, q1 T, e ▸ k, ?_⟩)))
    rw [← e]; exact h.imp id fun h => h.imp id fun h => ⟨_, h⟩
  · exact .inr (.inr (.inr (.inr ⟨_, _, _, h⟩)))
""")
s=s.replace("variable {d ρ T U C X : 𝔐.N}","variable {d ρ T U C X A a t n m Y : 𝔐.N}")
r("@[simp] theorem tO_L","""/-- The end sequent of `dTi A a t d` without A(t). -/
theorem mem_Ga : Mem Y (tl (need (dTi A a t d))) ↔ Mem Y (need d) ∧ Y ≠ ng (hyp A (fv a)) ∧ Y ≠ ins (fv a) 0 A := by
  rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp [and_assoc, and_comm (a := Y ≠ ins (fv a) 0 A), -ne_eq]
theorem in_T : In (sT (dTi A a t d) ρ n) X ↔ ¬ Fls X ∧ ((∃ Y, Mem Y (tl (need (dTi A a t d))) ∧ X = ev ρ Y) ∨ X = num n 0 (ev ρ A)) := by
  rw [in_iff (dn_ne _ _ _ _ _ _)]; simp only [InT, hd_dn, L_inj, q1_dn, q4_dn, q5_dn]; norm_num
  exact fun _ => or_congr ⟨fun ⟨Y, _, h⟩ => ⟨Y, h⟩, fun ⟨Y, h⟩ => ⟨Y, mem_lt h.1, h⟩⟩ Iff.rfl
theorem in_W : In (sW (dTi A a t d) ρ n) X ↔ ¬ Fls X ∧ ((∃ Y, Mem Y (tl (need (dTi A a t d))) ∧ X = ev ρ Y) ∨ X = HF ρ A n) := by
  rw [in_iff (dn_ne _ _ _ _ _ _)]; simp only [InT, hd_dn, L_inj, q1_dn, q4_dn, q5_dn]; norm_num
  exact fun _ => or_congr ⟨fun ⟨Y, _, h⟩ => ⟨Y, h⟩, fun ⟨Y, h⟩ => ⟨Y, mem_lt h.1, h⟩⟩ Iff.rfl
theorem in_U : In (sU (dTi A a t d) ρ n m) X ↔ ¬ Fls X ∧ ((∃ Y, Mem Y (tl (need (dTi A a t d))) ∧ X = ev ρ Y) ∨ X = OF ρ A n m) := by
  rw [in_iff (dn_ne _ _ _ _ _ _)]; simp only [InT, hd_dn, L_inj, q1_dn, q2_dn, q4_dn, q5_dn]; norm_num
  exact fun _ => or_congr ⟨fun ⟨Y, _, h⟩ => ⟨Y, h⟩, fun ⟨Y, h⟩ => ⟨Y, mem_lt h.1, h⟩⟩ Iff.rfl
theorem in_N : In (sN ρ m n) X ↔ ¬ Fls X ∧ X = NL ρ m n := by rw [in_iff (dn_ne _ _ _ _ _ _)]; simp [InT]
@[simp] theorem tO_T : tO (sT (dTi A a t d) ρ n) = tT (dO d) n := by rw [tO, tO_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tO_W : tO (sW (dTi A a t d) ρ n) = tW (dO d) n := by rw [tO, tO_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tOT]; simp
open Classical in
theorem tO_U : tO (sU (dTi A a t d) ρ n m) = if Lam m n then Sep.ns (tT (dO d) m) one' else Sep.ns Ka one' := by rw [tO, tO_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tOT]; simp [tU]
@[simp] theorem tO_N : tO (sN ρ m n) = Ka := by rw [tO, tO_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tg_T : tg (sT d ρ n) = dg d := by rw [tg, tg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tgT]; simp
@[simp] theorem tg_W : tg (sW d ρ n) = dg d := by rw [tg, tg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tgT]; simp
@[simp] theorem tg_U : tg (sU d ρ n m) = dg d := by rw [tg, tg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tgT]; simp
@[simp] theorem tg_N : tg (sN ρ m n) = 0 := by rw [tg, tg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tgT]; simp
@[simp] theorem tO_L""")
s=s.replace("rcases gd_cases h with ⟨d, ρ, rfl⟩ | ⟨U, rfl⟩ | ⟨C, U, V, rfl⟩\n","rcases gd_cases h with ⟨d, ρ, rfl⟩ | ⟨U, rfl⟩ | ⟨C, U, V, rfl⟩ | ⟨A, a, t, d, ρ, n, hd, e⟩ | ⟨ρ, m, n, rfl, -⟩\n")
r("pos_l i.1 k.1 i.2⟩\n/-- **No false","""pos_l i.1 k.1 i.2⟩
  · have o := (nf_dO d (der_ti.mp hd).2.2.1).1
    rcases e with rfl | rfl | ⟨m, rfl⟩
    · rw [tO_T]; exact nf_tT n o
    · rw [tO_W]; refine ⟨nf_tW n o, ?_⟩; unfold tW; exact w_pos _
    · rw [tO_U]; split_ifs
      · exact ⟨nf_ns (nf_tT m o).1 nf_one', pos_l (nf_tT m o).1 nf_one' (nf_tT m o).2⟩
      · exact ⟨nf_ns nf_Ka nf_one', pos_l nf_Ka nf_one' (cW_left aA_ne)⟩
  · rw [tO_N]; exact ⟨nf_Ka, cW_left aA_ne⟩
/-- **No false""")
s=s.rstrip()+"""
  · rcases e with rfl | rfl | ⟨m, rfl⟩
    · exact (in_T.mp k).1
    · exact (in_W.mp k).1
    · exact (in_U.mp k).1
  · exact (in_N.mp k).1
"""
s=re.sub(r"(?<![\w.`])ins(?![\w])",'Gtz.ins',s)
head='''import RoadWeakBaseSepDrv
import RoadWeakBaseSepSum

/-!
# WEAK BASE, transfinite induction below K, part 4: closed trees, their end sequents and notations, in every model of RCA₀

`RoadWeakBaseGtzTre` for the system with the rule TI, with the same names; the notations are now those of N.
* New trees, for d = `dTi A a t e`, where Γ is its end sequent without A(t): **`sT d ρ n`: Γ, A(n). `sW d ρ n`: Γ, ∀y(Λ(y,n) → A(y)). `sU d ρ n m`: Γ, Λ(m,n) → A(m).** `sN ρ m n`: the formula ¬Λ(m,n), for m, n for which it is true.
* Their notations, with δ that of e and `pos n` = n, if n is a notation below K, otherwise 0: `tW δ n` = ω^(δ # K # pos n) for `sW`; `tT δ n` = `tW δ n` # δ # 1 for `sT`; `tT δ m` # 1 for `sU`, if m is before n, otherwise K # 1; K for `sN`. The derivation d has ω^(δ # K # K).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Sep
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.NxE (NFW sig_nfw nfw_zero nfw_K aA aA_ne cW_left N0 sig_n0)
open LogicUnity.CrossRepo.WeakBase.Gtz hiding need need_ex needT fn_need need_def need_ax need_or need_and need_exi need_all need_ind need_cut Der DerT derT_zero der_ex' sig_der der_iff der_ax der_or der_and der_ex der_all der_ind der_cut der_cases GTZTRE
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- K. -/
abbrev Ka : 𝔐.N := aA 0
theorem nf_Ka : NFW (Ka : 𝔐.N) := nfw_K
theorem sig_Lam : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Lam (v 0) (v 1) := by unfold Lam; rdd [sig_n0.ap1, NxE.sig_nLt.ap2]

'''
hid='mk fn_mk' # names of Gtz that Sep also has
s=s.replace("theorem _root_.LogicUnity.CrossRepo.WeakBase.Fn.max","theorem _FNMAX")
open(S+'RoadWeakBaseSepTre.lean','w').write(head.replace('GTZTRE',hid)+s+"end LogicUnity.CrossRepo.WeakBase.Sep\n#print axioms LogicUnity.CrossRepo.WeakBase.Sep.in_nfls\n")
