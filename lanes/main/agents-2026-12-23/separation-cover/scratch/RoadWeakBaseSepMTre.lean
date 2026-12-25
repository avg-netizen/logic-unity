import RoadWeakBaseSepMDrv
import RoadWeakBaseSepMSum

/-!
# Over the system M in place of the canonical codes. WEAK BASE, transfinite induction below K, part 4: closed trees, their end sequents and notations, in every model of RCA₀

Made from `RoadWeakBaseSepTre` by a change of names (lanes/main/agents-2026-12-23/separation-cover/scratch/portm.py); N, N₀ stand here for N(M), N₀(M).

`RoadWeakBaseGtzTre` for the system with the rule TI, with the same names; the notations are now those of N.
* New trees, for d = `dTi A a t e`, where Γ is its end sequent without A(t): **`sT d ρ n`: Γ, A(n). `sW d ρ n`: Γ, ∀y(Λ(y,n) → A(y)). `sU d ρ n m`: Γ, Λ(m,n) → A(m).** `sN ρ m n`: the formula ¬Λ(m,n), for m, n for which it is true.
* Their notations, with δ that of e and `pos n` = n, if n is a notation below K, otherwise 0: `tW δ n` = ω^(δ # K # pos n) for `sW`; `tT δ n` = `tW δ n` # δ # 1 for `sT`; `tT δ m` # 1 for `sU`, if m is before n, otherwise K # 1; K for `sN`. The derivation d has ω^(δ # K # K).
-/

namespace LogicUnity.CrossRepo.WeakBase.MSep
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.NxE (aA aA_ne)
open LogicUnity.CrossRepo.WeakBase.NxE.Cvo (NFW sig_nfw nfw_zero nfw_K cW_left N0 sig_n0)
open LogicUnity.CrossRepo.WeakBase.Gtz hiding need need_ex needT fn_need need_def need_ax need_or need_and need_exi need_all need_ind need_cut Der DerT derT_zero der_ex' sig_der der_iff der_ax der_or der_and der_ex der_all der_ind der_cut der_cases mk fn_mk
variable {𝔐 : Model.{0}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- K. -/
abbrev Ka : 𝔐.N := aA 0
theorem nf_Ka : NFW (Ka : 𝔐.N) := nfw_K
theorem sig_Lam : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Lam (v 0) (v 1) := by unfold Lam; rdd [sig_n0.ap1, NxE.Cvo.sig_nLt.ap2]

/-! ### The notation and the rank bound of a derivation -/

/-- One step of the two recursions. -/
noncomputable def dOT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 then one' else if hd x = L 2 ∨ hd x = L 6 then MSep.ns (MSep.ns (N (q4 x)) (N (q5 x))) one' else if hd x = L 5 then ow (MSep.ns (N (q4 x)) (N (q5 x))) else if hd x = L 7 then ow (MSep.ns (MSep.ns (N (q4 x)) Ka) Ka) else MSep.ns (N (q4 x)) one'
noncomputable def dgT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 then 0 else if hd x = L 2 then max (N (q4 x)) (N (q5 x)) else if hd x = L 5 ∨ hd x = L 6 then max (max (N (q4 x)) (N (q5 x))) (rk (q1 x)) else if hd x = L 7 then max (N (q4 x)) (rk (hyp (q1 x) (fv (q2 x)))) else N (q4 x)
theorem dO_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = dOT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => dOT (fun y => ent s y) x) (by unfold dOT one'; ddd [MSep.fn_ns.app2, fn_ow.app1])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold dOT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
theorem dg_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = dgT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => dgT (fun y => ent s y) x) (by unfold dgT; ddd [Fn.max, fn_rk.app1, fn_hyp.app2])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold dgT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
/-- **The notation of the derivation d.** -/
noncomputable def dO (d : 𝔐.N) : 𝔐.N := dO_ex.choose d
/-- **The largest rank of a cut formula or induction formula in d.** -/
noncomputable def dg (d : 𝔐.N) : 𝔐.N := dg_ex.choose d
theorem fn_dO : Fn fun v : Fin 1 → 𝔐.N => dO (v 0) := dO_ex.choose_spec.1
theorem fn_dg : Fn fun v : Fin 1 → 𝔐.N => dg (v 0) := dg_ex.choose_spec.1
theorem dO_def {x : 𝔐.N} (x0 : x ≠ 0) : dO x = dOT dO x := dO_ex.choose_spec.2 x x0
theorem dg_def {x : 𝔐.N} (x0 : x ≠ 0) : dg x = dgT dg x := dg_ex.choose_spec.2 x x0
section
variable (i j s t u v a A B C d e : 𝔐.N)
@[simp] theorem dO_ax : dO (dAx j s t u v) = one' := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_or : dO (dOr i A B d) = MSep.ns (dO d) one' := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_and : dO (dAnd A B d e) = MSep.ns (MSep.ns (dO d) (dO e)) one' := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_exi : dO (dEx A t d) = MSep.ns (dO d) one' := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_all : dO (dAl A a d) = MSep.ns (dO d) one' := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_ind : dO (dInd A a t d e) = ow (MSep.ns (dO d) (dO e)) := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_cut : dO (dCut C d e) = MSep.ns (MSep.ns (dO d) (dO e)) one' := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_ti : dO (dTi A a t d) = ow (MSep.ns (MSep.ns (dO d) Ka) Ka) := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dg_ti : dg (dTi A a t d) = max (dg d) (rk (hyp A (fv a))) := by rw [dg_def (dn_ne _ _ _ _ _ _), dgT]; simp
@[simp] theorem dg_or : dg (dOr i A B d) = dg d := by rw [dg_def (dn_ne _ _ _ _ _ _), dgT]; simp
@[simp] theorem dg_and : dg (dAnd A B d e) = max (dg d) (dg e) := by rw [dg_def (dn_ne _ _ _ _ _ _), dgT]; simp
@[simp] theorem dg_exi : dg (dEx A t d) = dg d := by rw [dg_def (dn_ne _ _ _ _ _ _), dgT]; simp
@[simp] theorem dg_all : dg (dAl A a d) = dg d := by rw [dg_def (dn_ne _ _ _ _ _ _), dgT]; simp
@[simp] theorem dg_ind : dg (dInd A a t d e) = max (max (dg d) (dg e)) (rk A) := by rw [dg_def (dn_ne _ _ _ _ _ _), dgT]; simp
@[simp] theorem dg_cut : dg (dCut C d e) = max (max (dg d) (dg e)) (rk C) := by rw [dg_def (dn_ne _ _ _ _ _ _), dgT]; simp
end
theorem nf_dO (d : 𝔐.N) : Der d → NFW (dO d) ∧ NxE.Cvo.nLt 0 (dO d) := by
  refine strong1 (R := fun d => Der d → NFW (dO d) ∧ NxE.Cvo.nLt 0 (dO d)) (by gdd [sig_der.ap1, sig_nfw.ap1, fn_dO.app1, NxE.Cvo.sig_nLt.ap2]) (fun d ih h => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact derT_zero (der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨A, a, t, e, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
  · rw [dO_ax]; exact ⟨nf_one', w_pos _⟩
  · have i := i4 (der_or.mp h).2.2; rw [dO_or]; exact ⟨nf_ns i.1 nf_one', pos_l i.1 nf_one' i.2⟩
  · have i := i4 (der_and.mp h).2.1; have k := i5 (der_and.mp h).2.2; rw [dO_and]; have l := nf_ns i.1 k.1; exact ⟨nf_ns l nf_one', pos_l l nf_one' (pos_l i.1 k.1 i.2)⟩
  · have i := i4 (der_ex.mp h).2.2; rw [dO_exi]; exact ⟨nf_ns i.1 nf_one', pos_l i.1 nf_one' i.2⟩
  · have i := i4 (der_all.mp h).2.1; rw [dO_all]; exact ⟨nf_ns i.1 nf_one', pos_l i.1 nf_one' i.2⟩
  · have i := i4 (der_ind.mp h).2.2.1; have k := i5 (der_ind.mp h).2.2.2.1; rw [dO_ind]; exact ⟨nf_w (nf_ns i.1 k.1), w_pos _⟩
  · have i := i4 (der_cut.mp h).2.1; have k := i5 (der_cut.mp h).2.2; rw [dO_cut]; have l := nf_ns i.1 k.1; exact ⟨nf_ns l nf_one', pos_l l nf_one' (pos_l i.1 k.1 i.2)⟩
  · have i := i4 (der_ti.mp h).2.2.1; rw [dO_ti]; exact ⟨nf_w (nf_ns (nf_ns i.1 nf_Ka) nf_Ka), w_pos _⟩

/-! ### Closed trees -/

/-- The derivation d with the numbers of ρ for its free variables. -/
abbrev sL (d ρ : 𝔐.N) : 𝔐.N := dn 0 0 0 0 d ρ
/-- "Lower the cut rank by one." -/
abbrev sR (T : 𝔐.N) : 𝔐.N := dn 1 0 0 0 T 0
/-- The cut on the evaluated formula C. -/
abbrev sK (C T U : 𝔐.N) : 𝔐.N := dn 2 C 0 0 T U

/-- **The three nodes for transfinite induction**, for d = `dTi A a t e`, where Γ is its end sequent without A(t). `sT d ρ n`: Γ, A(n). `sW d ρ n`: Γ, ∀y(Λ(y,n) → A(y)). `sU d ρ n m`: Γ, Λ(m,n) → A(m). -/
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
theorem nf_pos (n : 𝔐.N) : NFW (pos n) ∧ NxE.Cvo.nLt (pos n) Ka := by
  unfold pos; split_ifs with h; exacts [h, ⟨nfw_zero, cW_left aA_ne⟩]
theorem pos_eq {n : 𝔐.N} (h : N0 n) : pos n = n := if_pos h
/-- The notations of `sW` and of `sT`, where δ is the notation of the premise. -/
noncomputable def tW (δ n : 𝔐.N) : 𝔐.N := ow (MSep.ns (MSep.ns δ Ka) (pos n))
noncomputable def tT (δ n : 𝔐.N) : 𝔐.N := MSep.ns (MSep.ns (tW δ n) δ) one'
theorem fn_tW : Fn fun v : Fin 2 → 𝔐.N => tW (v 0) (v 1) := by unfold tW; exact fn_ow.app1 (MSep.fn_ns.app2 (MSep.fn_ns.app2 (.var 0) (.const _)) (fn_pos.app1 (.var 1)))
theorem fn_tT : Fn fun v : Fin 2 → 𝔐.N => tT (v 0) (v 1) := by unfold tT; exact MSep.fn_ns.app2 (MSep.fn_ns.app2 (fn_tW.app2 (.var 0) (.var 1)) (.var 0)) (.const _)
theorem nf_tW {δ : 𝔐.N} (n : 𝔐.N) (h : NFW δ) : NFW (tW δ n) := nf_w (nf_ns (nf_ns h nf_Ka) (nf_pos n).1)
theorem nf_tT {δ : 𝔐.N} (n : 𝔐.N) (h : NFW δ) : NFW (tT δ n) ∧ NxE.Cvo.nLt 0 (tT δ n) :=
  have a := nf_ns (nf_tW n h) h
  ⟨nf_ns a nf_one', pos_l a nf_one' (pos_l (nf_tW n h) h (w_pos _))⟩
open Classical in
/-- The notation of `sU`. -/
noncomputable def tU (δ n m : 𝔐.N) : 𝔐.N := if Lam m n then MSep.ns (tT δ m) one' else MSep.ns Ka one'
open Classical in
theorem fn_tU : Fn fun v : Fin 3 → 𝔐.N => tU (v 0) (v 1) (v 2) := by
  unfold tU; exact .ite (sig_Lam.ap2 (.var 2) (.var 1)) (MSep.fn_ns.app2 (fn_tT.app2 (.var 0) (.var 2)) (.const _)) (.const _)
attribute [local irreducible] pos tW tT tU

def GdT (D : 𝔐.N → Prop) (x : 𝔐.N) : Prop := (x = sL (q4 x) (q5 x) ∧ Der (q4 x)) ∨ (x = sR (q4 x) ∧ D (q4 x)) ∨ (x = sK (q1 x) (q4 x) (q5 x) ∧ D (q4 x) ∧ D (q5 x)) ∨
  ((x = sT (q4 x) (q5 x) (q1 x) ∨ x = sW (q4 x) (q5 x) (q1 x) ∨ x = sU (q4 x) (q5 x) (q1 x) (q2 x)) ∧ q4 x = dTi (q1 (q4 x)) (q2 (q4 x)) (q3 (q4 x)) (q4 (q4 x)) ∧ Der (q4 x)) ∨
  (x = sN (q1 x) (q2 x) (q3 x) ∧ ¬ Lam (q2 x) (q3 x))
theorem gd_ex : ∃ R : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => R (v 0)) ∧ ∀ x, R x ↔ GdT R x := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun _ _ x s => GdT (fun y => ent s (pair 0 (pair 0 y)) = 1) x) (by unfold GdT; ddd [sig_der.ap1, sig_Lam.ap2])
  refine ⟨fun x => R 0 0 x, hR.ap3 (.const 0) (.const 0) (.var 0), fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e 0 0 x
  beta_reduce; rw [h]
  by_cases x0 : x = 0
  · subst x0; simp [GdT]
  unfold GdT; beta_reduce; rw [val _ _ zero_le (q4_lt x0), val _ _ zero_le (q5_lt x0)]
/-- **T is a closed tree.** -/
def Gd (T : 𝔐.N) : Prop := gd_ex.choose T
theorem sig_gd : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Gd (v 0) := gd_ex.choose_spec.1
theorem gd_iff {T : 𝔐.N} : Gd T ↔ GdT Gd T := gd_ex.choose_spec.2 T

def InT (D : 𝔐.N → 𝔐.N → Prop) (X x : 𝔐.N) : Prop :=
  (hd x = L 0 ∧ ¬ Fls X ∧ ∃ Y, Y < need (q4 x) ∧ Mem Y (need (q4 x)) ∧ X = ev (q5 x) Y) ∨ (hd x = L 1 ∧ D X (q4 x)) ∨ (hd x = L 2 ∧ (D X (q4 x) ∧ ¬ X = q1 x ∨ D X (q5 x) ∧ ¬ X = ng (q1 x))) ∨
  (hd x = L 6 ∧ ¬ Fls X ∧ ((∃ Y, Y < tl (need (q4 x)) ∧ Mem Y (tl (need (q4 x))) ∧ X = ev (q5 x) Y) ∨ X = num (q1 x) 0 (ev (q5 x) (q1 (q4 x))))) ∨
  (hd x = L 7 ∧ ¬ Fls X ∧ ((∃ Y, Y < tl (need (q4 x)) ∧ Mem Y (tl (need (q4 x))) ∧ X = ev (q5 x) Y) ∨ X = HF (q5 x) (q1 (q4 x)) (q1 x))) ∨
  (hd x = L 8 ∧ ¬ Fls X ∧ ((∃ Y, Y < tl (need (q4 x)) ∧ Mem Y (tl (need (q4 x))) ∧ X = ev (q5 x) Y) ∨ X = OF (q5 x) (q1 (q4 x)) (q1 x) (q2 x))) ∨
  (hd x = L 9 ∧ ¬ Fls X ∧ X = NL (q1 x) (q2 x) (q3 x))
theorem in_ex : ∃ R : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) ∧ ∀ X x, x ≠ 0 → (R X x ↔ InT R X x) := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun X _ x s => InT (fun X y => ent s (pair X (pair 0 y)) = 1) X x) (by unfold InT; ddd [sig_fls, sig_mem.ap2, fn_need.app1, fn_ev.app2, fn_ng.app1, fn_num.app3, fn_HF.app3, fn_OF.app4, fn_NL.app3])
  refine ⟨fun X x => R X 0 x, hR.ap3 (.var 0) (.const 0) (.var 1), fun X x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e X 0 x
  beta_reduce; rw [h]
  unfold InT; beta_reduce; rw [val _ _ zero_le (q4_lt x0), val _ _ zero_le (q5_lt x0)]
/-- **X is in the end sequent of T.** -/
def In (T X : 𝔐.N) : Prop := in_ex.choose X T
theorem sig_in : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => In (v 0) (v 1) := in_ex.choose_spec.1.ap2 (.var 1) (.var 0)
theorem in_iff {T X : 𝔐.N} (x0 : T ≠ 0) : In T X ↔ InT (fun X T => In T X) X T := in_ex.choose_spec.2 X T x0

noncomputable def tOT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in if hd x = L 0 then dO (q4 x) else if hd x = L 1 then ow (N (q4 x)) else if hd x = L 6 then tT (dO (q4 (q4 x))) (q1 x) else if hd x = L 7 then tW (dO (q4 (q4 x))) (q1 x)
  else if hd x = L 8 then tU (dO (q4 (q4 x))) (q1 x) (q2 x) else if hd x = L 9 then Ka else MSep.ns (N (q4 x)) (N (q5 x))
noncomputable def tgT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in if hd x = L 0 then dg (q4 x) else if hd x = L 1 then pd (N (q4 x)) else if hd x = L 6 ∨ hd x = L 7 ∨ hd x = L 8 then dg (q4 x) else if hd x = L 9 then 0 else max (max (N (q4 x)) (N (q5 x))) (rk (q1 x))
theorem tO_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = tOT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => tOT (fun y => ent s y) x) (by unfold tOT; ddd [MSep.fn_ns.app2, fn_ow.app1, fn_dO.app1, fn_tT.app2, fn_tW.app2, fn_tU.app3])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold tOT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
theorem tg_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = tgT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => tgT (fun y => ent s y) x) (by unfold tgT; ddd [Fn.max, fn_rk.app1, fn_dg.app1])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold tgT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
/-- **The notation of the tree T.** -/
noncomputable def tO (T : 𝔐.N) : 𝔐.N := tO_ex.choose T
/-- **The rank bound of T**: the ranks of the cuts, less one for each node `sR` below them. -/
noncomputable def tg (T : 𝔐.N) : 𝔐.N := tg_ex.choose T
theorem fn_tO : Fn fun v : Fin 1 → 𝔐.N => tO (v 0) := tO_ex.choose_spec.1
theorem fn_tg : Fn fun v : Fin 1 → 𝔐.N => tg (v 0) := tg_ex.choose_spec.1
section
variable {d ρ T U C X A a t n m Y : 𝔐.N}
@[simp] theorem gd_L : Gd (sL d ρ) ↔ Der d := by rw [gd_iff]; simp [GdT]
@[simp] theorem gd_R : Gd (sR T) ↔ Gd T := by rw [gd_iff]; simp [GdT]
@[simp] theorem gd_K : Gd (sK C T U) ↔ Gd T ∧ Gd U := by rw [gd_iff]; simp [GdT]
@[simp] theorem gd_T : Gd (sT (dTi A a t d) ρ n) ↔ Der (dTi A a t d) := by rw [gd_iff]; simp [GdT]
@[simp] theorem gd_W : Gd (sW (dTi A a t d) ρ n) ↔ Der (dTi A a t d) := by rw [gd_iff]; simp [GdT]
@[simp] theorem gd_U : Gd (sU (dTi A a t d) ρ n m) ↔ Der (dTi A a t d) := by rw [gd_iff]; simp [GdT]
@[simp] theorem gd_N : Gd (sN ρ m n) ↔ ¬ Lam m n := by rw [gd_iff]; simp [GdT]
theorem gd_cases (h : Gd T) : (∃ d ρ, T = sL d ρ) ∨ (∃ U, T = sR U) ∨ (∃ C U V, T = sK C U V) ∨
    (∃ A a t d ρ n, Der (dTi A a t d) ∧ (T = sT (dTi A a t d) ρ n ∨ T = sW (dTi A a t d) ρ n ∨ ∃ m, T = sU (dTi A a t d) ρ n m)) ∨ ∃ ρ m n, T = sN ρ m n ∧ ¬ Lam m n := by
  rcases gd_iff.mp h with h | h | h | ⟨h, e, k⟩ | h
  · exact .inl ⟨_, _, h.1⟩
  · exact .inr (.inl ⟨_, h.1⟩)
  · exact .inr (.inr (.inl ⟨_, _, _, h.1⟩))
  · refine .inr (.inr (.inr (.inl ⟨q1 (q4 T), q2 (q4 T), q3 (q4 T), q4 (q4 T), q5 T, q1 T, e ▸ k, ?_⟩)))
    rw [← e]; exact h.imp id fun h => h.imp id fun h => ⟨_, h⟩
  · exact .inr (.inr (.inr (.inr ⟨_, _, _, h⟩)))
theorem in_L : In (sL d ρ) X ↔ ¬ Fls X ∧ ∃ Y, Mem Y (need d) ∧ X = ev ρ Y := by
  rw [in_iff (dn_ne _ _ _ _ _ _)]; simp only [InT, hd_dn, L_inj, q4_dn, q5_dn]; norm_num
  exact fun _ => ⟨fun ⟨Y, _, h⟩ => ⟨Y, h⟩, fun ⟨Y, h⟩ => ⟨Y, mem_lt h.1, h⟩⟩
theorem in_R : In (sR T) X ↔ In T X := by rw [in_iff (dn_ne _ _ _ _ _ _)]; simp [InT]
theorem in_K : In (sK C T U) X ↔ In T X ∧ X ≠ C ∨ In U X ∧ X ≠ ng C := by rw [in_iff (dn_ne _ _ _ _ _ _)]; simp [InT]
/-- The end sequent of `dTi A a t d` without A(t). -/
theorem mem_Ga : Mem Y (tl (need (dTi A a t d))) ↔ Mem Y (need d) ∧ Y ≠ ng (hyp A (fv a)) ∧ Y ≠ Gtz.ins (fv a) 0 A := by
  rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp [and_assoc, and_comm (a := Y ≠ Gtz.ins (fv a) 0 A), -ne_eq]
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
theorem tO_U : tO (sU (dTi A a t d) ρ n m) = if Lam m n then MSep.ns (tT (dO d) m) one' else MSep.ns Ka one' := by rw [tO, tO_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tOT]; simp [tU]
@[simp] theorem tO_N : tO (sN ρ m n) = Ka := by rw [tO, tO_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tg_T : tg (sT d ρ n) = dg d := by rw [tg, tg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tgT]; simp
@[simp] theorem tg_W : tg (sW d ρ n) = dg d := by rw [tg, tg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tgT]; simp
@[simp] theorem tg_U : tg (sU d ρ n m) = dg d := by rw [tg, tg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tgT]; simp
@[simp] theorem tg_N : tg (sN ρ m n) = 0 := by rw [tg, tg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tgT]; simp
@[simp] theorem tO_L : tO (sL d ρ) = dO d := by rw [tO, tO_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tO_R : tO (sR T) = ow (tO T) := by rw [tO, tO_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tOT]; simp [tO]
@[simp] theorem tO_K : tO (sK C T U) = MSep.ns (tO T) (tO U) := by rw [tO, tO_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tOT]; simp [tO]
@[simp] theorem tg_L : tg (sL d ρ) = dg d := by rw [tg, tg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tgT]; simp
@[simp] theorem tg_R : tg (sR T) = pd (tg T) := by rw [tg, tg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tgT]; simp [tg]
@[simp] theorem tg_K : tg (sK C T U) = max (max (tg T) (tg U)) (rk C) := by rw [tg, tg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tgT]; simp [tg]
theorem lt_R (T : 𝔐.N) : T < sR T := by simpa using q4_lt (dn_ne 1 0 0 0 T 0)
theorem lt_K (C T U : 𝔐.N) : T < sK C T U ∧ U < sK C T U := ⟨by simpa using q4_lt (dn_ne 2 C 0 0 T U), by simpa using q5_lt (dn_ne 2 C 0 0 T U)⟩
end
theorem nf_tO (T : 𝔐.N) : Gd T → NFW (tO T) ∧ NxE.Cvo.nLt 0 (tO T) := by
  refine strong1 (R := fun d => Gd d → NFW (tO d) ∧ NxE.Cvo.nLt 0 (tO d)) (by gdd [sig_gd.ap1, sig_nfw.ap1, fn_tO.app1, NxE.Cvo.sig_nLt.ap2]) (fun T ih h => ?_) T
  rcases gd_cases h with ⟨d, ρ, rfl⟩ | ⟨U, rfl⟩ | ⟨C, U, V, rfl⟩ | ⟨A, a, t, d, ρ, n, hd, e⟩ | ⟨ρ, m, n, rfl, -⟩
  · rw [tO_L]; exact nf_dO d (gd_L.mp h)
  · have i := ih U (lt_R U) (gd_R.mp h)
    rw [tO_R]; exact ⟨nf_w i.1, w_pos _⟩
  · have i := ih U (lt_K C U V).1 (gd_K.mp h).1
    have k := ih V (lt_K C U V).2 (gd_K.mp h).2
    rw [tO_K]; exact ⟨nf_ns i.1 k.1, pos_l i.1 k.1 i.2⟩
  · have o := (nf_dO d (der_ti.mp hd).2.2.1).1
    rcases e with rfl | rfl | ⟨m, rfl⟩
    · rw [tO_T]; exact nf_tT n o
    · rw [tO_W]; refine ⟨nf_tW n o, ?_⟩; unfold tW; exact w_pos _
    · rw [tO_U]; split_ifs
      · exact ⟨nf_ns (nf_tT m o).1 nf_one', pos_l (nf_tT m o).1 nf_one' (nf_tT m o).2⟩
      · exact ⟨nf_ns nf_Ka nf_one', pos_l nf_Ka nf_one' (cW_left aA_ne)⟩
  · rw [tO_N]; exact ⟨nf_Ka, cW_left aA_ne⟩
/-- **No false closed literal is in the end sequent of a tree.** -/
theorem in_nfls {T X : 𝔐.N} : Gd T → In T X → ¬ Fls X := by
  refine strong2 (R := fun T X => Gd T → In T X → ¬ Fls X) (by gdd [sig_gd.ap1, sig_in.ap2, sig_fls]) (fun T ih X h k => ?_) T X
  rcases gd_cases h with ⟨d, ρ, rfl⟩ | ⟨U, rfl⟩ | ⟨C, U, V, rfl⟩ | ⟨A, a, t, d, ρ, n, hd, e⟩ | ⟨ρ, m, n, rfl, -⟩
  · exact (in_L.mp k).1
  · exact ih U (lt_R U) X (gd_R.mp h) (in_R.mp k)
  · rcases in_K.mp k with k | k
    · exact ih U (lt_K C U V).1 X (gd_K.mp h).1 k.1
    · exact ih V (lt_K C U V).2 X (gd_K.mp h).2 k.1
  · rcases e with rfl | rfl | ⟨m, rfl⟩
    · exact (in_T.mp k).1
    · exact (in_W.mp k).1
    · exact (in_U.mp k).1
  · exact (in_N.mp k).1
end LogicUnity.CrossRepo.WeakBase.MSep
#print axioms LogicUnity.CrossRepo.WeakBase.MSep.in_nfls
