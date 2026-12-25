import RoadWeakBaseSepFSum
import LogicUnity.CrossRepo.RoadWeakBaseGtsTre
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetEmb

/-!
# WEAK BASE, the system S with transfinite induction along all canonical codes: closed trees, their end sequents and heights, in every model of RCA₀

`RoadWeakBaseGtsTre` for the system of `RoadWeakBaseSepFDrv`, with the same names, in the namespace `Gts.SepF`; the heights are those of `RoadWeakBaseSepFSum`. The parts of formulas, the ranks `fr` and the heights `sh` are those of that module.
* New nodes, all upper: `sT d ρ n` (Γ, A(n)), `sW d ρ n` (Γ, ∀y(Λ(y,n) → A(y))), `sU d ρ n m` (Γ, Λ(m,n) → A(m)), for d = `dTi A a t e`, and `sN ρ m n` (¬Λ(m,n), if this is true).
* `NL`, `HF`, `OF`: the values of the three formulas; `ev_hyp`, `sh_HF`.
* `dO d`, `tO T`: the heights; the rule TI has `tD δ`. `vn_dO`, `vn_tO`: a sorted sum in M, and not 0. `in_nfls`: no false closed literal is in the end sequent of a tree.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepF
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open LogicUnity.CrossRepo.WeakBase.Unprov (cF bnd tm_bnd fm_cF)
variable {𝔐 : Model.{0}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The formula Λ as a code of S -/

/-- A formula of PAT has no quantifiers over sets. -/
theorem sh_fm {K A : 𝔐.N} (h : Gtz.Fm K A) : sh A = 0 := by
  refine Gtz.Hil.fm_ind (R := fun A _ _ => sh A = 0) (by gdd [fn_sh.app1]) ?_ ?_ ?_ ?_ ?_ ?_ h 0
  · intro s t K k _ _; simp
  · intro s t K k _ _; simp
  · intro A B K k _ _ h h'; simp [h, h', Gts.up]
  · intro A B K k _ _ h h'; simp [h, h', Gts.up]
  · intro F K k _ h; simp [h, Gts.up]
  · intro F K k _ h; simp [h, Gts.up]
theorem fm_LC : Gtz.Fm (L 2) (LC : 𝔐.N) ∧ Gtz.Fm (L 2) (Gtz.ng (LC : 𝔐.N)) := by
  rw [LC]; exact fm_cF lam fun i j l => Fin.cases (tm_bnd (by omega)) (fun i => Fin.cases (tm_bnd (by omega)) (fun i => i.elim0) i) i
theorem lc_s (t : 𝔐.N) : lc t = ins false t 1 LC := by rw [lc, ins_emb fm_LC.1]
/-- The values of ¬Λ(m,n), of ∀y(Λ(y,n) → A(y)) and of Λ(m,n) → A(m). -/
noncomputable def NL (ρ m n : 𝔐.N) : 𝔐.N := ng (rep false (cst m) 0 (rep false (cst n) 1 (ev ρ LC)))
noncomputable def HF (ρ A n : 𝔐.N) : 𝔐.N := Al (Or' (ng (rep false (cst n) 1 (ev ρ LC))) (ev ρ A))
noncomputable def OF (ρ A n m : 𝔐.N) : 𝔐.N := Or' (NL ρ m n) (rep false (cst m) 0 (ev ρ A))
theorem fn_NL : Fn fun v : Fin 3 → 𝔐.N => NL (v 0) (v 1) (v 2) := by unfold NL; gdd [fn_ng.app1, (fn_rep _).app3, fn_ev.app2]
theorem fn_HF : Fn fun v : Fin 3 → 𝔐.N => HF (v 0) (v 1) (v 2) := by unfold HF; gdd [fn_ng.app1, (fn_rep _).app3, fn_ev.app2]
theorem fn_OF : Fn fun v : Fin 4 → 𝔐.N => OF (v 0) (v 1) (v 2) (v 3) := by unfold OF; gdd [fn_NL.app3, (fn_rep _).app3, fn_ev.app2]
theorem ev_hyp {ρ A t n : 𝔐.N} (h : ev ρ t = cst n) : ev ρ (hyp A t) = HF ρ A n := by rw [hyp_eq, HF, ev_Al, ev_Or, ev_ng, lc_s, ev_ins h]
theorem sh_HF (ρ A n : 𝔐.N) : sh (HF ρ A n) = Gts.up (Gts.up (sh A)) := by
  rw [HF, sh_Al, sh_Or, ← rep_ng (ng_lab (hd_nd _ _ _) (by norm_num)), ← ev_ng, sh_rep (sh_cst _), sh_ev, sh_ev, ng_emb fm_LC.1, sh_fm fm_LC.2, max_eq_right zero_le]
theorem cj_HF (ρ A n : 𝔐.N) : Cj (HF ρ A n) := cj_Al
theorem dj_OF (ρ A n m : 𝔐.N) : Dj (OF ρ A n m) := dj_Or
/-- The parts. -/
theorem sub_HF (ρ A n m : 𝔐.N) : Sub (HF ρ A n) m = OF ρ A n m := by rw [HF, sub_Al, rep_Or, rep_ng (ng_lab (hd_nd _ _ _) (by norm_num)), OF, NL]
attribute [local irreducible] NL HF OF pos tT tW tU tD GG KK

/-! ### The notation and the bound of a derivation -/

/-- One step of the two recursions. -/
noncomputable def dOT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 then one' else if hd x = L 12 then tD (N (q4 x)) else if hd x = L 7 then vom else if hd x = L 2 ∨ hd x = L 6 then vS (vs (N (q4 x)) (N (q5 x))) else if hd x = L 5 then vw (vs (N (q4 x)) (N (q5 x))) else vS (N (q4 x))
noncomputable def dhT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 ∨ hd x = L 7 then 0 else if hd x = L 12 then max (N (q4 x)) (Gts.up (Gts.up (sh (q1 x)))) else if hd x = L 2 then max (N (q4 x)) (N (q5 x)) else if hd x = L 5 ∨ hd x = L 6 then max (max (N (q4 x)) (N (q5 x))) (sh (q1 x)) else N (q4 x)
attribute [local irreducible] vw vs vS one' vom in
theorem dO_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = dOT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => dOT (fun y => ent s y) x) (by unfold dOT; ddd [fn_vs.app2, fn_vS.app1, fn_vw.app1, Fn.tv, fn_tD.app1])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold dOT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
theorem dh_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = dhT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => dhT (fun y => ent s y) x) (by unfold dhT Gts.up; ddd [Fn.max, fn_sh.app1])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold dhT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
/-- **The notation of the derivation d.** -/
noncomputable def dO (d : 𝔐.N) : 𝔐.N := dO_ex.choose d
/-- **The largest height `sh` of a cut formula or induction formula in d.** -/
noncomputable def dh (d : 𝔐.N) : 𝔐.N := dh_ex.choose d
theorem fn_dO : Fn fun v : Fin 1 → 𝔐.N => dO (v 0) := dO_ex.choose_spec.1
theorem fn_dh : Fn fun v : Fin 1 → 𝔐.N => dh (v 0) := dh_ex.choose_spec.1
theorem dO_def {x : 𝔐.N} (x0 : x ≠ 0) : dO x = dOT dO x := dO_ex.choose_spec.2 x x0
theorem dh_def {x : 𝔐.N} (x0 : x ≠ 0) : dh x = dhT dh x := dh_ex.choose_spec.2 x x0
section
variable (i j s t u v a A B C F X d e : 𝔐.N)
@[simp] theorem dO_ax : dO (dAx j s t u v) = one' := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_xs : dO (dXs s t X) = vom := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_or : dO (dOr i A B d) = vS (dO d) := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_and : dO (dAnd A B d e) = vS (vs (dO d) (dO e)) := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_exi : dO (dEx A t d) = vS (dO d) := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_all : dO (dAl A a d) = vS (dO d) := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_ind : dO (dInd A a t d e) = vw (vs (dO d) (dO e)) := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_cut : dO (dCut C d e) = vS (vs (dO d) (dO e)) := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_me : dO (dMe A t d) = vS (dO d) := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_nm : dO (dNm A t d) = vS (dO d) := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_es : dO (dEs F X d) = vS (dO d) := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_as : dO (dAs F a d) = vS (dO d) := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_ti : dO (dTi A a t d) = tD (dO d) := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dh_ti : dh (dTi A a t d) = max (dh d) (Gts.up (Gts.up (sh A))) := by rw [dh_def (dn_ne _ _ _ _ _ _), dhT]; simp
@[simp] theorem dh_xs : dh (dXs s t X) = 0 := by rw [dh_def (dn_ne _ _ _ _ _ _), dhT]; simp
@[simp] theorem dh_or : dh (dOr i A B d) = dh d := by rw [dh_def (dn_ne _ _ _ _ _ _), dhT]; simp
@[simp] theorem dh_and : dh (dAnd A B d e) = max (dh d) (dh e) := by rw [dh_def (dn_ne _ _ _ _ _ _), dhT]; simp
@[simp] theorem dh_exi : dh (dEx A t d) = dh d := by rw [dh_def (dn_ne _ _ _ _ _ _), dhT]; simp
@[simp] theorem dh_all : dh (dAl A a d) = dh d := by rw [dh_def (dn_ne _ _ _ _ _ _), dhT]; simp
@[simp] theorem dh_ind : dh (dInd A a t d e) = max (max (dh d) (dh e)) (sh A) := by rw [dh_def (dn_ne _ _ _ _ _ _), dhT]; simp
@[simp] theorem dh_cut : dh (dCut C d e) = max (max (dh d) (dh e)) (sh C) := by rw [dh_def (dn_ne _ _ _ _ _ _), dhT]; simp
@[simp] theorem dh_me : dh (dMe A t d) = dh d := by rw [dh_def (dn_ne _ _ _ _ _ _), dhT]; simp
@[simp] theorem dh_nm : dh (dNm A t d) = dh d := by rw [dh_def (dn_ne _ _ _ _ _ _), dhT]; simp
@[simp] theorem dh_es : dh (dEs F X d) = dh d := by rw [dh_def (dn_ne _ _ _ _ _ _), dhT]; simp
@[simp] theorem dh_as : dh (dAs F a d) = dh d := by rw [dh_def (dn_ne _ _ _ _ _ _), dhT]; simp
end
theorem vn_dO (d : 𝔐.N) : Der d → Vn (dO d) ∧ vLt 0 (dO d) := by
  refine strong1 (R := fun d => Der d → Vn (dO d) ∧ vLt 0 (dO d)) (by gdd [sig_der.ap1, sig_vn.ap1, fn_dO.app1, sig_vLt.ap2]) (fun d ih h => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact derT_zero (der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  have S {a : 𝔐.N} (h : Vn a) : Vn (vS a) ∧ vLt 0 (vS a) := ⟨vn_vS h, pos_vS h⟩
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨s, t, X, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ | ⟨A, a, t, e, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
  · rw [dO_ax]; exact ⟨vn_one, zero_vLt⟩
  · rw [dO_or]; exact S (i4 (der_or.mp h).2.2).1
  · rw [dO_and]; exact S (vn_vs (i4 (der_and.mp h).2.1).1 (i5 (der_and.mp h).2.2).1)
  · rw [dO_exi]; exact S (i4 (der_ex.mp h).2.2).1
  · rw [dO_all]; exact S (i4 (der_all.mp h).2.1).1
  · rw [dO_ind]; exact ⟨vn_vw (vn_vs (i4 (der_ind.mp h).2.2.1).1 (i5 (der_ind.mp h).2.2.2.1).1), pos_vw _⟩
  · rw [dO_cut]; exact S (vn_vs (i4 (der_cut.mp h).2.1).1 (i5 (der_cut.mp h).2.2).1)
  · rw [dO_xs]; exact ⟨vn_vom, zero_vLt⟩
  · rw [dO_me]; exact S (i4 (der_me.mp h).2).1
  · rw [dO_nm]; exact S (i4 (der_nm.mp h).2).1
  · rw [dO_es]; exact S (i4 (der_es.mp h).2.2).1
  · rw [dO_as]; exact S (i4 (der_as.mp h).2.1).1
  · rw [dO_ti]; exact vn_tD (i4 (der_ti.mp h).2.2.1).1

/-! ### Closed trees -/

/-- The derivation d with the values of ρ for its free variables. -/
abbrev sL (d ρ : 𝔐.N) : 𝔐.N := dn 0 0 0 0 d ρ
/-- "Lower the bound by one." -/
abbrev sR (T : 𝔐.N) : 𝔐.N := dn 1 0 0 0 T 0
/-- The cut on the evaluated formula C. -/
abbrev sK (C T U : 𝔐.N) : 𝔐.N := dn 2 C 0 0 T U
/-- **From upper to lower trees**: all cuts on formulas without quantifiers over sets are lowered at once. -/
abbrev sE (T : 𝔐.N) : 𝔐.N := dn 3 0 0 0 T 0
/-- C, ¬C; and its premise C_m, ¬C. -/
abbrev sI (C : 𝔐.N) : 𝔐.N := dn 4 C 0 0 0 0
abbrev sJ (C m : 𝔐.N) : 𝔐.N := dn 5 C m 0 0 0

/-- **The three nodes for transfinite induction**, for d = `dTi A a t e`, where Γ is its end sequent without A(t). `sT d ρ n`: Γ, A(n). `sW d ρ n`: Γ, ∀y(Λ(y,n) → A(y)). `sU d ρ n m`: Γ, Λ(m,n) → A(m). -/
abbrev sT (d ρ n : 𝔐.N) : 𝔐.N := dn 6 n 0 0 d ρ
abbrev sW (d ρ n : 𝔐.N) : 𝔐.N := dn 7 n 0 0 d ρ
abbrev sU (d ρ n m : 𝔐.N) : 𝔐.N := dn 8 n m 0 d ρ
/-- **The true formula ¬Λ(m,n)**, where m is not a canonical code before the canonical code n. -/
abbrev sN (ρ m n : 𝔐.N) : 𝔐.N := dn 9 ρ m n 0 0

noncomputable def tbT (e : Bool) (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 1 then pd (N (q4 x)) else if hd x = L 2 then max (max (N (q4 x)) (N (q5 x))) (rk' e (q1 x)) else if hd x = L 0 ∨ hd x = L 6 ∨ hd x = L 7 ∨ hd x = L 8 then dh (q4 x) else 0
theorem tb_ex (e : Bool) : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = tbT e F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => tbT e (fun y => ent s y) x) (by unfold tbT; ddd [Fn.max, (fn_rk' _).app1, fn_dh.app1])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold tbT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
/-- **The bound of T**: the ranks of the cuts, less one for each node `sR` below them. -/
noncomputable def tb (e : Bool) (T : 𝔐.N) : 𝔐.N := (tb_ex e).choose T
theorem fn_tb (e : Bool) : Fn fun v : Fin 1 → 𝔐.N => tb e (v 0) := (tb_ex e).choose_spec.1
theorem tb_def {e : Bool} {x : 𝔐.N} (x0 : x ≠ 0) : tb e x = tbT e (tb e) x := (tb_ex e).choose_spec.2 x x0

/-- The nodes `sR`, `sK`, and those that B allows. -/
def GdT (e : Bool) (B D : 𝔐.N → Prop) (x : 𝔐.N) : Prop :=
  B x ∨ (x = sR (q4 x) ∧ D (q4 x)) ∨ (x = sK (q1 x) (q4 x) (q5 x) ∧ (sh (q1 x) = 0 ∨ e = false) ∧ D (q4 x) ∧ D (q5 x))
theorem gd_ex (e : Bool) {B : 𝔐.N → Prop} (hB : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => B (v 0)) (b0 : ¬ B 0) : ∃ R : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => R (v 0)) ∧ ∀ x, R x ↔ GdT e B R x := by
  obtain ⟨R, hR, h⟩ := rel_ex (𝔐 := 𝔐) (T := fun _ _ x s => GdT e B (fun y => ent s (pair 0 (pair 0 y)) = 1) x) (by unfold GdT; cases e <;> simp only [or_true, true_and, Bool.true_eq_false, or_false] <;> ddd [hB.ap1, fn_sh.app1])
  refine ⟨fun x => R 0 0 x, hR.ap3 (.const 0) (.const 0) (.var 0), fun x => ?_⟩
  obtain ⟨s, h, val⟩ := h 0 0 x
  beta_reduce; rw [h]
  by_cases x0 : x = 0
  · subst x0; simp [GdT, b0]
  unfold GdT; beta_reduce; rw [val _ _ zero_le (q4_lt x0), val _ _ zero_le (q5_lt x0)]
def BU (x : 𝔐.N) : Prop := (x = sL (q4 x) (q5 x) ∧ Der (q4 x)) ∨ (x = sI (q1 x) ∧ Cl 0 0 (q1 x) ∧ sh (q1 x) = 0) ∨ (x = sJ (q1 x) (q2 x) ∧ Cl 0 0 (q1 x) ∧ sh (q1 x) = 0 ∧ Cj (q1 x)) ∨
  ((x = sT (q4 x) (q5 x) (q1 x) ∨ x = sW (q4 x) (q5 x) (q1 x) ∨ x = sU (q4 x) (q5 x) (q1 x) (q2 x)) ∧ q4 x = dTi (q1 (q4 x)) (q2 (q4 x)) (q3 (q4 x)) (q4 (q4 x)) ∧ Der (q4 x)) ∨
  (x = sN (q1 x) (q2 x) (q3 x) ∧ ¬ Lam (q2 x) (q3 x))
theorem sig_BU : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => BU (v 0) := by unfold BU; ddd [sig_Lam.ap2, sig_der.ap1, (sig_w _).ap3, fn_sh.app1, sig_cj]
/-- Upper trees. -/
def GUp (T : 𝔐.N) : Prop := (gd_ex false (sig_BU) (by simp [BU])).choose T
theorem sig_GU : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => GUp (v 0) := (gd_ex false (sig_BU) (by simp [BU])).choose_spec.1
def BL (x : 𝔐.N) : Prop := x = sE (q4 x) ∧ GUp (q4 x) ∧ tb false (q4 x) = 0
theorem sig_BL : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => BL (v 0) := by unfold BL; ddd [sig_GU.ap1, (fn_tb _).app1]
def GLo (T : 𝔐.N) : Prop := (gd_ex true (sig_BL) (by simp [BL])).choose T
/-- **T is a closed tree**: an upper one (e = false), or a lower one (e = true). -/
def Gd (e : Bool) (T : 𝔐.N) : Prop := if e then GLo T else GUp T
theorem sig_gd (e : Bool) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Gd e (v 0) := by cases e <;> [exact sig_GU; exact (gd_ex true (sig_BL) (by simp [BL])).choose_spec.1]
theorem gu_iff {T : 𝔐.N} : Gd false T ↔ GdT false (BU) (Gd false) T := (gd_ex false (sig_BU) (by simp [BU])).choose_spec.2 T
theorem gl_iff {T : 𝔐.N} : Gd true T ↔ GdT true (BL) (Gd true) T := (gd_ex true (sig_BL) (by simp [BL])).choose_spec.2 T

/-- The formula that such a node has besides Γ. -/
noncomputable def Pf (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 6 then rep false (cst (q1 x)) 0 (ev (q5 x) (q1 (q4 x))) else if hd x = L 7 then HF (q5 x) (q1 (q4 x)) (q1 x) else OF (q5 x) (q1 (q4 x)) (q1 x) (q2 x)
theorem fn_Pf : Fn fun v : Fin 1 → 𝔐.N => Pf (v 0) := by unfold Pf; ddd [(fn_rep _).app3, fn_ev.app2, fn_HF.app3, fn_OF.app4]
def InT (D : 𝔐.N → 𝔐.N → Prop) (X x : 𝔐.N) : Prop :=
  (hd x = L 0 ∧ ¬ Fls X ∧ ∃ Y, Y < need (q4 x) ∧ Mem Y (need (q4 x)) ∧ X = ev (q5 x) Y) ∨ ((hd x = L 1 ∨ hd x = L 3) ∧ D X (q4 x)) ∨ (hd x = L 2 ∧ (D X (q4 x) ∧ ¬ X = q1 x ∨ D X (q5 x) ∧ ¬ X = ng (q1 x))) ∨
  (hd x = L 4 ∧ ¬ Fls X ∧ (X = q1 x ∨ X = ng (q1 x))) ∨ (hd x = L 5 ∧ ¬ Fls X ∧ (X = Sub (q1 x) (q2 x) ∨ X = ng (q1 x))) ∨
  ((hd x = L 6 ∨ hd x = L 7 ∨ hd x = L 8) ∧ ¬ Fls X ∧ ((∃ Y, Y < tl (need (q4 x)) ∧ Mem Y (tl (need (q4 x))) ∧ X = ev (q5 x) Y) ∨ X = Pf x)) ∨ (hd x = L 9 ∧ ¬ Fls X ∧ X = NL (q1 x) (q2 x) (q3 x))
set_option maxHeartbeats 1000000 in
theorem in_ex : ∃ R : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) ∧ ∀ X x, x ≠ 0 → (R X x ↔ InT R X x) := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun X _ x s => InT (fun X y => ent s (pair X (pair 0 y)) = 1) X x) (by unfold InT; ddd [sig_fls, sig_mem.ap2, fn_need.app1, fn_ev.app2, fn_ng.app1, fn_Sub.app2, fn_Pf.app1, fn_NL.app3])
  refine ⟨fun X x => R X 0 x, hR.ap3 (.var 0) (.const 0) (.var 1), fun X x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e X 0 x
  beta_reduce; rw [h]
  unfold InT; beta_reduce; rw [val _ _ zero_le (q4_lt x0), val _ _ zero_le (q5_lt x0)]
/-- **X is in the end sequent of T.** -/
def In (T X : 𝔐.N) : Prop := in_ex.choose X T
theorem sig_in : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => In (v 0) (v 1) := in_ex.choose_spec.1.ap2 (.var 1) (.var 0)
theorem in_iff {T X : 𝔐.N} (x0 : T ≠ 0) : In T X ↔ InT (fun X T => In T X) X T := in_ex.choose_spec.2 X T x0

noncomputable def tOT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 then dO (q4 x) else if hd x = L 1 then vw (N (q4 x)) else if hd x = L 2 then vs (N (q4 x)) (N (q5 x)) else if hd x = L 3 then ve (N (q4 x)) else if hd x = L 4 then vk (f3 (q1 x))
  else if hd x = L 6 then tT (dO (q4 (q4 x))) (q1 x) else if hd x = L 7 then tW (dO (q4 (q4 x))) (q1 x) else if hd x = L 8 then tU (dO (q4 (q4 x))) (q1 x) (q2 x) else if hd x = L 9 then GG else vk (f2 (q1 x))
attribute [local irreducible] vw ve vk vs f2 f3 in
theorem tO_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = tOT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => tOT (fun y => ent s y) x) (by unfold tOT; ddd [fn_vs.app2, fn_vw.app1, fn_ve.app1, fn_vk.app1, fn_f2.app1, fn_f3.app1, fn_dO.app1, fn_tT.app2, fn_tW.app2, fn_tU.app3])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold tOT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
/-- **The notation of the tree T.** -/
noncomputable def tO (T : 𝔐.N) : 𝔐.N := tO_ex.choose T
theorem fn_tO : Fn fun v : Fin 1 → 𝔐.N => tO (v 0) := tO_ex.choose_spec.1
theorem tO_def {x : 𝔐.N} (x0 : x ≠ 0) : tO x = tOT tO x := tO_ex.choose_spec.2 x x0
section
variable {e : Bool} {d ρ T U C X m A a t N n : 𝔐.N}
@[simp] theorem gd_L : Gd false (sL d ρ) ↔ Der d := by rw [gu_iff]; simp [GdT, BU]
@[simp] theorem gd_I : Gd false (sI C) ↔ Cl 0 0 C ∧ sh C = 0 := by rw [gu_iff]; simp [GdT, BU]
@[simp] theorem gd_J : Gd false (sJ C m) ↔ Cl 0 0 C ∧ sh C = 0 ∧ Cj C := by rw [gu_iff]; simp [GdT, BU]
@[simp] theorem gd_T : Gd false (sT (dTi A a t d) ρ n) ↔ Der (dTi A a t d) := by rw [gu_iff]; simp [GdT, BU]
@[simp] theorem gd_W : Gd false (sW (dTi A a t d) ρ n) ↔ Der (dTi A a t d) := by rw [gu_iff]; simp [GdT, BU]
@[simp] theorem gd_U : Gd false (sU (dTi A a t d) ρ n m) ↔ Der (dTi A a t d) := by rw [gu_iff]; simp [GdT, BU]
@[simp] theorem gd_N : Gd false (sN ρ m n) ↔ ¬ Lam m n := by rw [gu_iff]; simp [GdT, BU]
/-- **`sE` takes an upper tree with bound 0.** -/
@[simp] theorem gd_E : Gd true (sE T) ↔ Gd false T ∧ tb false T = 0 := by rw [gl_iff]; simp only [GdT, BL, dn_inj, q4_dn, q5_dn, q1_dn]; norm_num; exact fun _ => Iff.rfl
@[simp] theorem gd_R : Gd e (sR T) ↔ Gd e T := by cases e <;> [rw [gu_iff]; rw [gl_iff]] <;> simp [GdT, BU, BL]
/-- A cut; in a lower tree only on a formula without quantifiers over sets. -/
@[simp] theorem gd_K : Gd e (sK C T U) ↔ (sh C = 0 ∨ e = false) ∧ Gd e T ∧ Gd e U := by cases e <;> [rw [gu_iff]; rw [gl_iff]] <;> simp [GdT, BU, BL]
theorem gu_cases (h : Gd false T) : (∃ d ρ, T = sL d ρ) ∨ (∃ C, T = sI C) ∨ (∃ C m, T = sJ C m) ∨ (∃ U, T = sR U) ∨ (∃ C U U', T = sK C U U') ∨
    (∃ A a t d ρ n, Der (dTi A a t d) ∧ (T = sT (dTi A a t d) ρ n ∨ T = sW (dTi A a t d) ρ n ∨ ∃ m, T = sU (dTi A a t d) ρ n m)) ∨ ∃ ρ m n, T = sN ρ m n ∧ ¬ Lam m n := by
  rcases gu_iff.mp h with (h | h | h | ⟨c, e, a⟩ | h) | h | h
  · exact .inl ⟨_, _, h.1⟩
  · exact .inr (.inl ⟨_, h.1⟩)
  · exact .inr (.inr (.inl ⟨_, _, h.1⟩))
  · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨q1 (q4 T), q2 (q4 T), q3 (q4 T), q4 (q4 T), q5 T, q1 T, e ▸ a, ?_⟩)))))
    rw [← e]; exact c.imp id fun c => c.imp id fun c => ⟨_, c⟩
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, h⟩)))))
  · exact .inr (.inr (.inr (.inl ⟨_, h.1⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩))))
theorem gl_cases (h : Gd true T) : (∃ U, T = sE U) ∨ (∃ U, T = sR U) ∨ ∃ C U U', T = sK C U U' := by
  rcases gl_iff.mp h with h | h | h
  exacts [.inl ⟨_, h.1⟩, .inr (.inl ⟨_, h.1⟩), .inr (.inr ⟨_, _, _, h.1⟩)]
theorem in_L : In (sL d ρ) X ↔ ¬ Fls X ∧ ∃ Y, Mem Y (need d) ∧ X = ev ρ Y := by
  rw [in_iff (dn_ne _ _ _ _ _ _)]; simp only [InT, hd_dn, L_inj, q4_dn, q5_dn]; norm_num
  exact fun _ => ⟨fun ⟨Y, _, h⟩ => ⟨Y, h⟩, fun ⟨Y, h⟩ => ⟨Y, mem_lt h.1, h⟩⟩
theorem in_R : In (sR T) X ↔ In T X := by rw [in_iff (dn_ne _ _ _ _ _ _)]; simp [InT]
theorem in_E : In (sE T) X ↔ In T X := by rw [in_iff (dn_ne _ _ _ _ _ _)]; simp [InT]
theorem in_K : In (sK C T U) X ↔ In T X ∧ X ≠ C ∨ In U X ∧ X ≠ ng C := by rw [in_iff (dn_ne _ _ _ _ _ _)]; simp [InT]
theorem in_I : In (sI C) X ↔ ¬ Fls X ∧ (X = C ∨ X = ng C) := by rw [in_iff (dn_ne _ _ _ _ _ _)]; simp [InT]
theorem in_J : In (sJ C m) X ↔ ¬ Fls X ∧ (X = Sub C m ∨ X = ng C) := by rw [in_iff (dn_ne _ _ _ _ _ _)]; simp [InT]
theorem mem_tt {X : 𝔐.N} : Mem X (tl (need (dTi A a t d))) ↔ Mem X (need d) ∧ X ≠ ng (hyp A (fv a)) ∧ X ≠ ins false (fv a) 0 A := by
  rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp [and_assoc, and_comm (a := X ≠ ins false (fv a) 0 A), -ne_eq]
/-- **The end sequents of the three nodes.** -/
theorem in_T : In (sT (dTi A a t d) ρ n) X ↔ ¬ Fls X ∧ ((∃ Y, Mem Y (tl (need (dTi A a t d))) ∧ X = ev ρ Y) ∨ X = rep false (cst n) 0 (ev ρ A)) := by
  rw [in_iff (dn_ne _ _ _ _ _ _)]; simp only [InT, Pf, hd_dn, L_inj, q1_dn, q2_dn, q4_dn, q5_dn]; norm_num
  exact fun _ => or_congr ⟨fun ⟨Y, _, h⟩ => ⟨Y, h⟩, fun ⟨Y, h⟩ => ⟨Y, mem_lt h.1, h⟩⟩ Iff.rfl
theorem in_W : In (sW (dTi A a t d) ρ n) X ↔ ¬ Fls X ∧ ((∃ Y, Mem Y (tl (need (dTi A a t d))) ∧ X = ev ρ Y) ∨ X = HF ρ A n) := by
  rw [in_iff (dn_ne _ _ _ _ _ _)]; simp only [InT, Pf, hd_dn, L_inj, q1_dn, q2_dn, q4_dn, q5_dn]; norm_num
  exact fun _ => or_congr ⟨fun ⟨Y, _, h⟩ => ⟨Y, h⟩, fun ⟨Y, h⟩ => ⟨Y, mem_lt h.1, h⟩⟩ Iff.rfl
theorem in_U : In (sU (dTi A a t d) ρ n m) X ↔ ¬ Fls X ∧ ((∃ Y, Mem Y (tl (need (dTi A a t d))) ∧ X = ev ρ Y) ∨ X = OF ρ A n m) := by
  rw [in_iff (dn_ne _ _ _ _ _ _)]; simp only [InT, Pf, hd_dn, L_inj, q1_dn, q2_dn, q4_dn, q5_dn]; norm_num
  exact fun _ => or_congr ⟨fun ⟨Y, _, h⟩ => ⟨Y, h⟩, fun ⟨Y, h⟩ => ⟨Y, mem_lt h.1, h⟩⟩ Iff.rfl
theorem in_N : In (sN ρ m n) X ↔ ¬ Fls X ∧ X = NL ρ m n := by rw [in_iff (dn_ne _ _ _ _ _ _)]; simp [InT]
@[simp] theorem tO_T : tO (sT (dTi A a t d) ρ n) = tT (dO d) n := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tO_W : tO (sW (dTi A a t d) ρ n) = tW (dO d) n := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tO_U : tO (sU (dTi A a t d) ρ n m) = tU (dO d) n m := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tO_N : tO (sN ρ m n) = GG := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tb_N : tb e (sN ρ m n) = 0 := by rw [tb_def (dn_ne _ _ _ _ _ _), tbT]; simp
@[simp] theorem tb_T : tb e (sT d ρ n) = dh d := by rw [tb_def (dn_ne _ _ _ _ _ _), tbT]; simp
@[simp] theorem tb_W : tb e (sW d ρ n) = dh d := by rw [tb_def (dn_ne _ _ _ _ _ _), tbT]; simp
@[simp] theorem tb_U : tb e (sU d ρ n m) = dh d := by rw [tb_def (dn_ne _ _ _ _ _ _), tbT]; simp
@[simp] theorem tO_L : tO (sL d ρ) = dO d := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tO_R : tO (sR T) = vw (tO T) := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tO_K : tO (sK C T U) = vs (tO T) (tO U) := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tO_E : tO (sE T) = ve (tO T) := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tO_I : tO (sI C) = vk (f3 C) := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tO_J : tO (sJ C m) = vk (f2 C) := by rw [tO_def (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tb_L : tb e (sL d ρ) = dh d := by rw [tb_def (dn_ne _ _ _ _ _ _), tbT]; simp
@[simp] theorem tb_R : tb e (sR T) = pd (tb e T) := by rw [tb_def (dn_ne _ _ _ _ _ _), tbT]; simp
@[simp] theorem tb_K : tb e (sK C T U) = max (max (tb e T) (tb e U)) (rk' e C) := by rw [tb_def (dn_ne _ _ _ _ _ _), tbT]; simp
@[simp] theorem tb_E : tb e (sE T) = 0 := by rw [tb_def (dn_ne _ _ _ _ _ _), tbT]; simp
@[simp] theorem tb_I : tb e (sI C) = 0 := by rw [tb_def (dn_ne _ _ _ _ _ _), tbT]; simp
@[simp] theorem tb_J : tb e (sJ C m) = 0 := by rw [tb_def (dn_ne _ _ _ _ _ _), tbT]; simp
theorem lt_R (T : 𝔐.N) : T < sR T := by simpa using q4_lt (dn_ne 1 0 0 0 T 0)
theorem lt_E (T : 𝔐.N) : T < sE T := by simpa using q4_lt (dn_ne 3 0 0 0 T 0)
theorem lt_K (C T U : 𝔐.N) : T < sK C T U ∧ U < sK C T U := ⟨by simpa using q4_lt (dn_ne 2 C 0 0 T U), by simpa using q5_lt (dn_ne 2 C 0 0 T U)⟩

/-- **Induction on trees**, for both sorts, with two parameters. -/
theorem tree_ind3 {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) (l : e = false → ∀ d ρ, Der d → ∀ x y, R (sL d ρ) x y) (i : e = false → ∀ C, Cl 0 0 C → sh C = 0 → ∀ x y, R (sI C) x y)
    (j : e = false → ∀ C m, Cl 0 0 C → sh C = 0 → Cj C → ∀ x y, R (sJ C m) x y)
    (w : e = false → ∀ A a t d ρ n, Der (dTi A a t d) → ∀ x y, R (sT (dTi A a t d) ρ n) x y ∧ R (sW (dTi A a t d) ρ n) x y ∧ ∀ m, R (sU (dTi A a t d) ρ n m) x y)
    (nn : e = false → ∀ ρ m n, ¬ Lam m n → ∀ x y, R (sN ρ m n) x y)
    (E : e = true → ∀ U, Gd false U → tb false U = 0 → ∀ x y, R (sE U) x y) (r : ∀ U, Gd e U → (∀ x y, R U x y) → ∀ x y, R (sR U) x y)
    (k : ∀ C U U', (sh C = 0 ∨ e = false) → Gd e U → Gd e U' → (∀ x y, R U x y) → (∀ x y, R U' x y) → ∀ x y, R (sK C U U') x y) : ∀ T, Gd e T → ∀ x y, R T x y := by
  have q := strong3 (R := fun T x y => Gd e T → R T x y) (by gdd [(sig_gd _).ap1, h.ap3]) fun T ih x y h => ?_
  · exact fun T h x y => q T x y h
  have r' {U : 𝔐.N} (e' : T = sR U) : R T x y := by subst e'; exact r U (gd_R.mp h) (fun x y => ih U (lt_R U) x y (gd_R.mp h)) x y
  have k' {C U U' : 𝔐.N} (e' : T = sK C U U') : R T x y := by
    subst e'; obtain ⟨c, a, b⟩ := gd_K.mp h; exact k C U U' c a b (fun x y => ih U (lt_K C U U').1 x y a) (fun x y => ih U' (lt_K C U U').2 x y b) x y
  cases e
  · rcases gu_cases h with ⟨d, ρ, rfl⟩ | ⟨C, rfl⟩ | ⟨C, m, rfl⟩ | ⟨U, e'⟩ | ⟨C, U, U', e'⟩ | ⟨A, a, t, d, ρ, n, c, e'⟩ | ⟨ρ, m, n, rfl, c⟩
    · exact l rfl d ρ (gd_L.mp h) x y
    · obtain ⟨a, b⟩ := gd_I.mp h; exact i rfl C a b x y
    · obtain ⟨a, b, c⟩ := gd_J.mp h; exact j rfl C m a b c x y
    · exact r' e'
    · exact k' e'
    · obtain ⟨q1, q2, q3⟩ := w rfl A a t d ρ n c x y
      rcases e' with rfl | rfl | ⟨m, rfl⟩; exacts [q1, q2, q3 m]
    · exact nn rfl ρ m n c x y
  · rcases gl_cases h with ⟨U, rfl⟩ | ⟨U, e'⟩ | ⟨C, U, U', e'⟩
    · obtain ⟨a, b⟩ := gd_E.mp h; exact E rfl U a b x y
    · exact r' e'
    · exact k' e'
/-- Induction on trees. -/
theorem tree_ind {R : 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => R (v 0)) (l : e = false → ∀ d ρ, Der d → R (sL d ρ)) (i : e = false → ∀ C, Cl 0 0 C → sh C = 0 → R (sI C)) (j : e = false → ∀ C m, Cl 0 0 C → sh C = 0 → Cj C → R (sJ C m))
    (w : e = false → ∀ A a t d ρ n, Der (dTi A a t d) → R (sT (dTi A a t d) ρ n) ∧ R (sW (dTi A a t d) ρ n) ∧ ∀ m, R (sU (dTi A a t d) ρ n m)) (nn : e = false → ∀ ρ m n, ¬ Lam m n → R (sN ρ m n))
    (E : e = true → ∀ U, Gd false U → tb false U = 0 → R (sE U)) (r : ∀ U, Gd e U → R U → R (sR U)) (k : ∀ C U U', (sh C = 0 ∨ e = false) → Gd e U → Gd e U' → R U → R U' → R (sK C U U')) (T : 𝔐.N) (hT : Gd e T) : R T :=
  tree_ind3 (R := fun T _ _ => R T) (h.ap1 (.var 0)) (fun a b c d _ _ => l a b c d) (fun a b c d _ _ => i a b c d) (fun a b c d f g _ _ => j a b c d f g) (fun a b c d f g h i _ _ => w a b c d f g h i) (fun a b c d f _ _ => nn a b c d f) (fun a b c d _ _ => E a b c d) (fun a b c _ _ => r a b (c 0 0)) (fun a b c d f g h h' _ _ => k a b c d f g (h 0 0) (h' 0 0)) T hT 0 0
theorem pos_K {a b : 𝔐.N} (h : Vn a ∧ vLt 0 a) (k : Vn b ∧ vLt 0 b) : Vn (vs a b) ∧ vLt 0 (vs a b) := ⟨vn_vs h.1 k.1, vLt_le h.2 (le_vs h.1 k.1)⟩
theorem vk_pos {n : 𝔐.N} (h : 0 < n) : Vn (vk n) ∧ vLt 0 (vk n) := ⟨(vn_vk n).1, by have := vk_lt h; rwa [vk_zero] at this⟩
/-- **The notation of a tree is a normal form, and not 0.** -/
theorem vn_tO : ∀ T : 𝔐.N, Gd e T → Vn (tO T) ∧ vLt 0 (tO T) := by
  have K {e : Bool} (E : e = true → ∀ U : 𝔐.N, Gd false U → tb false U = 0 → Vn (tO (sE U)) ∧ vLt 0 (tO (sE U))) : ∀ T : 𝔐.N, Gd e T → Vn (tO T) ∧ vLt 0 (tO T) := by
    refine tree_ind (R := fun T => Vn (tO T) ∧ vLt 0 (tO T)) (by gdd [sig_vn.ap1, fn_tO.app1, sig_vLt.ap2]) ?_ ?_ ?_ ?_ ?_ E ?_ ?_
    · intro _ d ρ h; rw [tO_L]; exact vn_dO d h
    · intro _ C _ _; rw [tO_I]; exact vk_pos (zero_le.trans_lt (lt_succ_self _))
    · intro _ C m _ s c; rw [tO_J]; exact vk_pos ((fr_pos (.inl c) s).trans_le le_self_add)
    · intro _ A a t d ρ n h
      have o := (vn_dO d (der_ti.mp h).2.2.1).1
      rw [tO_T, tO_W]; exact ⟨vn_tT o n, vn_tW o n, fun m => by rw [tO_U]; exact vn_tU o n m⟩
    · intro _ ρ m n _; rw [tO_N]; exact ⟨vn_GG, pos_GG⟩
    · intro U _ i; rw [tO_R]; exact ⟨vn_vw i.1, pos_vw _⟩
    · intro C U U' _ _ _ i k; rw [tO_K]; exact pos_K i k
  refine K fun _ U h _ => ?_
  rw [tO_E]; exact ⟨vn_ve (K (e := false) (fun h => by cases h) U h).1, pos_ve _⟩
/-- **No false closed literal is in the end sequent of a tree.** -/
theorem in_nfls {T X : 𝔐.N} : Gd e T → In T X → ¬ Fls X := by
  have K {e : Bool} (E : e = true → ∀ U : 𝔐.N, Gd false U → tb false U = 0 → In (sE U) X → ¬ Fls X) : ∀ T : 𝔐.N, Gd e T → In T X → ¬ Fls X := by
    refine tree_ind (R := fun T => In T X → ¬ Fls X) (by gdd [sig_in.ap2, sig_fls]) ?_ ?_ ?_ ?_ ?_ E ?_ ?_
    · intro _ d ρ _ k; exact (in_L.mp k).1
    · intro _ C _ _ k; exact (in_I.mp k).1
    · intro _ C m _ _ _ k; exact (in_J.mp k).1
    · intro _ A a t d ρ n _; exact ⟨fun k => (in_T.mp k).1, fun k => (in_W.mp k).1, fun m k => (in_U.mp k).1⟩
    · intro _ ρ m n _ k; exact (in_N.mp k).1
    · intro U _ i k; exact i (in_R.mp k)
    · intro C U U' _ _ _ i i' k; exact (in_K.mp k).elim (fun k => i k.1) fun k => i' k.1
  exact K (fun _ U h _ k => K (e := false) (fun h => by cases h) U h (in_E.mp k)) T
end
end LogicUnity.CrossRepo.WeakBase.Gts.SepF
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.vn_tO
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.in_nfls
