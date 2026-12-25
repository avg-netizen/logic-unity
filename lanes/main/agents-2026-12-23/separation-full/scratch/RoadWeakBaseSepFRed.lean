import RoadWeakBaseSepFFal
import LogicUnity.CrossRepo.RoadWeakBaseGtsRed

/-!
# WEAK BASE, the system S with transfinite induction along all canonical codes: the reduction, in every model of RCA₀

`RoadWeakBaseGtsRed` for the system of `RoadWeakBaseSepFDrv`, with the same names, in the namespace `Gts.SepF`.
* **`step_ti`**: the step at the three nodes for transfinite induction. `sT d ρ n` (Γ, A(n)) is the cut of `sW d ρ n` and of the premise with n for its variable; `sW d ρ n` (Γ, ∀y(Λ(y,n) → A(y))) has the premises `sU d ρ n m`;
  `sU d ρ n m` (Γ, Λ(m,n) → A(m)) has the premise `sT d ρ m` if Λ(m,n), and otherwise `sN ρ m n`. **`step_N`**: the premises of `sN ρ m n` (¬Λ(m,n)) are the trees `fq` of `RoadWeakBaseSepFFal`.
* `step_L`: at a leaf `dTi A a t e` the next tree is `sT d ρ v` for the value v of t.
* **`step`**, **`step_empty`**: as there; the heights are sums in M.
* **`con_of_mo`: if no sequence in M descends, then there is no d with `Der d` and `need d = 0`.** The hypothesis is the statement of `Uni.tru_moSent`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gts.SepF
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{0}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [local irreducible] Lam HF OF NL fq

/-! ### A true literal of an axiom -/

section
variable {j s t u v ρ : 𝔐.N}
/-- **Each closed axiom has a true literal**, in every model of RCA₀. -/
theorem ax_true (h : Der (dAx j s t u v)) : ∃ Y, Mem Y (axl j s t u v) ∧ Tru (ev ρ Y) := by
  obtain ⟨hj, hs, ht, hu, hv⟩ := der_ax.mp h
  obtain ⟨a, ha⟩ := ev_tm (ρ := ρ) hs
  obtain ⟨b, hb⟩ := ev_tm (ρ := ρ) ht
  obtain ⟨c, hc⟩ := ev_tm (ρ := ρ) hu
  obtain ⟨d, hd⟩ := ev_tm (ρ := ρ) hv
  have hS {t v : 𝔐.N} (h : ev ρ t = cst v) := ev_Sc h
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [axl, L_inj] <;> norm_num
  · simp only [ha, hb, tru_Eq, tru_Ne]; exact em _
  · simp only [ha, tru_Eq]
  · simp only [ha, hb, hc, tru_Eq, tru_Ne]
    by_cases e : a = b
    · by_cases f : a = c
      · exact .inr (.inr (e.symm.trans f))
      · exact .inr (.inl f)
    · exact .inl e
  · simp only [ha, hb, ev_Sc ha, ev_Sc hb, tru_Eq, tru_Ne]
    by_cases e : a = b; exacts [.inr (by rw [e]), .inl e]
  · simp only [ha, hb, hc, hd, ev_Ad ha hc, ev_Ad hb hd, tru_Eq, tru_Ne]
    by_cases e : a = b
    · by_cases f : c = d
      · exact .inr (.inr (by rw [e, f]))
      · exact .inr (.inl f)
    · exact .inl e
  · simp only [ha, hb, hc, hd, ev_Mu ha hc, ev_Mu hb hd, tru_Eq, tru_Ne]
    by_cases e : a = b
    · by_cases f : c = d
      · exact .inr (.inr (by rw [e, f]))
      · exact .inr (.inl f)
    · exact .inl e
  · rw [ev_Sc ha, tru_Ne]; exact succ_ne_zero _
  · rw [ev_Sc ha, ev_Sc hb, ha, hb, tru_Ne, tru_Eq]
    by_cases e : a = b; exacts [.inr e, .inl fun f => e (succ_inj _ _ f)]
  · rw [ev_Ad hb (ev_cst ρ 0), hb, tru_Eq, _root_.add_zero]
  · rw [ev_Ad hb (ev_Sc hc), ev_Sc (ev_Ad hb hc), tru_Eq, add_assoc]
  · rw [ev_Mu hb (ev_cst ρ 0), tru_Eq, MulZeroClass.mul_zero]
  · rw [ev_Mu hb (ev_Sc hc), ev_Ad (ev_Mu hb hc) hb, tru_Eq, mul_add, mul_one]
end

/-! ### The last rule -/

open Classical in
/-- The last rule at a leaf. -/
noncomputable def hdL (d ρ : 𝔐.N) : 𝔐.N :=
  if hd d = L 0 then Gtz.tri (L 0) (ftl ρ (need d)) 0 else if hd d = L 1 then Gtz.tri (L 2) (ev ρ (Or' (q2 d) (q3 d))) (q1 d) else if hd d = L 2 then Gtz.tri (L 1) (ev ρ (An (q1 d) (q2 d))) 0
  else if hd d = L 3 then Gtz.tri (L 2) (ev ρ (Ex' (q1 d))) (p1 (ev ρ (q2 d))) else if hd d = L 4 then Gtz.tri (L 1) (ev ρ (Al (q1 d))) 0
  else if hd d = L 7 then (if Tru (ev ρ (Ne' (q1 d) (q2 d))) then Gtz.tri (L 0) (ev ρ (Ne' (q1 d) (q2 d))) 0 else Gtz.tri (L 3) 0 0)
  else if hd d = L 8 then Gtz.tri (L 1) (ev ρ (El (q2 d) (Cm (q1 d)))) 0 else if hd d = L 9 then Gtz.tri (L 2) (ev ρ (Nl (q2 d) (Cm (q1 d)))) 0
  else if hd d = L 10 then Gtz.tri (L 2) (ev ρ (Es (q1 d))) (ev ρ (q2 d)) else if hd d = L 11 then Gtz.tri (L 1) (ev ρ (As (q1 d))) 0 else Gtz.tri (L 3) 0 0
open Classical in
theorem fn_hdL : Fn fun v : Fin 2 → 𝔐.N => hdL (v 0) (v 1) := by unfold hdL Gtz.tri; ddd [fn_ftl.app2, fn_need.app1, fn_ev.app2, sig_tru]
open Classical in
noncomputable def hdrT (H : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N :=
  if hd x = L 0 then hdL (q4 x) (q5 x) else if hd x = L 1 ∨ hd x = L 3 then (if fst (H (q4 x)) = L 4 then Gtz.tri (L 3) 0 0 else H (q4 x))
  else if hd x = L 4 then hdI (q1 x) else if hd x = L 5 then Gtz.tri (L 2) (ng (q1 x)) (q2 x)
  else if hd x = L 6 then Gtz.tri (L 3) 0 0 else if hd x = L 7 then Gtz.tri (L 1) (HF (q5 x) (q1 (q4 x)) (q1 x)) 0 else if hd x = L 8 then Gtz.tri (L 2) (OF (q5 x) (q1 (q4 x)) (q1 x) (q2 x)) (if Lam (q2 x) (q1 x) then 1 else 0)
  else if hd x = L 9 then Gtz.tri (L 1) (NL (q1 x) (q2 x) (q3 x)) 0
  else if Hit (H (q4 x)) (q1 x) then (if fst (H (q4 x)) = L 0 then Gtz.tri (L 3) 0 0 else if Hit (H (q5 x)) (ng (q1 x)) then
    Gtz.tri (L 4) (Sub (q1 x) (if fst (H (q4 x)) = L 2 then snd (snd (H (q4 x))) else snd (snd (H (q5 x))))) 0 else H (q5 x)) else H (q4 x)
open Classical in
theorem hdr_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = hdrT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => hdrT (fun y => ent s y) x) (by unfold hdrT Gtz.tri; ddd [fn_HF.app3, fn_OF.app4, fn_NL.app3, sig_Lam.ap2, sig_hit, fn_Sub.app2, fn_hdL.app2, fn_hdI.app1, fn_ng.app1])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold hdrT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
/-- The last rule of T: kind, formula, witness. -/
noncomputable def hdr (T : 𝔐.N) : 𝔐.N := hdr_ex.choose T
theorem fn_hdr : Fn fun v : Fin 1 → 𝔐.N => hdr (v 0) := hdr_ex.choose_spec.1
/-- **The kind of the last rule**; its formula; its witness. -/
noncomputable def kd (T : 𝔐.N) : 𝔐.N := fst (hdr T)
noncomputable def pr (T : 𝔐.N) : 𝔐.N := fst (snd (hdr T))
noncomputable def wt (T : 𝔐.N) : 𝔐.N := snd (snd (hdr T))
theorem fn_kd : Fn fun v : Fin 1 → 𝔐.N => kd (v 0) := (fn_hdr.app1 (.var 0)).fst
theorem fn_pr : Fn fun v : Fin 1 → 𝔐.N => pr (v 0) := (fn_hdr.app1 (.var 0)).snd.fst
theorem fn_wt : Fn fun v : Fin 1 → 𝔐.N => wt (v 0) := (fn_hdr.app1 (.var 0)).snd.snd
open Classical in
/-- The witness for a cut with both formulas principal. -/
noncomputable def wit (T U : 𝔐.N) : 𝔐.N := if kd T = L 2 then wt T else wt U
theorem fn_wit : Fn fun v : Fin 2 → 𝔐.N => wit (v 0) (v 1) := by unfold wit; gdd [fn_kd.app1, fn_wt.app1]
section
variable {d ρ T U C : 𝔐.N}
theorem hdr_L : hdr (sL d ρ) = hdL d ρ := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp
open Classical in
theorem hdr_R : hdr (sR T) = if kd T = L 4 then Gtz.tri (L 3) 0 0 else hdr T := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [kd, hdr]
open Classical in
theorem hdr_E : hdr (sE T) = if kd T = L 4 then Gtz.tri (L 3) 0 0 else hdr T := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [kd, hdr]
theorem hdr_I : hdr (sI C) = hdI C := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp
theorem hdr_J (m : 𝔐.N) : hdr (sJ C m) = Gtz.tri (L 2) (ng C) m := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp
theorem hdr_T (n : 𝔐.N) : hdr (sT d ρ n) = Gtz.tri (L 3) 0 0 := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp
theorem hdr_W (n : 𝔐.N) : hdr (sW d ρ n) = Gtz.tri (L 1) (HF ρ (q1 d) n) 0 := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp
open Classical in
theorem hdr_U (n m : 𝔐.N) : hdr (sU d ρ n m) = Gtz.tri (L 2) (OF ρ (q1 d) n m) (if Lam m n then 1 else 0) := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp
theorem hdr_N (m n : 𝔐.N) : hdr (sN ρ m n) = Gtz.tri (L 1) (NL ρ m n) 0 := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp
open Classical in
theorem hdr_K : hdr (sK C T U) = if Hit (hdr T) C then (if kd T = L 0 then Gtz.tri (L 3) 0 0 else if Hit (hdr U) (ng C) then Gtz.tri (L 4) (Sub C (wit T U)) 0 else hdr U) else hdr T := by
  rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp only [hd_dn, L_inj, q1_dn, q4_dn, q5_dn]; norm_num; rfl
theorem hdr_tri {k P w : 𝔐.N} (h : hdr T = Gtz.tri k P w) : kd T = k ∧ pr T = P ∧ wt T = w := by simp [kd, pr, wt, h, Gtz.tri]
theorem hdr_same (h : hdr T = hdr U) : kd T = kd U ∧ pr T = pr U ∧ wt T = wt U := by simp [kd, pr, wt, h]
end

/-! ### The premises -/

open Classical in
theorem chn_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ p n, F p n = if n = 0 then sL (q4 (fst p)) (snd p) else
    sK (rep false (cst (pd n)) 0 (ev (snd p) (q1 (fst p)))) (F p (pd n)) (sL (q5 (fst p)) (upd (snd p) (fv (q2 (fst p))) (pd n))) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun p n s => if n = 0 then sL (q4 (fst p)) (snd p) else
    sK (rep false (cst (pd n)) 0 (ev (snd p) (q1 (fst p)))) (ent s (pair p (pd n))) (sL (q5 (fst p)) (upd (snd p) (fv (q2 (fst p))) (pd n)))) (by unfold upd; ddd [(fn_rep _).app3, fn_ev.app2])
  refine ⟨F, hF, fun p n => ?_⟩
  obtain ⟨s, h, val⟩ := e p n
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) p)]
/-- **The n cuts from A(0) to A(n)**, for the induction d. -/
noncomputable def chn (d ρ n : 𝔐.N) : 𝔐.N := chn_ex.choose (pair d ρ) n
theorem fn_chn : Fn fun v : Fin 3 → 𝔐.N => chn (v 0) (v 1) (v 2) := Fn.app2 (F := chn_ex.choose) chn_ex.choose_spec.1 (by rdd) (.var 2)
theorem chn_zero (d ρ : 𝔐.N) : chn d ρ 0 = sL (q4 d) ρ := by rw [chn, chn_ex.choose_spec.2, if_pos rfl, fst_pair, snd_pair]
theorem chn_succ (d ρ n : 𝔐.N) : chn d ρ (n + 1) = sK (rep false (cst n) 0 (ev ρ (q1 d))) (chn d ρ n) (sL (q5 d) (upd ρ (fv (q2 d)) n)) := by
  rw [chn, chn_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ, fst_pair, snd_pair]; rfl
theorem rn_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ (∀ T, F T 0 = T) ∧ ∀ T n, F T (n + 1) = sR (F T n) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun T n s => if n = 0 then T else sR (ent s (pair T (pd n)))) (by ddd)
  refine ⟨F, hF, fun T => ?_, fun T n => ?_⟩
  · obtain ⟨s, h, -⟩ := e T 0; rw [h, if_pos rfl]
  · obtain ⟨s, h, val⟩ := e T (n + 1); rw [h, if_neg (succ_ne_zero _), pd_succ, val _ _ (add_lt_add_right (lt_succ_self n) T)]
/-- **The node `sR` taken n times.** -/
noncomputable def Rn (T n : 𝔐.N) : 𝔐.N := rn_ex.choose T n
theorem fn_Rn : Fn fun v : Fin 2 → 𝔐.N => Rn (v 0) (v 1) := rn_ex.choose_spec.1
theorem rn_zero (T : 𝔐.N) : Rn T 0 = T := rn_ex.choose_spec.2.1 T
theorem rn_succ (T n : 𝔐.N) : Rn T (n + 1) = sR (Rn T n) := rn_ex.choose_spec.2.2 T n
open Classical in
/-- The premise number m at a leaf. -/
noncomputable def chL (m d ρ : 𝔐.N) : 𝔐.N :=
  if hd d = L 2 then (if m = 0 then sL (q4 d) ρ else sL (q5 d) ρ) else if hd d = L 4 then sL (q4 d) (upd ρ (fv (q2 d)) m) else if hd d = L 5 then chn d ρ (p1 (ev ρ (q3 d)))
  else if hd d = L 6 then sK (ev ρ (q1 d)) (sL (q4 d) ρ) (sL (q5 d) ρ) else if hd d = L 7 then sI (ev ρ (El (q2 d) (q3 d))) else if hd d = L 11 then sL (q4 d) (upd ρ (fX (q2 d)) m) else if hd d = L 12 then sT d ρ (p1 (ev ρ (q3 d))) else sL (q4 d) ρ
theorem fn_chL : Fn fun v : Fin 3 → 𝔐.N => chL (v 0) (v 1) (v 2) := by unfold chL upd; ddd [fn_ev.app2, fn_chn.app3]
open Classical in
noncomputable def chT (H : 𝔐.N → 𝔐.N → 𝔐.N) (m x : 𝔐.N) : 𝔐.N :=
  if hd x = L 0 then chL m (q4 x) (q5 x) else if hd x = L 1 then (if kd (q4 x) = L 4 then sK (pr (q4 x)) (sR (H 0 (q4 x))) (sR (H 1 (q4 x))) else sR (H m (q4 x)))
  else if hd x = L 3 then (if kd (q4 x) = L 4 then Rn (sK (pr (q4 x)) (sE (H 0 (q4 x))) (sE (H 1 (q4 x)))) (fr (pr (q4 x))) else sE (H m (q4 x)))
  else if hd x = L 4 then sJ (if Cj (q1 x) then q1 x else ng (q1 x)) m else if hd x = L 5 then sI (Sub (q1 x) (q2 x))
  else if hd x = L 6 then sK (HF (q5 x) (q1 (q4 x)) (q1 x)) (sW (q4 x) (q5 x) (q1 x)) (sL (q4 (q4 x)) (upd (q5 x) (fv (q2 (q4 x))) (q1 x))) else if hd x = L 7 then sU (q4 x) (q5 x) (q1 x) m
  else if hd x = L 8 then (if Lam (q2 x) (q1 x) then sT (q4 x) (q5 x) (q2 x) else sN (q5 x) (q2 x) (q1 x)) else if hd x = L 9 then fq (q1 x) (q2 x) (q3 x) m
  else if Hit (hdr (q4 x)) (q1 x) then (if kd (q4 x) = L 0 then q5 x else if Hit (hdr (q5 x)) (ng (q1 x)) then
    (if m = 0 then sK (q1 x) (H (wit (q4 x) (q5 x)) (q4 x)) (q5 x) else sK (q1 x) (q4 x) (H (wit (q4 x) (q5 x)) (q5 x))) else sK (q1 x) (q4 x) (H m (q5 x))) else sK (q1 x) (H m (q4 x)) (q5 x)
set_option maxHeartbeats 2000000 in
open Classical in
theorem ch_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ m x, x ≠ 0 → F m x = chT F m x := by
  obtain ⟨F, hF, e⟩ := Gtz.rec_call (𝔐 := 𝔐) (H := fun m x s => chT (fun m y => ent s (pair m y)) m x) (B := fun m x => m + 1 + wit (q4 x) (q5 x))
    (by unfold chT upd; ddd [fn_HF.app3, fn_fq.app4, sig_Lam.ap2, sig_hit, sig_cj, fn_Rn.app2, fn_fr.app1, fn_Sub.app2, fn_chL.app3, fn_hdr.app1, fn_kd.app1, fn_pr.app1, fn_wit.app2, fn_ng.app1]) (by ddd [fn_wit.app2])
  refine ⟨F, hF, fun m x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e m x
  have a : m ≤ m + 1 + wit (q4 x) (q5 x) := by rw [add_assoc]; exact le_self_add
  have b : 1 ≤ m + 1 + wit (q4 x) (q5 x) := by rw [add_assoc, add_left_comm]; exact le_self_add
  rw [h]; unfold chT; beta_reduce
  rw [val _ _ a (q4_lt x0), val _ _ a (q5_lt x0), val _ _ zero_le (q4_lt x0), val _ _ b (q4_lt x0), val _ _ le_add_self (q4_lt x0), val _ _ le_add_self (q5_lt x0)]
/-- **The premise number m of T.** -/
noncomputable def ch (m T : 𝔐.N) : 𝔐.N := ch_ex.choose m T
theorem fn_ch : Fn fun v : Fin 2 → 𝔐.N => ch (v 0) (v 1) := ch_ex.choose_spec.1
section
variable {d ρ T U C m : 𝔐.N}
theorem ch_L : ch m (sL d ρ) = chL m d ρ := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
open Classical in
theorem ch_R : ch m (sR T) = if kd T = L 4 then sK (pr T) (sR (ch 0 T)) (sR (ch 1 T)) else sR (ch m T) := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp [ch]
open Classical in
theorem ch_E : ch m (sE T) = if kd T = L 4 then Rn (sK (pr T) (sE (ch 0 T)) (sE (ch 1 T))) (fr (pr T)) else sE (ch m T) := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp [ch]
open Classical in
theorem ch_I : ch m (sI C) = sJ (if Cj C then C else ng C) m := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
theorem ch_J (n : 𝔐.N) : ch m (sJ C n) = sI (Sub C n) := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
theorem ch_T (n : 𝔐.N) : ch m (sT d ρ n) = sK (HF ρ (q1 d) n) (sW d ρ n) (sL (q4 d) (upd ρ (fv (q2 d)) n)) := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
theorem ch_W (n : 𝔐.N) : ch m (sW d ρ n) = sU d ρ n m := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
open Classical in
theorem ch_U (n m' : 𝔐.N) : ch m (sU d ρ n m') = if Lam m' n then sT d ρ m' else sN ρ m' n := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
theorem ch_N (m' n : 𝔐.N) : ch m (sN ρ m' n) = fq ρ m' n m := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
open Classical in
theorem ch_K : ch m (sK C T U) = if Hit (hdr T) C then (if kd T = L 0 then U else if Hit (hdr U) (ng C) then
    (if m = 0 then sK C (ch (wit T U) T) U else sK C T (ch (wit T U) U)) else sK C T (ch m U)) else sK C (ch m T) U := by
  rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp only [hd_dn, L_inj, q1_dn, q4_dn, q5_dn]; norm_num; rfl
end

/-! ### The step -/

/-- The formula that the last rule of T adds to the premise number m. -/
noncomputable def Adf (m T : 𝔐.N) : 𝔐.N := open Classical in if kd T = L 1 then Sub (pr T) m else if kd T = L 2 then Sub (pr T) (wt T) else if m = 0 then pr T else ng (pr T)
theorem fn_Adf : Fn fun v : Fin 2 → 𝔐.N => Adf (v 0) (v 1) := by unfold Adf; gdd [fn_kd.app1, fn_pr.app1, fn_wt.app1, fn_Sub.app2, fn_ng.app1]
/-- What holds of the last rule of T. -/
def StH (s : Bool) (T : 𝔐.N) : Prop :=
  (kd T = L 0 ∧ Tru (pr T) ∧ In T (pr T)) ∨ (kd T = L 1 ∧ Cj (pr T) ∧ In T (pr T)) ∨ (kd T = L 2 ∧ Dj (pr T) ∧ In T (pr T)) ∨ kd T = L 3 ∨ (kd T = L 4 ∧ Cc s (tb s T) (pr T))
/-- What holds of the premise e = `ch m T`, for a formula X. -/
def StC (s : Bool) (T m X e : 𝔐.N) : Prop := Gd s e ∧ vLt (tO e) (tO T) ∧ tb s e ≤ tb s T ∧ (In e X → In T X ∨ (¬ kd T = L 3 ∧ X = Adf m T))
theorem sig_StH (s : Bool) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => StH s (v 0) := by unfold StH; gdd [fn_kd.app1, fn_pr.app1, sig_tru, sig_cj, sig_dj, sig_in.ap2, (sig_cc _).ap2, (fn_tb _).app1]
theorem sig_StC (s : Bool) {a b c d : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) (hc : Fn c) (hd : Fn d) : Sig0 𝔐 fun v => StC s (a v) (b v) (c v) (d v) := by
  unfold StC; gdd [(sig_gd _).ap1, sig_vLt.ap2, fn_tO.app1, (fn_tb _).app1, sig_in.ap2, fn_kd.app1, fn_Adf.app2]
/-- From the end sequent of a premise of d to that of d. -/
theorem in_leaf {d e ρ σ X Z : 𝔐.N} (h : ∀ Y, Mem Y (need e) → Mem Y (need d) ∧ ev σ Y = ev ρ Y ∨ ev σ Y = Z) (k : In (sL e σ) X) : In (sL d ρ) X ∨ X = Z := by
  obtain ⟨f, Y, m, rfl⟩ := in_L.mp k
  rcases h Y m with ⟨a, b⟩ | a
  · exact .inl (in_L.mpr ⟨f, Y, a, b⟩)
  · exact .inr a
theorem in_prin {d ρ Y : 𝔐.N} (m : Mem Y (need d)) (h : Cj (ev ρ Y) ∨ Dj (ev ρ Y)) : In (sL d ρ) (ev ρ Y) := in_L.mpr ⟨cj_nfls h, Y, m, rfl⟩
/-- **The cuts for an induction.** -/
theorem chn_spec {A a t d e ρ X : 𝔐.N} (h : Der (dInd A a t d e)) (n : 𝔐.N) : Gd false (chn (dInd A a t d e) ρ n) ∧ vLt (tO (chn (dInd A a t d e) ρ n)) (dO (dInd A a t d e)) ∧ tb false (chn (dInd A a t d e) ρ n) ≤ dh (dInd A a t d e) ∧
    (In (chn (dInd A a t d e) ρ n) X → In (sL (dInd A a t d e) ρ) X ∨ X = rep false (cst n) 0 (ev ρ A)) := by
  obtain ⟨-, -, hd, he, hA, fr⟩ := der_ind.mp h
  have o1 := vn_dO d hd
  have o2 := vn_dO e he
  have w := lt_vw_vs o1.1 o2.1
  refine strong1 (R := fun n => Gd false (chn (dInd A a t d e) ρ n) ∧ vLt (tO (chn (dInd A a t d e) ρ n)) (dO (dInd A a t d e)) ∧ tb false (chn (dInd A a t d e) ρ n) ≤ dh (dInd A a t d e) ∧
    (In (chn (dInd A a t d e) ρ n) X → In (sL (dInd A a t d e) ρ) X ∨ X = rep false (cst n) 0 (ev ρ A)))
    (by gdd [(sig_gd _).ap1, sig_vLt.ap2, fn_tO.app1, (fn_tb _).app1, sig_in.ap2, fn_chn.app3, (fn_rep _).app3]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [chn_zero, q4_dn, gd_L, tO_L, tb_L, dO_ind, dh_ind]
    refine ⟨hd, w.1, (le_max_left _ _).trans (le_max_left _ _), fun k => ?_⟩
    refine in_leaf (fun Y m => ?_) k
    by_cases c : Y = ins false (cst 0) 0 A
    · exact .inr (by rw [c, ev_ins (ev_cst ρ 0)])
    · exact .inl ⟨need_ind.mpr (.inr (.inl ⟨m, c⟩)), rfl⟩
  · obtain ⟨i1, i2, i3, i4⟩ := ih n (lt_succ_self n)
    rw [chn_succ, gd_K, tO_K, tb_K, in_K, q5_dn, q2_dn, q1_dn, gd_L, tO_L, tb_L, show rk' false (rep false (cst n) 0 (ev ρ A)) = sh A from (sh_rep (sh_cst _) _ _).trans (sh_ev _ _)]
    rw [dO_ind] at i2 ⊢
    rw [dh_ind] at i3 ⊢
    refine ⟨⟨.inr rfl, i1, he⟩, below_vw (vn_tO _ i1).1 o2.1 i2 w.2, max_le (max_le i3 ((le_max_right _ _).trans (le_max_left _ _))) (le_max_right _ _), ?_⟩
    rintro (⟨k, c⟩ | ⟨k, c⟩)
    · exact .inl ((i4 k).resolve_right c)
    · have u : ev (upd ρ (fv a) n) (fv a) = cst n := by rw [ev_fv, get_same]
      have q := ev_upd (ρ := ρ) (m := n) A hA
      obtain ⟨f, Y, m, rfl⟩ := in_L.mp k
      by_cases c1 : Y = ng (ins false (fv a) 0 A)
      · exact absurd (by rw [c1, ev_ng, ev_ins u, q]) c
      by_cases c2 : Y = ins false (Sc (fv a)) 0 A
      · exact .inr (by rw [c2, ev_ins (ev_Sc u), q])
      · exact .inl (in_L.mpr ⟨f, Y, need_ind.mpr (.inr (.inr ⟨m, c1, c2⟩)), ev_upd Y (fr Y m c1 c2)⟩)
/-- **The step at a cut**, for both sorts of trees. -/
theorem step_K {s : Bool} {C T U : 𝔐.N} (hc : sh C = 0 ∨ s = false) (hT : Gd s T) (hU : Gd s U) (i : ∀ m X, StH s T ∧ (¬ kd T = L 0 → StC s T m X (ch m T))) (j : ∀ m X, StH s U ∧ (¬ kd U = L 0 → StC s U m X (ch m U))) (m X : 𝔐.N) :
    StH s (sK C T U) ∧ (¬ kd (sK C T U) = L 0 → StC s (sK C T U) m X (ch m (sK C T U))) := by
  have oT := vn_tO T hT
  have oU := vn_tO U hU
  have H := hdr_K (C := C) (T := T) (U := U)
  -- the premises, for a premise e of T and for a premise e of U
  have left {m m' e : 𝔐.N} (a : StC s T m X e) (R : In T X ∨ (¬ kd T = L 3 ∧ X = Adf m T) → X ≠ C → In (sK C T U) X ∨ (¬ kd (sK C T U) = L 3 ∧ X = Adf m' (sK C T U))) :
      StC s (sK C T U) m' X (sK C e U) := by
    obtain ⟨a1, a2, a3, a4⟩ := a
    refine ⟨gd_K.mpr ⟨hc, a1, hU⟩, by rw [tO_K, tO_K]; exact vs_l (vn_tO _ a1).1 oU.1 oT.1 a2, by rw [tb_K, tb_K]; exact max_le_max (max_le_max a3 le_rfl) le_rfl, fun k => ?_⟩
    rcases in_K.mp k with ⟨k, n⟩ | k
    exacts [R (a4 k) n, .inl (in_K.mpr (.inr k))]
  have right {m m' e : 𝔐.N} (a : StC s U m X e) (R : In U X ∨ (¬ kd U = L 3 ∧ X = Adf m U) → X ≠ ng C → In (sK C T U) X ∨ (¬ kd (sK C T U) = L 3 ∧ X = Adf m' (sK C T U))) :
      StC s (sK C T U) m' X (sK C T e) := by
    obtain ⟨a1, a2, a3, a4⟩ := a
    refine ⟨gd_K.mpr ⟨hc, hT, a1⟩, by rw [tO_K, tO_K]; exact vs_r (vn_tO _ a1).1 oT.1 oU.1 a2, by rw [tb_K, tb_K]; exact max_le_max (max_le_max le_rfl a3) le_rfl, fun k => ?_⟩
    rcases in_K.mp k with k | ⟨k, n⟩
    exacts [.inl (in_K.mpr (.inl k)), R (a4 k) n]
  have gT : tb s T ≤ tb s (sK C T U) := by rw [tb_K]; exact (le_max_left _ _).trans (le_max_left _ _)
  have gU : tb s U ≤ tb s (sK C T U) := by rw [tb_K]; exact (le_max_right _ _).trans (le_max_left _ _)
  rw [ch_K]
  by_cases c : Hit (hdr T) C
  · by_cases c0 : kd T = L 0
    · -- C is a true literal
      rw [if_pos c, if_pos c0] at H ⊢
      obtain ⟨H1, -, -⟩ := hdr_tri H
      have t : Tru C := by
        rcases (i 0 0).1 with h | h | h | h | h
        exacts [c.2 ▸ h.2.1, absurd (c0.symm.trans h.1) (one_ne' (by norm_num)), absurd (c0.symm.trans h.1) (one_ne' (by norm_num)), absurd (c0.symm.trans h) (one_ne' (by norm_num)),
          absurd (c0.symm.trans h.1) (one_ne' (by norm_num))]
      exact ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨hU, by rw [tO_K]; exact lt_pos oT.1 oU.1 oT.2, gU, fun k => .inl (in_K.mpr (.inr ⟨k, fun e => in_nfls hU k (e ▸ tru_ng t)⟩))⟩⟩
    · by_cases c' : Hit (hdr U) (ng C)
      · -- both formulas are principal
        rw [if_pos c, if_neg c0, if_pos c'] at H ⊢
        obtain ⟨H1, H2, -⟩ := hdr_tri H
        have nz : ¬ kd (sK C T U) = L 3 := by rw [H1]; exact one_ne' (by norm_num)
        have f1 : ¬ kd (sK C T U) = L 1 := by rw [H1]; exact one_ne' (by norm_num)
        have f2 : ¬ kd (sK C T U) = L 2 := by rw [H1]; exact one_ne' (by norm_num)
        have cT : (kd T = L 1 ∧ Cj C) ∨ (kd T = L 2 ∧ Dj C) := by
          have e : pr T = C := c.2
          rcases (i 0 0).1 with h | h | h | h | h
          · exact absurd h.1 c0
          · exact .inl ⟨h.1, e ▸ h.2.1⟩
          · exact .inr ⟨h.1, e ▸ h.2.1⟩
          · rcases c.1 with g | g | g <;> exact absurd (g.symm.trans h) (one_ne' (by norm_num))
          · rcases c.1 with g | g | g <;> exact absurd (g.symm.trans h.1) (one_ne' (by norm_num))
        have cd : Cj C ∨ Dj C := cT.imp And.right And.right
        have cd' : Cj (ng C) ∨ Dj (ng C) := cd.elim (fun h => .inr h.ng) fun h => .inl h.ng
        have cU : (kd U = L 1 ∧ Cj (ng C)) ∨ (kd U = L 2 ∧ Dj (ng C)) := by
          have e : pr U = ng C := c'.2
          rcases (j 0 0).1 with h | h | h | h | h
          · exact absurd (e ▸ h.2.1) (cj_ntru cd')
          · exact .inl ⟨h.1, e ▸ h.2.1⟩
          · exact .inr ⟨h.1, e ▸ h.2.1⟩
          · rcases c'.1 with g | g | g <;> exact absurd (g.symm.trans h) (one_ne' (by norm_num))
          · rcases c'.1 with g | g | g <;> exact absurd (g.symm.trans h.1) (one_ne' (by norm_num))
        have n12 : (L 1 : 𝔐.N) ≠ L 2 := one_ne' (by norm_num)
        have aT : Adf (wit T U) T = Sub C (wit T U) := by
          have e : pr T = C := c.2
          rcases cT with h | h
          · rw [Adf, if_pos h.1, e]
          · rw [Adf, if_neg (h.1.symm ▸ n12.symm), if_pos h.1, e, wit, if_pos h.1]
        have aU : Adf (wit T U) U = ng (Sub C (wit T U)) := by
          have e : pr U = ng C := c'.2
          rw [← sub_ng cd]
          rcases cU with h | h
          · rw [Adf, if_pos h.1, e]
          · have k1 : ¬ kd T = L 2 := by
              rcases cT with g | g
              · rw [g.1]; exact n12
              · exact absurd h.2 (cj_dj g.2.ng)
            rw [Adf, if_neg (h.1.symm ▸ n12.symm), if_pos h.1, e, wit, if_neg k1]
        refine ⟨.inr (.inr (.inr (.inr ⟨H1, ?_⟩))), fun _ => ?_⟩
        · rw [H2, tb_K]; exact (cc_sub cd hc _).mono (le_max_right _ _)
        · by_cases m0 : m = 0
          · rw [if_pos m0]
            refine left ((i _ X).2 c0) fun k n => k.imp (fun k => in_K.mpr (.inl ⟨k, n⟩)) fun k => ⟨nz, ?_⟩
            rw [k.2, aT, Adf, if_neg f1, if_neg f2, if_pos m0, H2]
          · rw [if_neg m0]
            have u0 : ¬ kd U = L 0 := by rcases cU with h | h <;> (rw [h.1]; exact one_ne' (by norm_num))
            refine right ((j _ X).2 u0) fun k n => k.imp (fun k => in_K.mpr (.inr ⟨k, n⟩)) fun k => ⟨nz, ?_⟩
            rw [k.2, aU, Adf, if_neg f1, if_neg f2, if_neg m0, H2]
      · -- the last rule is that of U
        rw [if_pos c, if_neg c0, if_neg c'] at H ⊢
        obtain ⟨H1, H2, H3⟩ := hdr_same H
        have A : Adf m (sK C T U) = Adf m U := by rw [Adf, Adf, H1, H2, H3]
        have n (g : kd U = L 0 ∨ kd U = L 1 ∨ kd U = L 2) : pr U ≠ ng C := fun e => c' ⟨g, e⟩
        refine ⟨?_, fun nz => ?_⟩
        · unfold StH; rw [H1, H2]
          rcases (j 0 0).1 with h | h | h | h | h
          exacts [.inl ⟨h.1, h.2.1, in_K.mpr (.inr ⟨h.2.2, n (.inl h.1)⟩)⟩, .inr (.inl ⟨h.1, h.2.1, in_K.mpr (.inr ⟨h.2.2, n (.inr (.inl h.1))⟩)⟩),
            .inr (.inr (.inl ⟨h.1, h.2.1, in_K.mpr (.inr ⟨h.2.2, n (.inr (.inr h.1))⟩)⟩)), .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr ⟨h.1, h.2.mono gU⟩)))]
        · rw [H1] at nz
          exact right ((j m X).2 nz) fun k n => k.imp (fun k => in_K.mpr (.inr ⟨k, n⟩)) fun k => ⟨H1 ▸ k.1, A ▸ k.2⟩
  · -- the last rule is that of T
    rw [if_neg c] at H ⊢
    obtain ⟨H1, H2, H3⟩ := hdr_same H
    have A : Adf m (sK C T U) = Adf m T := by rw [Adf, Adf, H1, H2, H3]
    have n (g : kd T = L 0 ∨ kd T = L 1 ∨ kd T = L 2) : pr T ≠ C := fun e => c ⟨g, e⟩
    refine ⟨?_, fun nz => ?_⟩
    · unfold StH; rw [H1, H2]
      rcases (i 0 0).1 with h | h | h | h | h
      exacts [.inl ⟨h.1, h.2.1, in_K.mpr (.inl ⟨h.2.2, n (.inl h.1)⟩)⟩, .inr (.inl ⟨h.1, h.2.1, in_K.mpr (.inl ⟨h.2.2, n (.inr (.inl h.1))⟩)⟩),
        .inr (.inr (.inl ⟨h.1, h.2.1, in_K.mpr (.inl ⟨h.2.2, n (.inr (.inr h.1))⟩)⟩)), .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr ⟨h.1, h.2.mono gT⟩)))]
    · rw [H1] at nz
      exact left ((i m X).2 nz) fun k n => k.imp (fun k => in_K.mpr (.inl ⟨k, n⟩)) fun k => ⟨H1 ▸ k.1, A ▸ k.2⟩
/-- **The step at `sR`**, for both sorts of trees. -/
theorem step_R {s : Bool} {U : 𝔐.N} (hU : Gd s U) (i : ∀ m X, StH s U ∧ (¬ kd U = L 0 → StC s U m X (ch m U))) (m X : 𝔐.N) : StH s (sR U) ∧ (¬ kd (sR U) = L 0 → StC s (sR U) m X (ch m (sR U))) := by
  have oU := (vn_tO U hU).1
  have H := hdr_R (T := U)
  rw [ch_R]
  by_cases c : kd U = L 4
  · -- a cut becomes a cut on a formula of smaller rank
    rw [if_pos c] at H ⊢
    obtain ⟨H1, -, -⟩ := hdr_tri H
    have nz : ¬ kd U = L 0 := by rw [c]; exact one_ne' (by norm_num)
    have r : Cc s (tb s U) (pr U) := by
      rcases (i 0 0).1 with h | h | h | h | h
      exacts [absurd h.1 nz, absurd (c.symm.trans h.1) (one_ne' (by norm_num)), absurd (c.symm.trans h.1) (one_ne' (by norm_num)), absurd (c.symm.trans h) (one_ne' (by norm_num)), h.2]
    obtain ⟨a1, a2, a3, a4⟩ := (i 0 X).2 nz
    obtain ⟨b1, b2, b3, b4⟩ := (i 1 X).2 nz
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_K.mpr ⟨r.gd, gd_R.mpr a1, gd_R.mpr b1⟩, ?_, ?_, fun k => .inl ?_⟩⟩
    · rw [tO_K, tO_R, tO_R, tO_R]
      exact below_vw (vn_vw (vn_tO _ a1).1) (vn_vw (vn_tO _ b1).1) (vw_lt (vn_tO _ a1).1 oU a2) (vw_lt (vn_tO _ b1).1 oU b2)
    · rw [tb_K, tb_R, tb_R, tb_R]
      exact max_le (max_le (pd_mono a3) (pd_mono b3)) r.rk
    · rw [in_R]
      have f2 : ¬ kd U = L 1 := by rw [c]; exact one_ne' (by norm_num)
      have f3 : ¬ kd U = L 2 := by rw [c]; exact one_ne' (by norm_num)
      rcases in_K.mp k with ⟨k, n⟩ | ⟨k, n⟩
      · exact (a4 (in_R.mp k)).resolve_right fun e => n (by rw [e.2, Adf, if_neg f2, if_neg f3, if_pos rfl])
      · exact (b4 (in_R.mp k)).resolve_right fun e => n (by rw [e.2, Adf, if_neg f2, if_neg f3, if_neg one_ne])
  · rw [if_neg c] at H ⊢
    obtain ⟨H1, H2, H3⟩ := hdr_same H
    have A : Adf m (sR U) = Adf m U := by rw [Adf, Adf, H1, H2, H3]
    refine ⟨?_, fun nz => ?_⟩
    · unfold StH; rw [H1, H2, in_R]
      rcases (i 0 0).1 with h | h | h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h))), absurd h.1 c]
    · rw [H1] at nz
      obtain ⟨a1, a2, a3, a4⟩ := (i m X).2 nz
      refine ⟨gd_R.mpr a1, by rw [tO_R, tO_R]; exact vw_lt (vn_tO _ a1).1 oU a2, by rw [tb_R, tb_R]; exact pd_mono a3, fun k => ?_⟩
      rw [in_R, H1, A]; exact a4 (in_R.mp k)
/-- **`sR` taken n times**: the bound is n less, and the notation stays below each ε_(c+1). -/
theorem rn_spec {s : Bool} {T c X : 𝔐.N} (h : Gd s T) (hc : vLt (tO T) (ve c)) (n : 𝔐.N) : Gd s (Rn T n) ∧ (In (Rn T n) X ↔ In T X) ∧ (n ≤ tb s T → tb s (Rn T n) + n = tb s T) ∧ vLt (tO (Rn T n)) (ve c) := by
  refine strong1 (R := fun n => Gd s (Rn T n) ∧ (In (Rn T n) X ↔ In T X) ∧ (n ≤ tb s T → tb s (Rn T n) + n = tb s T) ∧ vLt (tO (Rn T n)) (ve c)) (by gdd [(sig_gd _).ap1, sig_in.ap2, (fn_tb _).app1, fn_Rn.app2, sig_vLt.ap2, fn_tO.app1]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [rn_zero, _root_.add_zero]; exact ⟨h, Iff.rfl, fun _ => rfl, hc⟩
  · obtain ⟨a, b, d, o⟩ := ih n (lt_succ_self n)
    rw [rn_succ, in_R, tO_R]
    refine ⟨gd_R.mpr a, b, fun l => ?_, vw_lt_ve (vn_tO _ a).1 o⟩
    have d := d ((lt_succ_self n).le.trans l)
    rcases zero_or_succ (tb s (Rn T n)) with e | ⟨z, e⟩
    · rw [e, _root_.zero_add] at d; exact absurd ((lt_succ_self n).trans_le (l.trans d.symm.le)) (lt_irrefl _)
    · rw [tb_R, e, pd_succ, ← d, e, add_assoc, add_comm 1 n]
theorem rn_tb {s : Bool} {T : 𝔐.N} (h : Gd s T) : tb s (Rn T (tb s T)) = 0 := by
  have := (rn_spec (X := 0) h (lt_ve (vn_tO T h).1) (tb s T)).2.2.1 le_rfl
  exact add_right_cancel (this.trans (_root_.zero_add _).symm)
/-- **The step at `sE`**: the tree U below it has bound 0, so its cuts are on formulas D without quantifiers over sets; they are lowered by fr D nodes `sR`. -/
theorem step_E {U : 𝔐.N} (hU : Gd false U) (b0 : tb false U = 0) (i : ∀ m X, StH false U ∧ (¬ kd U = L 0 → StC false U m X (ch m U))) (m X : 𝔐.N) : StH true (sE U) ∧ (¬ kd (sE U) = L 0 → StC true (sE U) m X (ch m (sE U))) := by
  have oU := (vn_tO U hU).1
  have H := hdr_E (T := U)
  rw [ch_E]
  by_cases c : kd U = L 4
  · rw [if_pos c] at H ⊢
    obtain ⟨H1, -, -⟩ := hdr_tri H
    have nz : ¬ kd U = L 0 := by rw [c]; exact one_ne' (by norm_num)
    have r : sh (pr U) = 0 := by
      rcases (i 0 0).1 with h | h | h | h | h
      exacts [absurd h.1 nz, absurd (c.symm.trans h.1) (one_ne' (by norm_num)), absurd (c.symm.trans h.1) (one_ne' (by norm_num)), absurd (c.symm.trans h) (one_ne' (by norm_num)),
        le_antisymm (by have : sh (pr U) ≤ pd (tb false U) := h.2; rwa [b0, pd_zero] at this) zero_le]
    obtain ⟨a1, a2, a3, a4⟩ := (i 0 X).2 nz
    obtain ⟨b1, b2, b3, b4⟩ := (i 1 X).2 nz
    rw [b0] at a3 b3
    have g : Gd true (sK (pr U) (sE (ch 0 U)) (sE (ch 1 U))) := gd_K.mpr ⟨.inl r, gd_E.mpr ⟨a1, le_antisymm a3 zero_le⟩, gd_E.mpr ⟨b1, le_antisymm b3 zero_le⟩⟩
    have o : vLt (tO (sK (pr U) (sE (ch 0 U)) (sE (ch 1 U)))) (ve (tO U)) := by
      rw [tO_K, tO_E, tO_E]; exact below_ve (vn_ve (vn_tO _ a1).1) (vn_ve (vn_tO _ b1).1) (ve_lt (vn_tO _ a1).1 oU a2) (ve_lt (vn_tO _ b1).1 oU b2)
    have t : tb true (sK (pr U) (sE (ch 0 U)) (sE (ch 1 U))) = fr (pr U) := by rw [tb_K, tb_E, tb_E, max_self]; exact max_eq_right zero_le
    obtain ⟨g1, g2, -, g4⟩ := rn_spec (X := X) g o (fr (pr U))
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨g1, by rw [tO_E]; exact g4, ?_, fun k => .inl ?_⟩⟩
    · have := rn_tb g; rw [t] at this; rw [this]; exact zero_le
    · rw [in_E]
      have f2 : ¬ kd U = L 1 := by rw [c]; exact one_ne' (by norm_num)
      have f3 : ¬ kd U = L 2 := by rw [c]; exact one_ne' (by norm_num)
      rcases in_K.mp (g2.mp k) with ⟨k, n⟩ | ⟨k, n⟩
      · exact (a4 (in_E.mp k)).resolve_right fun e => n (by rw [e.2, Adf, if_neg f2, if_neg f3, if_pos rfl])
      · exact (b4 (in_E.mp k)).resolve_right fun e => n (by rw [e.2, Adf, if_neg f2, if_neg f3, if_neg one_ne])
  · rw [if_neg c] at H ⊢
    obtain ⟨H1, H2, H3⟩ := hdr_same H
    have A : Adf m (sE U) = Adf m U := by rw [Adf, Adf, H1, H2, H3]
    refine ⟨?_, fun nz => ?_⟩
    · unfold StH; rw [H1, H2, in_E]
      rcases (i 0 0).1 with h | h | h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h))), absurd h.1 c]
    · rw [H1] at nz
      obtain ⟨a1, a2, a3, a4⟩ := (i m X).2 nz
      rw [b0] at a3
      refine ⟨gd_E.mpr ⟨a1, le_antisymm a3 zero_le⟩, by rw [tO_E, tO_E]; exact ve_lt (vn_tO _ a1).1 oU a2, by rw [tb_E]; exact zero_le, fun k => ?_⟩
      rw [in_E, H1, A]; exact a4 (in_E.mp k)
/-- **The step at C, ¬C.** -/
theorem step_I {C : 𝔐.N} (h : Cl 0 0 C) (s : sh C = 0) (m X : 𝔐.N) : StH false (sI C) ∧ (¬ kd (sI C) = L 0 → StC false (sI C) m X (ch m (sI C))) := by
  classical
  have H := hdr_I (C := C)
  unfold hdI at H
  have g : Gd false (sI C) := gd_I.mpr ⟨h, s⟩
  obtain ⟨n1, n2, n3, n4⟩ := w_ng _ _ _ h
  by_cases t : Tru C
  · rw [if_pos t] at H; obtain ⟨H1, H2, -⟩ := hdr_tri H
    exact ⟨.inl ⟨H1, by rw [H2]; exact t, by rw [H2]; exact in_I.mpr ⟨t.nfls, .inl rfl⟩⟩, fun c => absurd H1 c⟩
  by_cases t' : Tru (ng C)
  · rw [if_neg t, if_pos t'] at H; obtain ⟨H1, H2, -⟩ := hdr_tri H
    exact ⟨.inl ⟨H1, by rw [H2]; exact t', by rw [H2]; exact in_I.mpr ⟨t'.nfls, .inr rfl⟩⟩, fun c => absurd H1 c⟩
  obtain ⟨cd, -⟩ := ((cl_cases h s).resolve_left t).resolve_left t'
  rw [if_neg t, if_neg t'] at H
  rw [ch_I]
  -- both cases at once: P is the one of C, ¬C with a conjunctive rule
  have main {P : 𝔐.N} (H : hdr (sI C) = Gtz.tri (L 1) P 0) (cP : Cj P) (hP : Cl 0 0 P) (sP : sh P = 0) (f : fr P = fr C) (o : (P = C ∧ ng P = ng C) ∨ (P = ng C ∧ ng P = C)) :
      StH false (sI C) ∧ (¬ kd (sI C) = L 0 → StC false (sI C) m X (sJ P m)) := by
    obtain ⟨H1, H2, -⟩ := hdr_tri H
    have a : P = C ∨ P = ng C := o.imp And.left And.left
    refine ⟨.inr (.inl ⟨H1, by rw [H2]; exact cP, by rw [H2]; exact in_I.mpr ⟨cj_nfls (.inl cP), a⟩⟩), fun _ => ⟨gd_J.mpr ⟨hP, sP, cP⟩, ?_, by rw [tb_J]; exact zero_le, fun k => ?_⟩⟩
    · rw [tO_J, tO_I, f3, f2, f2, f]; exact vk_lt_succ _
    · obtain ⟨k, e | e⟩ := in_J.mp k
      · exact .inr ⟨by rw [H1]; exact one_ne' (by norm_num), by rw [Adf, H1, H2, if_pos rfl, e]⟩
      · exact .inl (in_I.mpr ⟨k, e ▸ o.elim (fun o => .inr o.2) fun o => .inl o.2⟩)
  by_cases c : Cj C
  · rw [if_pos c] at H ⊢; exact main H c h s rfl (.inl ⟨rfl, rfl⟩)
  · rw [if_neg c] at H ⊢; exact main H (cd.resolve_left c).ng n1 (n3.trans s) n4 (.inr ⟨rfl, n2⟩)
/-- **The step at C_n, ¬C**: the premise is C_n, ¬C_n. -/
theorem step_J {C n : 𝔐.N} (h : Cl 0 0 C) (s : sh C = 0) (c : Cj C) (m X : 𝔐.N) : StH false (sJ C n) ∧ (¬ kd (sJ C n) = L 0 → StC false (sJ C n) m X (ch m (sJ C n))) := by
  obtain ⟨H1, H2, H3⟩ := hdr_tri (hdr_J (C := C) n)
  rw [ch_J]
  have q := (cl_cases h s).elim (fun t => absurd t (cj_ntru (.inl c))) fun t => t.elim (fun t => absurd t (cj_ntru (.inr c.ng))) id
  have l := fr_sub (.inl c) s n
  refine ⟨.inr (.inr (.inl ⟨H1, by rw [H2]; exact c.ng, by rw [H2]; exact in_J.mpr ⟨cj_nfls (.inr c.ng), .inr rfl⟩⟩)), fun _ => ⟨gd_I.mpr ⟨q.2 n, ?_⟩, ?_, by rw [tb_I]; exact zero_le, fun k => ?_⟩⟩
  · exact le_antisymm (by have := sh_sub (.inl c) n; rwa [s, pd_zero] at this) zero_le
  · rw [tO_J, tO_I, f3, f2, f2, add_assoc]; exact vk_lt (add_lt_add_of_lt_of_le l (by rcases zero_or_succ (fr C) with e | ⟨z, e⟩; exacts [absurd (e ▸ l) (not_lt_zero _), by rw [e] at l ⊢; exact add_le_add_left ((lt_succ_le _ _).mp l) 1]))
  · obtain ⟨k, e | e⟩ := in_I.mp k
    · exact .inl (in_J.mpr ⟨k, .inl e⟩)
    · exact .inr ⟨by rw [H1]; exact one_ne' (by norm_num), by rw [Adf, H1, H2, H3, if_neg (one_ne' (by norm_num)), if_pos rfl, sub_ng (.inl c), e]⟩
/-- A rule with one premise e, whose formula P comes from the formula U of the premise. -/
theorem step_one {d e ρ σ P U m X k w : 𝔐.N} (H : hdr (sL d ρ) = Gtz.tri k (ev ρ P) w) (hk : (k = L 1 ∧ Cj (ev ρ P)) ∨ (k = L 2 ∧ Dj (ev ρ P))) (he : Der e) (o : dO d = vS (dO e)) (b : dh d = dh e)
    (n : ∀ Y, Mem Y (need d) ↔ Y = P ∨ Mem Y (need e) ∧ Y ≠ U) (hU : ev σ U = Sub (ev ρ P) (if k = L 1 then m else w)) (r : ∀ Y, Mem Y (need e) → Y ≠ U → ev σ Y = ev ρ Y) :
    StH false (sL d ρ) ∧ (¬ kd (sL d ρ) = L 0 → StC false (sL d ρ) m X (sL e σ)) := by
  classical
  obtain ⟨H1, H2, H3⟩ := hdr_tri H
  have cd : Cj (ev ρ P) ∨ Dj (ev ρ P) := hk.imp And.right And.right
  have I : In (sL d ρ) (ev ρ P) := in_prin ((n P).mpr (.inl rfl)) cd
  have A : ev σ U = Adf m (sL d ρ) := by
    rw [hU, Adf, H1, H2, H3]
    rcases hk with ⟨c, -⟩ | ⟨c, -⟩
    · rw [if_pos c, if_pos c]
    · have c' : ¬ k = L 1 := by rw [c]; exact one_ne' (by norm_num)
      rw [if_neg c', if_neg c', if_pos c]
  refine ⟨?_, fun _ => ⟨gd_L.mpr he, by rw [tO_L, tO_L, o]; exact lt_vS (vn_dO e he).1, by rw [tb_L, tb_L, b], fun q => ?_⟩⟩
  · unfold StH; rw [H1, H2]; rcases hk with ⟨c, c'⟩ | ⟨c, c'⟩; exacts [.inr (.inl ⟨c, c', I⟩), .inr (.inr (.inl ⟨c, c', I⟩))]
  · refine (in_leaf (Z := Adf m _) (fun Y q => ?_) q).imp id fun c => ⟨?_, c⟩
    · by_cases c : Y = U
      · exact .inr (by rw [c, A])
      · exact .inl ⟨(n Y).mpr (.inr ⟨q, c⟩), r Y q c⟩
    · rw [H1]; rcases hk with ⟨c, -⟩ | ⟨c, -⟩ <;> (rw [c]; exact one_ne' (by norm_num))
/-- **The step at the three nodes for transfinite induction.** -/
theorem step_ti {A a t f ρ n : 𝔐.N} (h : Der (dTi A a t f)) (m X : 𝔐.N) :
    (StH false (sT (dTi A a t f) ρ n) ∧ (¬ kd (sT (dTi A a t f) ρ n) = L 0 → StC false (sT (dTi A a t f) ρ n) m X (ch m (sT (dTi A a t f) ρ n)))) ∧
    (StH false (sW (dTi A a t f) ρ n) ∧ (¬ kd (sW (dTi A a t f) ρ n) = L 0 → StC false (sW (dTi A a t f) ρ n) m X (ch m (sW (dTi A a t f) ρ n)))) ∧
    ∀ m', StH false (sU (dTi A a t f) ρ n m') ∧ (¬ kd (sU (dTi A a t f) ρ n m') = L 0 → StC false (sU (dTi A a t f) ρ n m') m X (ch m (sU (dTi A a t f) ρ n m'))) := by
  classical
  obtain ⟨-, -, hf, hA, fr⟩ := der_ti.mp h
  have o := (vn_dO f hf).1
  have n21 : ¬ (L 2 : 𝔐.N) = L 1 := one_ne' (by norm_num)
  refine ⟨?_, ?_, fun m' => ?_⟩
  · obtain ⟨H1, -, -⟩ := hdr_tri (hdr_T (d := dTi A a t f) (ρ := ρ) n)
    rw [ch_T, q1_dn, q2_dn, q4_dn]
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_K.mpr ⟨.inr rfl, gd_W.mpr h, gd_L.mpr hf⟩, by rw [tO_K, tO_W, tO_L, tO_T]; exact tT_cut o n, ?_, fun k => .inl ?_⟩⟩
    · rw [tb_K, tb_W, tb_L, tb_T, dh_ti, show rk' false (HF ρ A n) = Gts.up (Gts.up (sh A)) from sh_HF _ _ _]
      exact max_le (max_le le_rfl (le_max_left _ _)) (le_max_right _ _)
    · rcases in_K.mp k with ⟨k, c⟩ | ⟨k, c⟩
      · obtain ⟨f1, k⟩ := in_W.mp k; exact in_T.mpr ⟨f1, .inl (k.resolve_right c)⟩
      · have u : ev (upd ρ (fv a) n) (fv a) = cst n := by rw [ev_fv, get_same]
        have q := ev_upd (ρ := ρ) (m := n) A hA
        obtain ⟨f1, Y, y, rfl⟩ := in_L.mp k
        by_cases c1 : Y = ng (hyp A (fv a))
        · exact absurd (by rw [c1, ev_ng, ev_hyp u, HF, HF, q, ev_LC]) c
        by_cases c2 : Y = ins false (fv a) 0 A
        · exact in_T.mpr ⟨f1, .inr (by rw [c2, ev_ins u, q])⟩
        · exact in_T.mpr ⟨f1, .inl ⟨Y, mem_tt.mpr ⟨y, c1, c2⟩, ev_upd Y (fr Y y c1 c2)⟩⟩
  · have H := hdr_W (d := dTi A a t f) (ρ := ρ) n
    rw [q1_dn] at H
    obtain ⟨H1, H2, -⟩ := hdr_tri H
    rw [ch_W]
    refine ⟨.inr (.inl ⟨H1, by rw [H2]; exact cj_HF _ _ _, by rw [H2]; exact in_W.mpr ⟨cj_nfls (.inl (cj_HF _ _ _)), .inr rfl⟩⟩), fun _ => ⟨gd_U.mpr h, by rw [tO_U, tO_W]; exact tU_lt o n m, by rw [tb_U, tb_W], fun k => ?_⟩⟩
    obtain ⟨f1, k | k⟩ := in_U.mp k
    · exact .inl (in_W.mpr ⟨f1, .inl k⟩)
    · exact .inr ⟨by rw [H1]; exact one_ne' (by norm_num), by rw [Adf, H1, H2, if_pos rfl, sub_HF, k]⟩
  · have H := hdr_U (d := dTi A a t f) (ρ := ρ) n m'
    rw [q1_dn] at H
    obtain ⟨H1, H2, H3⟩ := hdr_tri H
    have nz : ¬ kd (sU (dTi A a t f) ρ n m') = L 3 := by rw [H1]; exact one_ne' (by norm_num)
    rw [ch_U]
    refine ⟨.inr (.inr (.inl ⟨H1, by rw [H2]; exact dj_OF _ _ _ _, by rw [H2]; exact in_U.mpr ⟨cj_nfls (.inr (dj_OF _ _ _ _)), .inr rfl⟩⟩)), fun _ => ?_⟩
    by_cases c : Lam m' n
    · rw [if_pos c] at H3 ⊢
      refine ⟨gd_T.mpr h, by rw [tO_U, tU, if_pos c, tO_T]; exact lt_vS (vn_tT o m').1, by rw [tb_T, tb_U], fun k => ?_⟩
      obtain ⟨f1, k | k⟩ := in_T.mp k
      · exact .inl (in_U.mpr ⟨f1, .inl k⟩)
      · exact .inr ⟨nz, by rw [Adf, H1, H2, H3, if_neg n21, if_pos rfl, OF, sub_Or, if_neg one_ne, k]⟩
    · rw [if_neg c] at H3 ⊢
      refine ⟨gd_N.mpr c, by rw [tO_U, tU, if_neg c, tO_N]; exact lt_vS vn_GG, by rw [tb_N]; exact zero_le, fun k => .inr ⟨nz, ?_⟩⟩
      rw [Adf, H1, H2, H3, if_neg n21, if_pos rfl, OF, sub_Or, if_pos rfl, (in_N.mp k).2]
/-- **The step at a true ¬Λ(m,n)**: the premise number k is the tree for ¬θ(k,m,n). -/
theorem step_N {m' n : 𝔐.N} (h : ¬ Lam m' n) (ρ m X : 𝔐.N) : StH false (sN ρ m' n) ∧ (¬ kd (sN ρ m' n) = L 0 → StC false (sN ρ m' n) m X (ch m (sN ρ m' n))) := by
  obtain ⟨H1, H2, -⟩ := hdr_tri (hdr_N (ρ := ρ) m' n)
  obtain ⟨a, b, c, e⟩ := fq_spec h ρ m X
  rw [ch_N]
  refine ⟨.inr (.inl ⟨H1, by rw [H2]; exact NL_cj _ _ _, by rw [H2]; exact in_N.mpr ⟨cj_nfls (.inl (NL_cj _ _ _)), rfl⟩⟩), fun _ => ⟨a, by rw [tO_N]; exact e, by rw [c]; exact zero_le, fun k => .inr ⟨by rw [H1]; exact one_ne' (by norm_num), ?_⟩⟩⟩
  rw [Adf, if_pos H1, H2]; exact b k

/-- **The step at a leaf.** -/
theorem step_L {d : 𝔐.N} (h : Der d) (ρ m X : 𝔐.N) : StH false (sL d ρ) ∧ (¬ kd (sL d ρ) = L 0 → StC false (sL d ρ) m X (ch m (sL d ρ))) := by
  classical
  have H := hdr_L (d := d) (ρ := ρ)
  have n21 : ¬ (L 2 : 𝔐.N) = L 1 := one_ne' (by norm_num)
  rw [ch_L]
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨s, t, Y, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ | ⟨A, a, t, e, rfl⟩ <;>
    simp only [hdL, chL, hd_dn, L_inj, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn, need_ax] at H ⊢ <;> norm_num [-ev_Or, -ev_An, -ev_Ex, -ev_Al, -ev_Es, -ev_As, -ev_El, -ev_Nl, -ev_Ne, -ev_Cm] at H ⊢
  · obtain ⟨H1, H2, -⟩ := hdr_tri H
    obtain ⟨T1, Y, T2, T3⟩ := ftl_spec (ax_true (ρ := ρ) h) (ax_short j s t u v)
    refine ⟨.inl ⟨H1, H2 ▸ T1, ?_⟩, fun c => absurd H1 c⟩
    rw [H2, T3]; exact in_L.mpr ⟨T3 ▸ T1.nfls, Y, by rw [need_ax]; exact T2, rfl⟩
  · obtain ⟨hi, -, he⟩ := der_or.mp h
    refine step_one H (.inr ⟨rfl, by rw [ev_Or]; exact dj_Or⟩) he (dO_or _ _ _ _) (dh_or _ _ _ _) (fun _ => need_or) ?_ fun _ _ _ => rfl
    rw [if_neg n21, ev_Or, sub_Or]; split_ifs <;> rfl
  · obtain ⟨-, he, hf⟩ := der_and.mp h
    obtain ⟨H1, H2, -⟩ := hdr_tri H
    have o := (vn_dO e he).1
    have o' := (vn_dO f hf).1
    have l := lt_vS (vn_vs o o')
    have cd : Cj (ev ρ (An A B)) := by rw [ev_An]; exact cj_An
    refine ⟨.inr (.inl ⟨H1, by rw [H2]; exact cd, by rw [H2]; exact in_prin (need_and.mpr (.inl rfl)) (.inl cd)⟩), fun _ => ?_⟩
    have nz : ¬ kd (sL (dAnd A B e f) ρ) = L 3 := by rw [H1]; exact one_ne' (by norm_num)
    by_cases m0 : m = 0
    · rw [if_pos m0]
      refine ⟨gd_L.mpr he, by rw [tO_L, tO_L, dO_and]; exact le_vLt (le_vs o o') l, by rw [tb_L, tb_L, dh_and]; exact le_max_left _ _, fun k => ?_⟩
      refine (in_leaf (Z := Adf m _) (fun Y n => ?_) k).imp id fun c => ⟨nz, c⟩
      by_cases c : Y = A
      · right; rw [Adf, H1, H2, if_pos rfl, ev_An, sub_An, if_pos m0, c]
      · exact .inl ⟨need_and.mpr (.inr (.inl ⟨n, c⟩)), rfl⟩
    · rw [if_neg m0]
      refine ⟨gd_L.mpr hf, by rw [tO_L, tO_L, dO_and]; exact le_vLt (le_vs' o o') l, by rw [tb_L, tb_L, dh_and]; exact le_max_right _ _, fun k => ?_⟩
      refine (in_leaf (Z := Adf m _) (fun Y n => ?_) k).imp id fun c => ⟨nz, c⟩
      by_cases c : Y = B
      · right; rw [Adf, H1, H2, if_pos rfl, ev_An, sub_An, if_neg m0, c]
      · exact .inl ⟨need_and.mpr (.inr (.inr ⟨n, c⟩)), rfl⟩
  · obtain ⟨-, ht, he⟩ := der_ex.mp h
    obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) ht
    refine step_one H (.inr ⟨rfl, by rw [ev_Ex]; exact dj_Ex⟩) he (dO_exi _ _ _) (dh_exi _ _ _) (fun _ => need_exi) ?_ fun _ _ _ => rfl
    rw [if_neg n21, ev_Ex, sub_Ex, ev_ins hv, hv, p1_cst]
  · obtain ⟨-, he, hA, fr⟩ := der_all.mp h
    refine step_one H (.inl ⟨rfl, by rw [ev_Al]; exact cj_Al⟩) he (dO_all _ _ _) (dh_all _ _ _) (fun _ => need_all) ?_ fun Y n c => ev_upd Y (fr Y n c)
    rw [if_pos rfl, ev_Al, sub_Al, ev_ins (by rw [ev_fv, get_same]), ev_upd A hA]
  · obtain ⟨H1, H2, -⟩ := hdr_tri H
    obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) (der_ind.mp h).2.1
    obtain ⟨c1, c2, c3, c4⟩ := chn_spec (ρ := ρ) (X := X) h v
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ?_⟩
    rw [hv, p1_cst]
    refine ⟨c1, by rw [tO_L]; exact c2, by rw [tb_L]; exact c3, fun k => .inl ?_⟩
    refine (c4 k).elim id fun c => in_L.mpr ⟨in_nfls c1 k, ins false t 0 A, need_ind.mpr (.inl rfl), by rw [c, ev_ins hv]⟩
  · obtain ⟨H1, H2, -⟩ := hdr_tri H
    obtain ⟨-, he, hf⟩ := der_cut.mp h
    have o := (vn_dO e he).1
    have o' := (vn_dO f hf).1
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_K.mpr ⟨.inr rfl, gd_L.mpr he, gd_L.mpr hf⟩, ?_, ?_, fun k => .inl ?_⟩⟩
    · rw [tO_K, tO_L, tO_L, tO_L, dO_cut]; exact lt_vS (vn_vs o o')
    · rw [tb_K, tb_L, tb_L, tb_L, dh_cut, show rk' false (ev ρ C) = sh C from sh_ev _ _]
    · rcases in_K.mp k with ⟨k, c⟩ | ⟨k, c⟩
      · refine (in_leaf (Z := ev ρ C) (fun Y m => ?_) k).resolve_right c
        by_cases c : Y = C; exacts [.inr (by rw [c]), .inl ⟨need_cut.mpr (.inl ⟨m, c⟩), rfl⟩]
      · refine (in_leaf (Z := ng (ev ρ C)) (fun Y m => ?_) k).resolve_right c
        by_cases c : Y = ng C; exacts [.inr (by rw [c, ev_ng]), .inl ⟨need_cut.mpr (.inr ⟨m, c⟩), rfl⟩]
  · -- the axiom for sets: a true literal, or the premise C, ¬C
    obtain ⟨hs, ht, hY⟩ := der_xs.mp h
    by_cases c : Tru (ev ρ (Ne' s t))
    · rw [if_pos c] at H; obtain ⟨H1, H2, -⟩ := hdr_tri H
      exact ⟨.inl ⟨H1, by rw [H2]; exact c, by rw [H2]; exact in_L.mpr ⟨c.nfls, _, need_xs.mpr (.inl rfl), rfl⟩⟩, fun c => absurd H1 c⟩
    · rw [if_neg c] at H; obtain ⟨H1, H2, -⟩ := hdr_tri H
      have e : ev ρ s = ev ρ t := by
        obtain ⟨a, ha⟩ := ev_tm (ρ := ρ) hs; obtain ⟨b, hb⟩ := ev_tm (ρ := ρ) ht
        rw [ev_Ne, ha, hb, tru_Ne] at c; rw [ha, hb, not_not.mp c]
      refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_I.mpr ⟨cl_ev _ _ _ (w_El.mpr ⟨ht, hY⟩), by rw [sh_ev]; exact sh_lab (hd_nd _ _ _) (by norm_num)⟩, by rw [tO_I, tO_L, dO_xs]; exact vk_om _, by rw [tb_I]; exact zero_le, fun k => .inl ?_⟩⟩
      obtain ⟨k, c | c⟩ := in_I.mp k
      · exact in_L.mpr ⟨k, _, need_xs.mpr (.inr (.inr rfl)), c⟩
      · exact in_L.mpr ⟨k, _, need_xs.mpr (.inr (.inl rfl)), by rw [c, ev_El, ev_Nl, ng_El, e]⟩
  · obtain ⟨hf, he⟩ := der_me.mp h
    have k := cl_ev (ρ := ρ) _ _ _ hf
    refine step_one H (.inl ⟨rfl, by rw [ev_El] at k ⊢; exact cj_El k⟩) he (dO_me _ _ _) (dh_me _ _ _) (fun _ => need_me) ?_ fun _ _ _ => rfl
    rw [ev_El, ev_Cm, sub_El, ev_ins rfl]
  · obtain ⟨hf, he⟩ := der_nm.mp h
    have k := cl_ev (ρ := ρ) _ _ _ hf
    refine step_one H (.inr ⟨rfl, by rw [ev_Nl] at k ⊢; exact dj_Nl k⟩) he (dO_nm _ _ _) (dh_nm _ _ _) (fun _ => need_nm) ?_ fun _ _ _ => rfl
    rw [ev_Nl, ev_Cm, sub_Nl, ev_ng, ev_ins rfl]
  · -- ∃ for sets: the witness is the value of the set term
    obtain ⟨-, hT, he⟩ := der_es.mp h
    have k : Vs (ev ρ T) := by
      have := cl_ev (ρ := ρ) (El (cst 0) T) 0 0 (w_El.mpr ⟨tm_zero, hT⟩); rw [ev_El] at this; exact (w_El.mp this).2
    refine step_one H (.inr ⟨rfl, by rw [ev_Es]; exact dj_Es⟩) he (dO_es _ _ _) (dh_es _ _ _) (fun _ => need_es) ?_ fun _ _ _ => rfl
    rw [if_neg n21, ev_Es, sub_Es, ev_ins rfl, nrm_vs k]
  · -- ∀ for sets: the value m goes to this leaf only
    obtain ⟨-, he, hA, fr⟩ := der_as.mp h
    refine step_one H (.inl ⟨rfl, by rw [ev_As]; exact cj_As⟩) he (dO_as _ _ _) (dh_as _ _ _) (fun _ => need_as) ?_ fun Y n c => ev_upd Y (fr Y n c)
    rw [if_pos rfl, ev_As, sub_As, ev_ins (by rw [ev_fX, get_same]), ev_upd F hA]
  · -- transfinite induction: the node for the value v of t
    obtain ⟨H1, H2, -⟩ := hdr_tri H
    obtain ⟨-, ht, he, -⟩ := der_ti.mp h
    obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) ht
    rw [hv, p1_cst]
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_T.mpr h, by rw [tO_T, tO_L, dO_ti]; exact tT_D (vn_dO e he).1 v, by rw [tb_T, tb_L], fun k => .inl ?_⟩⟩
    obtain ⟨f1, ⟨Y, y, k⟩ | k⟩ := in_T.mp k
    · exact in_L.mpr ⟨f1, Y, need_ti.mpr (.inr (mem_tt.mp y)), k⟩
    · exact in_L.mpr ⟨f1, _, need_ti.mpr (.inl rfl), by rw [k, ev_ins hv]⟩

/-! ### The step at every tree -/

/-- **The step**: the last rule of T is correct, and its premises are smaller; for both sorts of trees. -/
theorem step {s : Bool} : ∀ T : 𝔐.N, Gd s T → ∀ m X, StH s T ∧ (¬ kd T = L 0 → StC s T m X (ch m T)) := by
  have K {s : Bool} (E : s = true → ∀ U : 𝔐.N, Gd false U → tb false U = 0 → ∀ m X, StH s (sE U) ∧ (¬ kd (sE U) = L 0 → StC s (sE U) m X (ch m (sE U)))) :
      ∀ T : 𝔐.N, Gd s T → ∀ m X, StH s T ∧ (¬ kd T = L 0 → StC s T m X (ch m T)) := by
    refine tree_ind3 (R := fun T m X => StH s T ∧ (¬ kd T = L 0 → StC s T m X (ch m T))) (by gdd [(sig_StH _).ap1, fn_kd.app1, fn_ch.app2, sig_StC]) ?_ ?_ ?_ ?_ ?_ E ?_ ?_
    · rintro rfl d ρ h m X; exact step_L h ρ m X
    · rintro rfl C h c m X; exact step_I h c m X
    · rintro rfl C n h c c' m X; exact step_J h c c' m X
    · rintro rfl A a t f ρ n h m X; exact step_ti h m X
    · rintro rfl ρ m' n h m X; exact step_N h ρ m X
    · intro U h i m X; exact step_R h i m X
    · intro C U V c h h' i j m X; exact step_K c h h' i j m X
  refine K ?_
  rintro rfl U h b; exact step_E h b (K (s := false) (fun h => by cases h) U h)
/-- **The step for the empty end sequent**: in a lower tree with bound 0 and without a formula in the end sequent the last rule is a repetition. -/
theorem step_empty {T : 𝔐.N} (h : Gd true T) (e : ∀ X, ¬ In T X) (g : tb true T = 0) : Gd true (ch 0 T) ∧ (∀ X, ¬ In (ch 0 T) X) ∧ tb true (ch 0 T) = 0 ∧ vLt (tO (ch 0 T)) (tO T) := by
  have k : kd T = L 3 := by
    rcases (step T h 0 0).1 with h | h | h | h | h
    exacts [absurd h.2.2 (e _), absurd h.2.2 (e _), absurd h.2.2 (e _), h, absurd (show fr (pr T) < tb true T from h.2.2) (by rw [g]; exact not_lt_zero _)]
  have s X := (step T h 0 X).2 (by rw [k]; exact one_ne' (by norm_num))
  exact ⟨(s 0).1, fun X c => ((s X).2.2.2 c).elim (e X) fun c => c.1 k, le_antisymm (g ▸ (s 0).2.2.1) zero_le, (s 0).2.1⟩

/-! ### No derivation of the empty sequent -/

/-- **If no sequence in M descends, then no derivation of S with transfinite induction along all canonical codes has the empty end sequent**, in every model of RCA₀. -/
theorem con_of_mo (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Swo.Mo (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt) : ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := by
  rintro ⟨d, hd, h0⟩
  -- the lower tree at the start: `sE` over `sR` taken dh d times
  have gd : Gd false (sL d 0) := gd_L.mpr hd
  have r X := rn_spec (X := X) gd (lt_ve (vn_tO _ gd).1) (dh d)
  have b : tb false (Rn (sL d 0) (dh d)) = 0 := by have := rn_tb gd; rwa [tb_L] at this
  -- the sequence of the reductions
  obtain ⟨F, hF, F0, Fs⟩ := iter_ex (𝔐 := 𝔐) (G := ch 0) (fn_ch.app2 (.const 0) (.var 0)) (sE (Rn (sL d 0) (dh d)))
  have p (n : 𝔐.N) : ∀ X, Gd true (F n) ∧ ¬ In (F n) X ∧ tb true (F n) = 0 := by
    refine strong2 (R := fun n X => Gd true (F n) ∧ ¬ In (F n) X ∧ tb true (F n) = 0) (by gdd [(sig_gd _).ap1, sig_in.ap2, (fn_tb _).app1, hF.app1]) (fun n ih X => ?_) n
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · rw [F0]; exact ⟨gd_E.mpr ⟨(r 0).1, b⟩, fun k => by obtain ⟨-, Y, m, -⟩ := in_L.mp ((r X).2.1.mp (in_E.mp k)); rw [h0] at m; exact mem_nil m, tb_E⟩
    · have i := ih n (lt_succ_self n)
      obtain ⟨a, b, c, -⟩ := step_empty (i 0).1 (fun X => (i X).2.1) (i 0).2.2
      rw [Fs]; exact ⟨a, b X, c⟩
  -- the height s of a tree as the element ⟨0; 0, 0; s⟩ of M
  have f : IsFun (relSet fun n y : 𝔐.N => y = uS (tO (F n))) := ⟨relSet_mem (by unfold uS; rdd [Fn.mv, fn_tO.app1, hF.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have v (n : 𝔐.N) : f.val n = uS (tO (F n)) := (mem_relSet (R := fun n y : 𝔐.N => y = uS (tO (F n)))).mp (f.pair_val n)
  refine w ⟨_, f, fun n => by rw [v]; exact mo_uS.mpr (vn_tO _ (p n 0).1).1, fun n => ?_⟩
  rw [v, v, Fs, cE_uS]; exact (step_empty (p n 0).1 (fun X => (p n X).2.1) (p n 0).2.2).2.2.2
end LogicUnity.CrossRepo.WeakBase.Gts.SepF
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.SepF.con_of_mo
