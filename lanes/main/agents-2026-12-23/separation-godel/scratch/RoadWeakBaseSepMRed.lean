import RoadWeakBaseSepMFal

/-!
# Over the system M in place of the canonical codes. WEAK BASE, transfinite induction below K, part 6: the reduction, in every model of RCA₀

Made from `RoadWeakBaseSepRed` by a change of names (lanes/main/agents-2026-12-23/separation-godel/scratch/portm.py); N, N₀ stand here for N(M), N₀(M).

`RoadWeakBaseGtzRed` for the system with the rule TI along N₀, with the same names.
* At a leaf `dTi A a t e` the next tree is `sT d ρ v` for the value v of t. `sT d ρ n` (Γ, A(n)) is the cut of `sW d ρ n` and of the premise with n for its variable; `sW d ρ n` (Γ, ∀y(Λ(y,n) → A(y))) has the premises `sU d ρ n m`;
  `sU d ρ n m` (Γ, Λ(m,n) → A(m)) has the premise `sT d ρ m` if m is before n, and otherwise `sN ρ m n`, whose premises are the trees `fq` of `RoadWeakBaseSepFal`. `step_T`, `step_W`, `step_U`, `step_N`.
* **`step`**, **`step_empty`**: as there; the notations are those of N.
* **`con_of_next`**: if no sequence of notations of N descends, then there is no d with `Der d` and `need d = 0`.
-/

namespace LogicUnity.CrossRepo.WeakBase.MSep
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.NxE (aA aA_ne)
open LogicUnity.CrossRepo.WeakBase.NxE.Cvo (NFW sig_nfw nfw_zero nfw_K cW_left N0 sig_n0)
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Adf Der DerT Gd GdT In InT StC StH ch chL chT ch_K ch_L ch_R ch_ex chn chn_ex chn_spec chn_succ chn_zero dO dOT dO_all dO_and dO_ax dO_cut dO_def dO_ex dO_exi dO_ind dO_or derT_zero der_all der_and der_ax der_cases der_cut der_ex der_ex' der_iff der_ind der_or dg dgT dg_all dg_and dg_cut dg_def dg_ex dg_exi dg_ind dg_or fn_Adf fn_ch fn_chL fn_chn fn_dO fn_dg fn_hdL fn_hdr fn_kd fn_mk fn_need fn_pr fn_tO fn_tg fn_wit fn_wt gd_K gd_L gd_R gd_cases gd_ex gd_iff hdL hdr hdrT hdr_K hdr_L hdr_R hdr_ex hdr_same hdr_tri in_K in_L in_R in_ex in_iff in_leaf in_nfls in_prin kd lt_K lt_R lt_one' lt_pos lt_w mk need needT need_all need_and need_ax need_cut need_def need_ex need_exi need_ind need_or nf_dO nf_one' nf_tO nf_w nlt_tr ns_l ns_r ns_w one' pos_l pr sK sL sR sig_StC sig_StH sig_der sig_gd sig_in step step_L step_empty tO tOT tO_K tO_L tO_R tO_ex tg tgT tg_K tg_L tg_R tg_ex w_lt wit wt
variable {𝔐 : Model.{0}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- A code has no other free variables than those of the codes put in. -/
theorem oc_cF {a : 𝔐.N} {n k : ℕ} (φ : Syn.Fml Syn.Tm n k) : ∀ {e : Fin n → ℕ → 𝔐.N} {d : ℕ}, (∀ i j, ¬ Oc a (e i j)) → ¬ Oc a (Unprov.cF e d φ) ∧ ¬ Oc a (ng (Unprov.cF e d φ)) := by
  have T {n : ℕ} {e : Fin n → 𝔐.N} (h : ∀ i, ¬ Oc a (e i)) (t : Syn.Tm n) : ¬ Oc a (Unprov.cT e t) := by
    induction t with
    | var i => exact h i
    | zero | one => simp [Unprov.cT, Gtz.Std.oc_cst, Gtz.Std.oc_Sc]
    | add _ _ p q => simp [Unprov.cT, Gtz.Std.oc_Ad, p, q]
    | mul _ _ p q => simp [Unprov.cT, Gtz.Std.oc_Mu, p, q]
  induction φ with
  | eq s t => intro e d h; simp [Unprov.cF, Gtz.Std.oc_Eq, Gtz.Std.oc_Ne, T (fun i => h i d)]
  | lt s t => intro e d h; simp [Unprov.cF, Gtz.Std.oc_Eq, Gtz.Std.oc_Ne, Gtz.Std.oc_Al, Gtz.Std.oc_Ex, Gtz.Std.oc_Ad, Gtz.Std.oc_Sc, Gtz.Std.oc_bv, T (fun i => h i (d+1))]
  | mem => intro e d h; simp [Unprov.cF, Gtz.Std.oc_Eq, Gtz.Std.oc_Ne, Gtz.Std.oc_cst]
  | not φ p => intro e d h; simp only [Unprov.cF, Unprov.ng_ng_cF]; exact (p h).symm
  | and φ ψ p q => intro e d h; simp [Unprov.cF, Gtz.Std.oc_An, Gtz.Std.oc_Or, p h, q h]
  | all φ p =>
    intro e d h
    have := p (e := Fin.cons (Unprov.bnd d) e) (d := d+1) fun i j => Fin.cases (by simp [Unprov.bnd, Gtz.Std.oc_bv]) (fun i => h i j) i
    simpa [Unprov.cF, Gtz.Std.oc_Al, Gtz.Std.oc_Ex] using this
  | allS φ p => intro e d h; exact p h
/-- The value of the code of Λ does not depend on the assignment. -/
theorem ev_LC {ρ a n : 𝔐.N} : ev (upd ρ a n) LC = ev ρ LC := by
  refine ev_upd _ ?_
  rw [LC]; exact (oc_cF lam fun i j => Fin.cases (by simp [Unprov.bnd, Gtz.Std.oc_bv]) (fun i => Fin.cases (by simp [Unprov.bnd, Gtz.Std.oc_bv]) (fun i => i.elim0) i) i).1

/-! ### The last rule -/

open Classical in
/-- The last rule at a leaf. -/
noncomputable def hdL (d ρ : 𝔐.N) : 𝔐.N :=
  if hd d = L 0 then tri (L 0) (ftl ρ (need d)) 0 else if hd d = L 1 then tri (L 2) (ev ρ (Or' (q2 d) (q3 d))) (q1 d) else if hd d = L 2 then tri (L 1) (ev ρ (An (q1 d) (q2 d))) 0
  else if hd d = L 3 then tri (L 2) (ev ρ (Ex' (q1 d))) (p1 (ev ρ (q2 d))) else if hd d = L 4 then tri (L 1) (ev ρ (Al (q1 d))) 0 else tri (L 3) 0 0
theorem fn_hdL : Fn fun v : Fin 2 → 𝔐.N => hdL (v 0) (v 1) := by unfold hdL tri; ddd [fn_ftl.app2, fn_need.app1, fn_ev.app2]
open Classical in
/-- The last rule at the nodes for TI. -/
noncomputable def hdN (x : 𝔐.N) : 𝔐.N :=
  if hd x = L 6 then tri (L 3) 0 0 else if hd x = L 7 then tri (L 1) (HF (q5 x) (q1 (q4 x)) (q1 x)) 0
  else if hd x = L 8 then tri (L 2) (OF (q5 x) (q1 (q4 x)) (q1 x) (q2 x)) (if Lam (q2 x) (q1 x) then 1 else 0) else tri (L 1) (NL (q1 x) (q2 x) (q3 x)) 0
open Classical in
theorem fn_hdN : Fn fun v : Fin 1 → 𝔐.N => hdN (v 0) := by
  have h : Fn fun v : Fin 1 → 𝔐.N => (if Lam (q2 (v 0)) (q1 (v 0)) then (1 : 𝔐.N) else 0) := .ite (sig_Lam.ap2 (by ddd) (by ddd)) (.const _) (.const _)
  unfold hdN tri; ddd [fn_HF.app3, fn_OF.app4, fn_NL.app3, h]
/-- x is one of these nodes. -/
def TN (x : 𝔐.N) : Prop := hd x = L 6 ∨ hd x = L 7 ∨ hd x = L 8 ∨ hd x = L 9
theorem sig_TN {F : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn F) : Sig0 𝔐 fun v => TN (F v) := by unfold TN; ddd
open Classical in
noncomputable def hdrT (H : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N :=
  if TN x then hdN x else if hd x = L 0 then hdL (q4 x) (q5 x) else if hd x = L 1 then (if fst (H (q4 x)) = L 4 then tri (L 3) 0 0 else H (q4 x))
  else if Hit (H (q4 x)) (q1 x) then (if fst (H (q4 x)) = L 0 then tri (L 3) 0 0 else if Hit (H (q5 x)) (ng (q1 x)) then
    tri (L 4) (Sub (q1 x) (if fst (H (q4 x)) = L 2 then snd (snd (H (q4 x))) else snd (snd (H (q5 x))))) 0 else H (q5 x)) else H (q4 x)
open Classical in
theorem hdr_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = hdrT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => hdrT (fun y => ent s y) x) (by unfold hdrT tri; ddd [sig_TN, fn_hdN.app1, sig_hit, fn_Sub.app2, fn_hdL.app2, fn_ng.app1])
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
theorem hdr_L : hdr (sL d ρ) = hdL d ρ := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [TN]
theorem hdr_TT (n : 𝔐.N) : hdr (sT d ρ n) = tri (L 3) 0 0 := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [TN, hdN]
theorem hdr_W (n : 𝔐.N) : hdr (sW d ρ n) = tri (L 1) (HF ρ (q1 d) n) 0 := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [TN, hdN]
open Classical in
theorem hdr_U (n m : 𝔐.N) : hdr (sU d ρ n m) = tri (L 2) (OF ρ (q1 d) n m) (if Lam m n then 1 else 0) := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [TN, hdN]
theorem hdr_N (m n : 𝔐.N) : hdr (sN ρ m n) = tri (L 1) (NL ρ m n) 0 := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [TN, hdN]
open Classical in
theorem hdr_R : hdr (sR T) = if kd T = L 4 then tri (L 3) 0 0 else hdr T := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [TN, kd, hdr]
open Classical in
theorem hdr_K : hdr (sK C T U) = if Hit (hdr T) C then (if kd T = L 0 then tri (L 3) 0 0 else if Hit (hdr U) (ng C) then tri (L 4) (Sub C (wit T U)) 0 else hdr U) else hdr T := by
  rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp only [TN, hd_dn, L_inj, q1_dn, q4_dn, q5_dn]; norm_num; rfl
theorem hdr_tri {k P w : 𝔐.N} (h : hdr T = tri k P w) : kd T = k ∧ pr T = P ∧ wt T = w := by simp [kd, pr, wt, h, tri]
theorem hdr_same (h : hdr T = hdr U) : kd T = kd U ∧ pr T = pr U ∧ wt T = wt U := by simp [kd, pr, wt, h]
end

/-! ### The premises -/

open Classical in
theorem chn_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ p n, F p n = if n = 0 then sL (q4 (fst p)) (snd p) else
    sK (num (pd n) 0 (ev (snd p) (q1 (fst p)))) (F p (pd n)) (sL (q5 (fst p)) (upd (snd p) (q2 (fst p)) (pd n))) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun p n s => if n = 0 then sL (q4 (fst p)) (snd p) else
    sK (num (pd n) 0 (ev (snd p) (q1 (fst p)))) (ent s (pair p (pd n))) (sL (q5 (fst p)) (upd (snd p) (q2 (fst p)) (pd n)))) (by unfold upd; ddd [fn_num.app3, fn_ev.app2])
  refine ⟨F, hF, fun p n => ?_⟩
  obtain ⟨s, h, val⟩ := e p n
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) p)]
/-- **The n cuts from A(0) to A(n)**, for the induction d. -/
noncomputable def chn (d ρ n : 𝔐.N) : 𝔐.N := chn_ex.choose (pair d ρ) n
theorem fn_chn : Fn fun v : Fin 3 → 𝔐.N => chn (v 0) (v 1) (v 2) := Fn.app2 (F := chn_ex.choose) chn_ex.choose_spec.1 (by rdd) (.var 2)
theorem chn_zero (d ρ : 𝔐.N) : chn d ρ 0 = sL (q4 d) ρ := by rw [chn, chn_ex.choose_spec.2, if_pos rfl, fst_pair, snd_pair]
theorem chn_succ (d ρ n : 𝔐.N) : chn d ρ (n + 1) = sK (num n 0 (ev ρ (q1 d))) (chn d ρ n) (sL (q5 d) (upd ρ (q2 d) n)) := by
  rw [chn, chn_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ, fst_pair, snd_pair]; rfl

open Classical in
/-- The premise number m at a leaf. -/
noncomputable def chL (m d ρ : 𝔐.N) : 𝔐.N :=
  if hd d = L 2 then (if m = 0 then sL (q4 d) ρ else sL (q5 d) ρ) else if hd d = L 4 then sL (q4 d) (upd ρ (q2 d) m) else if hd d = L 5 then chn d ρ (p1 (ev ρ (q3 d)))
  else if hd d = L 6 then sK (ev ρ (q1 d)) (sL (q4 d) ρ) (sL (q5 d) ρ) else if hd d = L 7 then sT d ρ (p1 (ev ρ (q3 d))) else sL (q4 d) ρ
theorem fn_chL : Fn fun v : Fin 3 → 𝔐.N => chL (v 0) (v 1) (v 2) := by unfold chL upd; ddd [fn_ev.app2, fn_chn.app3]
open Classical in
/-- The premises at the nodes for TI. -/
noncomputable def chN (m x : 𝔐.N) : 𝔐.N :=
  if hd x = L 6 then sK (HF (q5 x) (q1 (q4 x)) (q1 x)) (sW (q4 x) (q5 x) (q1 x)) (sL (q4 (q4 x)) (upd (q5 x) (q2 (q4 x)) (q1 x))) else if hd x = L 7 then sU (q4 x) (q5 x) (q1 x) m
  else if hd x = L 8 then (if Lam (q2 x) (q1 x) then sT (q4 x) (q5 x) (q2 x) else sN (q5 x) (q2 x) (q1 x)) else fq (q1 x) (q2 x) (q3 x) m
open Classical in
theorem fn_chN : Fn fun v : Fin 2 → 𝔐.N => chN (v 0) (v 1) := by
  have h : Fn fun v : Fin 2 → 𝔐.N => (if Lam (q2 (v 1)) (q1 (v 1)) then sT (q4 (v 1)) (q5 (v 1)) (q2 (v 1)) else sN (q5 (v 1)) (q2 (v 1)) (q1 (v 1))) := .ite (sig_Lam.ap2 (by ddd) (by ddd)) (by ddd) (by ddd)
  unfold chN upd; ddd [fn_HF.app3, fn_fq.app4, h]
open Classical in
noncomputable def chT (H : 𝔐.N → 𝔐.N → 𝔐.N) (m x : 𝔐.N) : 𝔐.N :=
  if TN x then chN m x else if hd x = L 0 then chL m (q4 x) (q5 x) else if hd x = L 1 then (if kd (q4 x) = L 4 then sK (pr (q4 x)) (sR (H 0 (q4 x))) (sR (H 1 (q4 x))) else sR (H m (q4 x)))
  else if Hit (hdr (q4 x)) (q1 x) then (if kd (q4 x) = L 0 then q5 x else if Hit (hdr (q5 x)) (ng (q1 x)) then
    (if m = 0 then sK (q1 x) (H (wit (q4 x) (q5 x)) (q4 x)) (q5 x) else sK (q1 x) (q4 x) (H (wit (q4 x) (q5 x)) (q5 x))) else sK (q1 x) (q4 x) (H m (q5 x))) else sK (q1 x) (H m (q4 x)) (q5 x)
open Classical in
theorem ch_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ m x, x ≠ 0 → F m x = chT F m x := by
  obtain ⟨F, hF, e⟩ := Gtz.rec_call (𝔐 := 𝔐) (H := fun m x s => chT (fun m y => ent s (pair m y)) m x) (B := fun m x => m + 1 + wit (q4 x) (q5 x))
    (by unfold chT; ddd [sig_TN, fn_chN.app2, sig_hit, fn_chL.app3, fn_hdr.app1, fn_kd.app1, fn_pr.app1, fn_wit.app2, fn_ng.app1]) (by ddd [fn_wit.app2])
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
theorem ch_L : ch m (sL d ρ) = chL m d ρ := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp [TN]
theorem ch_T (n : 𝔐.N) : ch m (sT d ρ n) = sK (HF ρ (q1 d) n) (sW d ρ n) (sL (q4 d) (upd ρ (q2 d) n)) := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp [TN, chN]
theorem ch_W (n : 𝔐.N) : ch m (sW d ρ n) = sU d ρ n m := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp [TN, chN]
open Classical in
theorem ch_U (n m' : 𝔐.N) : ch m (sU d ρ n m') = if Lam m' n then sT d ρ m' else sN ρ m' n := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp [TN, chN]
theorem ch_N (m' n : 𝔐.N) : ch m (sN ρ m' n) = fq ρ m' n m := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp [TN, chN]
open Classical in
theorem ch_R : ch m (sR T) = if kd T = L 4 then sK (pr T) (sR (ch 0 T)) (sR (ch 1 T)) else sR (ch m T) := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp [TN, ch]
open Classical in
theorem ch_K : ch m (sK C T U) = if Hit (hdr T) C then (if kd T = L 0 then U else if Hit (hdr U) (ng C) then
    (if m = 0 then sK C (ch (wit T U) T) U else sK C T (ch (wit T U) U)) else sK C T (ch m U)) else sK C (ch m T) U := by
  rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp only [TN, hd_dn, L_inj, q1_dn, q4_dn, q5_dn]; norm_num; rfl
end
/-! ### The step -/

/-- The formula that the last rule of T adds to the premise number m. -/
noncomputable def Adf (m T : 𝔐.N) : 𝔐.N := open Classical in if kd T = L 1 then Sub (pr T) m else if kd T = L 2 then Sub (pr T) (wt T) else if m = 0 then pr T else ng (pr T)
theorem fn_Adf : Fn fun v : Fin 2 → 𝔐.N => Adf (v 0) (v 1) := by unfold Adf; gdd [fn_kd.app1, fn_pr.app1, fn_wt.app1, fn_Sub.app2, fn_ng.app1]
/-- What holds of the last rule of T. -/
def StH (T : 𝔐.N) : Prop :=
  (kd T = L 0 ∧ Tru (pr T) ∧ In T (pr T)) ∨ (kd T = L 1 ∧ Cj (pr T) ∧ In T (pr T)) ∨ (kd T = L 2 ∧ Dj (pr T) ∧ In T (pr T)) ∨ kd T = L 3 ∨ (kd T = L 4 ∧ rk (pr T) < tg T)
/-- What holds of the premise e = `ch m T`, for a formula X. -/
def StC (T m X e : 𝔐.N) : Prop := Gd e ∧ NxE.Cvo.nLt (tO e) (tO T) ∧ tg e ≤ tg T ∧ (In e X → In T X ∨ (¬ kd T = L 3 ∧ X = Adf m T))
theorem sig_StH : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => StH (v 0) := by unfold StH; gdd [fn_kd.app1, fn_pr.app1, sig_tru, sig_cj, sig_dj, sig_in.ap2, fn_rk.app1, fn_tg.app1]
theorem sig_StC {a b c d : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) (hc : Fn c) (hd : Fn d) : Sig0 𝔐 fun v => StC (a v) (b v) (c v) (d v) := by
  unfold StC; gdd [sig_gd.ap1, NxE.Cvo.sig_nLt.ap2, fn_tO.app1, fn_tg.app1, sig_in.ap2, fn_kd.app1, fn_Adf.app2]

/-- From the end sequent of a premise of d to that of d. -/
theorem in_leaf {d e ρ σ X Z : 𝔐.N} (h : ∀ Y, Mem Y (need e) → Mem Y (need d) ∧ ev σ Y = ev ρ Y ∨ ev σ Y = Z) (k : In (sL e σ) X) : In (sL d ρ) X ∨ X = Z := by
  obtain ⟨f, Y, m, rfl⟩ := in_L.mp k
  rcases h Y m with ⟨a, b⟩ | a
  · exact .inl (in_L.mpr ⟨f, Y, a, b⟩)
  · exact .inr a
theorem in_prin {d ρ Y : 𝔐.N} (m : Mem Y (need d)) (h : Cj (ev ρ Y) ∨ Dj (ev ρ Y)) : In (sL d ρ) (ev ρ Y) := in_L.mpr ⟨cj_nfls h, Y, m, rfl⟩

/-- **The cuts for an induction.** -/
theorem chn_spec {A a t d e ρ X : 𝔐.N} (h : Der (dInd A a t d e)) (n : 𝔐.N) : Gd (chn (dInd A a t d e) ρ n) ∧ NxE.Cvo.nLt (tO (chn (dInd A a t d e) ρ n)) (dO (dInd A a t d e)) ∧ tg (chn (dInd A a t d e) ρ n) ≤ dg (dInd A a t d e) ∧
    (In (chn (dInd A a t d e) ρ n) X → In (sL (dInd A a t d e) ρ) X ∨ X = num n 0 (ev ρ A)) := by
  obtain ⟨-, -, hd, he, hA, fr⟩ := der_ind.mp h
  have o1 := nf_dO d hd
  have o2 := nf_dO e he
  have w := lt_w o1.1 o2.1 o1.2 o2.2
  refine strong1 (R := fun n => Gd (chn (dInd A a t d e) ρ n) ∧ NxE.Cvo.nLt (tO (chn (dInd A a t d e) ρ n)) (dO (dInd A a t d e)) ∧ tg (chn (dInd A a t d e) ρ n) ≤ dg (dInd A a t d e) ∧
    (In (chn (dInd A a t d e) ρ n) X → In (sL (dInd A a t d e) ρ) X ∨ X = num n 0 (ev ρ A)))
    (by gdd [sig_gd.ap1, NxE.Cvo.sig_nLt.ap2, fn_tO.app1, fn_tg.app1, sig_in.ap2, fn_chn.app3, fn_num.app3]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [chn_zero, q4_dn, gd_L, tO_L, tg_L, dO_ind, dg_ind]
    refine ⟨hd, w.1, (le_max_left _ _).trans (le_max_left _ _), fun k => ?_⟩
    refine in_leaf (fun Y m => ?_) k
    by_cases c : Y = Gtz.ins (cst 0) 0 A
    · exact .inr (by rw [c, ev_ins (ev_cst ρ 0)])
    · exact .inl ⟨need_ind.mpr (.inr (.inl ⟨m, c⟩)), rfl⟩
  · obtain ⟨i1, i2, i3, i4⟩ := ih n (lt_succ_self n)
    rw [chn_succ, gd_K, tO_K, tg_K, in_K, q5_dn, q2_dn, q1_dn, gd_L, tO_L, tg_L, rk_num, rk_ev]
    rw [dO_ind] at i2 ⊢
    rw [dg_ind] at i3 ⊢
    refine ⟨⟨i1, he⟩, ns_w (nf_tO _ i1).1 o2.1 (nf_ns o1.1 o2.1) i2 w.2, max_le (max_le i3 ((le_max_right _ _).trans (le_max_left _ _))) (le_max_right _ _), ?_⟩
    rintro (⟨k, c⟩ | ⟨k, c⟩)
    · exact .inl ((i4 k).resolve_right c)
    · have u : ev (upd ρ a n) (fv a) = cst n := by rw [ev_fv, get_same]
      have q := ev_upd (ρ := ρ) (m := n) A hA
      obtain ⟨f, Y, m, rfl⟩ := in_L.mp k
      by_cases c1 : Y = ng (Gtz.ins (fv a) 0 A)
      · exact absurd (by rw [c1, ev_ng, ev_ins u, q]) c
      by_cases c2 : Y = Gtz.ins (Sc (fv a)) 0 A
      · exact .inr (by rw [c2, ev_ins (ev_Sc u), q])
      · exact .inl (in_L.mpr ⟨f, Y, need_ind.mpr (.inr (.inr ⟨m, c1, c2⟩)), ev_upd Y (fr Y m c1 c2)⟩)

section
variable {δ : 𝔐.N}
theorem pos_dK (h : NFW δ) (p : NxE.Cvo.nLt 0 δ) : NFW (MSep.ns δ Ka) ∧ NxE.Cvo.nLt 0 (MSep.ns δ Ka) := ⟨nf_ns h nf_Ka, pos_l h nf_Ka p⟩
/-- δ, 1 and K are below ω^(δ # K # x). -/
theorem lt_big {x : 𝔐.N} (h : NFW δ) (p : NxE.Cvo.nLt 0 δ) (hx : NFW x) : NxE.Cvo.nLt δ (ow (MSep.ns (MSep.ns δ Ka) x)) ∧ NxE.Cvo.nLt one' (ow (MSep.ns (MSep.ns δ Ka) x)) ∧ NxE.Cvo.nLt Ka (ow (MSep.ns (MSep.ns δ Ka) x)) := by
  obtain ⟨a, b⟩ := pos_dK h p
  have c := nf_ns a hx
  have le {y : 𝔐.N} (hy : NFW y) (l : NxE.Cvo.nLt y (MSep.ns δ Ka)) : NxE.Cvo.nLt y (MSep.ns (MSep.ns δ Ka) x) := by
    rw [show MSep.ns (MSep.ns δ Ka) x = MSep.ns x (MSep.ns δ Ka) from congrArg Subtype.val (NW.nadd_comm ⟨_, a⟩ ⟨x, hx⟩)]
    exact lt_of_lt_of_le (α := NW 𝔐) (a := ⟨y, hy⟩) (b := ⟨_, a⟩) (c := ⟨_, nf_ns hx a⟩) l (NW.le_nadd_right ⟨x, hx⟩ ⟨_, a⟩)
  exact ⟨lt_ow h c (le h (lt_pos' h nf_Ka (cW_left aA_ne))), w_lt nfw_zero c (le nfw_zero b), lt_ow nf_Ka c (le nf_Ka (lt_pos h nf_Ka p))⟩
theorem tT_low {x y : 𝔐.N} (h : NFW δ) (p : NxE.Cvo.nLt 0 δ) (hx : NFW x) (hy : NFW y) (l : NxE.Cvo.nLt x y) :
    NxE.Cvo.nLt (MSep.ns (MSep.ns (ow (MSep.ns (MSep.ns δ Ka) x)) δ) one') (ow (MSep.ns (MSep.ns δ Ka) y)) := by
  have a := (pos_dK h p).1
  have c := nf_ns a hx
  have c' := nf_ns a hy
  obtain ⟨u, v, -⟩ := lt_big h p hy
  exact ns_w (nf_ns (nf_w c) h) nf_one' c' (ns_w (nf_w c) h c' (w_lt c c' (ns_r hx a hy l)) u) v
/-- The notation of `sT` is below that of the leaf. -/
theorem tT_lt (n : 𝔐.N) (h : NFW δ) (p : NxE.Cvo.nLt 0 δ) : NxE.Cvo.nLt (tT δ n) (ow (MSep.ns (MSep.ns δ Ka) Ka)) := by unfold tT tW; exact tT_low h p (nf_pos n).1 nf_Ka (nf_pos n).2
/-- The notation of `sU` is below that of `sW`. -/
theorem tU_lt (n m : 𝔐.N) (h : NFW δ) (p : NxE.Cvo.nLt 0 δ) : NxE.Cvo.nLt (tU δ n m) (tW δ n) := by
  have b := lt_big h p (nf_pos n).1
  have a := nf_ns (pos_dK h p).1 (nf_pos n).1
  unfold tU; split_ifs with c
  · have k : NxE.Cvo.nLt (tT δ m) (tW δ n) := by unfold tT tW; exact tT_low h p (nf_pos m).1 (nf_pos n).1 (by rw [pos_eq c.1, pos_eq c.2.1]; exact c.2.2)
    unfold tW at k ⊢; exact ns_w (nf_tT m h).1 nf_one' a k b.2.1
  · unfold tW; exact ns_w nf_Ka nf_one' a b.2.2 b.2.1
end
/-- **The step at a leaf.** -/
theorem step_L {d : 𝔐.N} (h : Der d) (ρ m X : 𝔐.N) : StH (sL d ρ) ∧ (¬ kd (sL d ρ) = L 0 → StC (sL d ρ) m X (ch m (sL d ρ))) := by
  have H := hdr_L (d := d) (ρ := ρ)
  rw [ch_L]
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨A, a, t, e, rfl⟩ <;>
    simp only [hdL, chL, hd_dn, L_inj, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn, need_ax] at H ⊢ <;> norm_num at H ⊢ <;> obtain ⟨H1, H2, H3⟩ := hdr_tri H
  · obtain ⟨T1, Y, T2, T3⟩ := ftl_spec (ax_true (ρ := ρ) (Gtz.der_ax.mpr (der_ax.mp h))) (ax_short j s t u v)
    refine ⟨.inl ⟨H1, H2 ▸ T1, ?_⟩, fun c => absurd H1 c⟩
    rw [H2, T3]; exact in_L.mpr ⟨T3 ▸ T1.nfls, Y, by rw [need_ax]; exact T2, rfl⟩
  · obtain ⟨hi, -, he⟩ := der_or.mp h
    have o := (nf_dO e he).1
    refine ⟨.inr (.inr (.inl ⟨H1, by rw [H2]; simp [Dj], ?_⟩)), fun _ => ⟨gd_L.mpr he, by rw [tO_L, tO_L, dO_or]; exact lt_one' o, by rw [tg_L, tg_L, dg_or], fun k => ?_⟩⟩
    · rw [H2, ← ev_Or]; exact in_prin (need_or.mpr (.inl rfl)) (.inr (by simp [Dj]))
    · refine (in_leaf (Z := Adf m _) (fun Y m => ?_) k).imp id fun c => ⟨by rw [H1]; simp, c⟩
      by_cases c : Y = open Classical in if i = 0 then A else B
      · right; rw [Adf, H1, H2, H3, if_neg (by simp), if_pos rfl, sub_Or, c]; split_ifs <;> rfl
      · exact .inl ⟨need_or.mpr (.inr ⟨m, c⟩), rfl⟩
  · obtain ⟨-, he, hf⟩ := der_and.mp h
    have o := nf_dO e he
    have o' := nf_dO f hf
    have l := nf_ns o.1 o'.1
    refine ⟨.inr (.inl ⟨H1, by rw [H2]; simp [Cj], ?_⟩), fun _ => ?_⟩
    · rw [H2, ← ev_An]; exact in_prin (need_and.mpr (.inl rfl)) (.inl (by simp [Cj]))
    · by_cases m0 : m = 0
      · rw [if_pos m0]
        refine ⟨gd_L.mpr he, ?_, by rw [tg_L, tg_L, dg_and]; exact le_max_left _ _, fun k => ?_⟩
        · rw [tO_L, tO_L, dO_and]
          refine nlt_tr o.1 l (nf_ns l nf_one') ?_ (lt_one' l)
          have := ns_r nfw_zero o.1 o'.1 o'.2; rwa [ns_zr] at this
        · refine (in_leaf (Z := Adf m _) (fun Y n => ?_) k).imp id fun c => ⟨by rw [H1]; simp, c⟩
          by_cases c : Y = A
          · right; rw [Adf, H1, H2, if_pos rfl, sub_An, if_pos m0, c]
          · exact .inl ⟨need_and.mpr (.inr (.inl ⟨n, c⟩)), rfl⟩
      · rw [if_neg m0]
        refine ⟨gd_L.mpr hf, ?_, by rw [tg_L, tg_L, dg_and]; exact le_max_right _ _, fun k => ?_⟩
        · rw [tO_L, tO_L, dO_and]; exact nlt_tr o'.1 l (nf_ns l nf_one') (lt_pos o.1 o'.1 o.2) (lt_one' l)
        · refine (in_leaf (Z := Adf m _) (fun Y n => ?_) k).imp id fun c => ⟨by rw [H1]; simp, c⟩
          by_cases c : Y = B
          · right; rw [Adf, H1, H2, if_pos rfl, sub_An, if_neg m0, c]
          · exact .inl ⟨need_and.mpr (.inr (.inr ⟨n, c⟩)), rfl⟩
  · obtain ⟨-, ht, he⟩ := der_ex.mp h
    have o := (nf_dO e he).1
    obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) ht
    refine ⟨.inr (.inr (.inl ⟨H1, by rw [H2]; simp [Dj], ?_⟩)), fun _ => ⟨gd_L.mpr he, by rw [tO_L, tO_L, dO_exi]; exact lt_one' o, by rw [tg_L, tg_L, dg_exi], fun k => ?_⟩⟩
    · rw [H2, ← ev_Ex]; exact in_prin (need_exi.mpr (.inl rfl)) (.inr (by simp [Dj]))
    · refine (in_leaf (Z := Adf m _) (fun Y m => ?_) k).imp id fun c => ⟨by rw [H1]; simp, c⟩
      by_cases c : Y = Gtz.ins t 0 A
      · right; rw [Adf, H1, H2, H3, if_neg (by simp), if_pos rfl, sub_Ex, c, ev_ins hv, hv, p1_cst]
      · exact .inl ⟨need_exi.mpr (.inr ⟨m, c⟩), rfl⟩
  · obtain ⟨-, he, hA, fr⟩ := der_all.mp h
    have o := (nf_dO e he).1
    refine ⟨.inr (.inl ⟨H1, by rw [H2]; simp [Cj], ?_⟩), fun _ => ⟨gd_L.mpr he, by rw [tO_L, tO_L, dO_all]; exact lt_one' o, by rw [tg_L, tg_L, dg_all], fun k => ?_⟩⟩
    · rw [H2, ← ev_Al]; exact in_prin (need_all.mpr (.inl rfl)) (.inl (by simp [Cj]))
    · refine (in_leaf (Z := Adf m _) (fun Y n => ?_) k).imp id fun c => ⟨by rw [H1]; simp, c⟩
      by_cases c : Y = Gtz.ins (fv a) 0 A
      · right; rw [Adf, H1, H2, if_pos rfl, sub_Al, c, ev_ins (by rw [ev_fv, get_same]), ev_upd A hA]
      · exact .inl ⟨need_all.mpr (.inr ⟨n, c⟩), ev_upd Y (fr Y n c)⟩
  · obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) (der_ind.mp h).2.1
    obtain ⟨c1, c2, c3, c4⟩ := chn_spec (ρ := ρ) (X := X) h v
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ?_⟩
    rw [hv, p1_cst]
    refine ⟨c1, by rw [tO_L]; exact c2, by rw [tg_L]; exact c3, fun k => .inl ?_⟩
    refine (c4 k).elim id fun c => in_L.mpr ⟨in_nfls c1 k, Gtz.ins t 0 A, need_ind.mpr (.inl rfl), by rw [c, ev_ins hv]⟩
  · obtain ⟨-, he, hf⟩ := der_cut.mp h
    have o := nf_dO e he
    have o' := nf_dO f hf
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_K.mpr ⟨gd_L.mpr he, gd_L.mpr hf⟩, ?_, ?_, fun k => .inl ?_⟩⟩
    · rw [tO_K, tO_L, tO_L, tO_L, dO_cut]; exact lt_one' (nf_ns o.1 o'.1)
    · rw [tg_K, tg_L, tg_L, tg_L, dg_cut, rk_ev]
    · rcases in_K.mp k with ⟨k, c⟩ | ⟨k, c⟩
      · refine (in_leaf (Z := ev ρ C) (fun Y m => ?_) k).resolve_right c
        by_cases c : Y = C; exacts [.inr (by rw [c]), .inl ⟨need_cut.mpr (.inl ⟨m, c⟩), rfl⟩]
      · refine (in_leaf (Z := ng (ev ρ C)) (fun Y m => ?_) k).resolve_right c
        by_cases c : Y = ng C; exacts [.inr (by rw [c, ev_ng]), .inl ⟨need_cut.mpr (.inr ⟨m, c⟩), rfl⟩]
  · obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) (der_ti.mp h).2.1
    have o := (nf_dO e (der_ti.mp h).2.2.1).1
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ?_⟩
    rw [hv, p1_cst]
    refine ⟨gd_T.mpr h, by rw [tO_L, tO_T, dO_ti]; exact tT_lt v o (nf_dO e (der_ti.mp h).2.2.1).2, by rw [tg_L, tg_T], fun k => .inl ?_⟩
    obtain ⟨f, k⟩ := in_T.mp k
    refine in_L.mpr ⟨f, ?_⟩
    rcases k with ⟨Y, m, q⟩ | k
    · exact ⟨Y, need_ti.mpr (.inr (mem_Ga.mp m)), q⟩
    · exact ⟨Gtz.ins t 0 A, need_ti.mpr (.inl rfl), by rw [k, ev_ins hv]⟩

/-! ### The step at the nodes for transfinite induction -/

section
variable {A a t d : 𝔐.N}
theorem cj_HF (ρ A n : 𝔐.N) : Cj (HF ρ A n) := by unfold HF; exact .inr (by simp)
theorem dj_OF (ρ A n m : 𝔐.N) : Dj (OF ρ A n m) := by unfold OF; exact .inl (by simp)
theorem sub_HF (ρ A n m : 𝔐.N) : Sub (HF ρ A n) m = OF ρ A n m := by unfold HF OF NL; rw [sub_Al, num_Or, num_ng]
/-- Γ, A(n). -/
theorem step_T (h : Der (dTi A a t d)) (ρ n m X : 𝔐.N) : StH (sT (dTi A a t d) ρ n) ∧ (¬ kd (sT (dTi A a t d) ρ n) = L 0 → StC (sT (dTi A a t d) ρ n) m X (ch m (sT (dTi A a t d) ρ n))) := by
  obtain ⟨-, -, hd, hA, fr⟩ := der_ti.mp h
  have o := nf_dO d hd
  obtain ⟨H1, -, -⟩ := hdr_tri (hdr_TT (d := dTi A a t d) (ρ := ρ) n)
  rw [ch_T, q1_dn, q2_dn, q4_dn]
  refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_K.mpr ⟨gd_W.mpr h, gd_L.mpr hd⟩, ?_, ?_, fun k => .inl (in_T.mpr ?_)⟩⟩
  · rw [tO_K, tO_W, tO_L, tO_T]; unfold tT; exact lt_one' (nf_ns (nf_tW n o.1) o.1)
  · rw [tg_K, tg_W, tg_L, tg_T, dg_ti, rk_HF (a := a)]; exact max_le (max_le le_rfl (le_max_left _ _)) (le_max_right _ _)
  · rcases in_K.mp k with ⟨k, c⟩ | ⟨k, c⟩
    · obtain ⟨f, k⟩ := in_W.mp k; exact ⟨f, .inl (k.resolve_right c)⟩
    · obtain ⟨f, Y, m, rfl⟩ := in_L.mp k
      have u : ev (upd ρ a n) (fv a) = cst n := by rw [ev_fv, get_same]
      have q := ev_upd (ρ := ρ) (m := n) A hA
      refine ⟨f, ?_⟩
      by_cases c1 : Y = ng (hyp A (fv a))
      · refine absurd ?_ c
        rw [c1, ev_ng, ev_hyp u]; unfold HF; rw [q, ev_LC]
      by_cases c2 : Y = Gtz.ins (fv a) 0 A
      · exact .inr (by rw [c2, ev_ins u, q])
      · exact .inl ⟨Y, mem_Ga.mpr ⟨m, c1, c2⟩, ev_upd Y (fr Y m c1 c2)⟩
/-- Γ, ∀y(Λ(y,n) → A(y)). -/
theorem step_W (h : Der (dTi A a t d)) (ρ n m X : 𝔐.N) : StH (sW (dTi A a t d) ρ n) ∧ (¬ kd (sW (dTi A a t d) ρ n) = L 0 → StC (sW (dTi A a t d) ρ n) m X (ch m (sW (dTi A a t d) ρ n))) := by
  have o := nf_dO d (der_ti.mp h).2.2.1
  obtain ⟨H1, H2, -⟩ := hdr_tri (hdr_W (d := dTi A a t d) (ρ := ρ) n)
  rw [q1_dn] at H2
  rw [ch_W]
  refine ⟨.inr (.inl ⟨H1, H2 ▸ cj_HF _ _ _, ?_⟩), fun _ => ⟨gd_U.mpr h, ?_, by rw [tg_U, tg_W], fun k => ?_⟩⟩
  · rw [H2]; exact in_W.mpr ⟨cj_nfls (.inl (cj_HF _ _ _)), .inr rfl⟩
  · have := tU_lt n m o.1 o.2; rw [tO_U, tO_W]; unfold tU at this; exact this
  · obtain ⟨f, k⟩ := in_U.mp k
    refine k.elim (fun k => .inl (in_W.mpr ⟨f, .inl k⟩)) fun k => .inr ⟨by rw [H1]; simp, ?_⟩
    rw [Adf, if_pos H1, H2, sub_HF, k]
/-- Γ, Λ(m,n) → A(m). -/
theorem step_U (h : Der (dTi A a t d)) (ρ n m' m X : 𝔐.N) : StH (sU (dTi A a t d) ρ n m') ∧ (¬ kd (sU (dTi A a t d) ρ n m') = L 0 → StC (sU (dTi A a t d) ρ n m') m X (ch m (sU (dTi A a t d) ρ n m'))) := by
  have o := nf_dO d (der_ti.mp h).2.2.1
  obtain ⟨H1, H2, H3⟩ := hdr_tri (hdr_U (d := dTi A a t d) (ρ := ρ) n m')
  rw [q1_dn] at H2
  have nz : ¬ kd (sU (dTi A a t d) ρ n m') = L 3 := by rw [H1]; simp
  have F : Adf m (sU (dTi A a t d) ρ n m') = Sub (OF ρ A n m') (open Classical in if Lam m' n then 1 else 0) := by rw [Adf, if_neg (by rw [H1]; simp), if_pos H1, H2, H3]
  rw [ch_U]
  refine ⟨.inr (.inr (.inl ⟨H1, H2 ▸ dj_OF _ _ _ _, ?_⟩)), fun _ => ?_⟩
  · rw [H2]; exact in_U.mpr ⟨cj_nfls (.inr (dj_OF _ _ _ _)), .inr rfl⟩
  by_cases c : Lam m' n
  · rw [if_pos c] at F ⊢
    refine ⟨gd_T.mpr h, by rw [tO_T, tO_U, if_pos c]; exact lt_one' (nf_tT m' o.1).1, by rw [tg_U, tg_T], fun k => ?_⟩
    obtain ⟨f, k⟩ := in_T.mp k
    refine k.elim (fun k => .inl (in_U.mpr ⟨f, .inl k⟩)) fun k => .inr ⟨nz, ?_⟩
    rw [F, k]; unfold OF; rw [sub_Or, if_neg one_ne]
  · rw [if_neg c] at F ⊢
    refine ⟨gd_N.mpr c, by rw [tO_N, tO_U, if_neg c]; exact lt_one' nf_Ka, by rw [tg_N]; exact zero_le, fun k => .inr ⟨nz, ?_⟩⟩
    rw [F, (in_N.mp k).2]; unfold OF; rw [sub_Or, if_pos rfl]
/-- ¬Λ(m,n). -/
theorem step_N {m' n : 𝔐.N} (h : ¬ Lam m' n) (ρ m X : 𝔐.N) : StH (sN ρ m' n) ∧ (¬ kd (sN ρ m' n) = L 0 → StC (sN ρ m' n) m X (ch m (sN ρ m' n))) := by
  obtain ⟨H1, H2, -⟩ := hdr_tri (hdr_N (ρ := ρ) m' n)
  obtain ⟨a, b, c, e⟩ := fq_spec h ρ m X
  rw [ch_N]
  refine ⟨.inr (.inl ⟨H1, H2 ▸ NL_cj _ _ _, ?_⟩), fun _ => ⟨a, by rw [tO_N]; exact e, by rw [c]; exact zero_le, fun k => .inr ⟨by rw [H1]; simp, ?_⟩⟩⟩
  · rw [H2]; exact in_N.mpr ⟨cj_nfls (.inl (NL_cj _ _ _)), rfl⟩
  · rw [Adf, if_pos H1, H2]; exact b k
end
/-! ### The step at a tree -/

/-- **The step**: the last rule of T is correct, and its premises are smaller. -/
theorem step (T : 𝔐.N) : ∀ m X, Gd T → StH T ∧ (¬ kd T = L 0 → StC T m X (ch m T)) := by
  refine strong3 (R := fun T m X => Gd T → StH T ∧ (¬ kd T = L 0 → StC T m X (ch m T))) (by gdd [sig_gd.ap1, sig_StH.ap1, fn_kd.app1, fn_ch.app2, sig_StC]) (fun T ih m X h => ?_) T
  rcases gd_cases h with ⟨d, ρ, rfl⟩ | ⟨U, rfl⟩ | ⟨C, T, U, rfl⟩ | ⟨A, a, t, d, ρ, n, hd, rfl | rfl | ⟨m', rfl⟩⟩ | ⟨ρ, m', n, rfl, k⟩
  rotate_left 3
  · exact step_T hd ρ n m X
  · exact step_W hd ρ n m X
  · exact step_U hd ρ n m' m X
  · exact step_N k ρ m X
  · exact step_L (gd_L.mp h) ρ m X
  · have hU := gd_R.mp h
    have i (m X : 𝔐.N) := ih U (lt_R U) m X hU
    have oU := (nf_tO U hU).1
    have H := hdr_R (T := U)
    rw [ch_R]
    by_cases c : kd U = L 4
    · -- a cut becomes a cut on a formula of smaller rank
      rw [if_pos c] at H ⊢
      obtain ⟨H1, -, -⟩ := hdr_tri H
      have nz : ¬ kd U = L 0 := by rw [c]; exact one_ne' (by norm_num)
      have r : rk (pr U) < tg U := by
        rcases (i 0 0).1 with h | h | h | h | h
        exacts [absurd h.1 nz, absurd (c.symm.trans h.1) (one_ne' (by norm_num)), absurd (c.symm.trans h.1) (one_ne' (by norm_num)), absurd (c.symm.trans h) (one_ne' (by norm_num)), h.2]
      obtain ⟨a1, a2, a3, a4⟩ := (i 0 X).2 nz
      obtain ⟨b1, b2, b3, b4⟩ := (i 1 X).2 nz
      have g {x : 𝔐.N} (l : x ≤ tg U) : pd x ≤ pd (tg U) := by
        rcases zero_or_succ x with e | ⟨y, e⟩
        · rw [e, pd_zero]; exact zero_le
        · rcases zero_or_succ (tg U) with e' | ⟨z, e'⟩
          · rw [e, e'] at l; exact absurd (l.antisymm zero_le) (succ_ne_zero _)
          · rw [e, e'] at l ⊢; rw [pd_succ, pd_succ]; exact le_of_add_le_add_right l
      refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_K.mpr ⟨gd_R.mpr a1, gd_R.mpr b1⟩, ?_, ?_, fun k => .inl ?_⟩⟩
      · rw [tO_K, tO_R, tO_R, tO_R]
        exact ns_w (nf_w (nf_tO _ a1).1) (nf_w (nf_tO _ b1).1) oU (w_lt (nf_tO _ a1).1 oU a2) (w_lt (nf_tO _ b1).1 oU b2)
      · rw [tg_K, tg_R, tg_R, tg_R]
        refine max_le (max_le (g a3) (g b3)) ?_
        rcases zero_or_succ (tg U) with e | ⟨z, e⟩
        · rw [e] at r; exact absurd r (not_lt_zero _)
        · rw [e] at r ⊢; rw [pd_succ]; exact (lt_succ_le _ _).mp r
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
        refine ⟨gd_R.mpr a1, by rw [tO_R, tO_R]; exact w_lt (nf_tO _ a1).1 oU a2, ?_, fun k => ?_⟩
        · rw [tg_R, tg_R]
          rcases zero_or_succ (tg (ch m U)) with e | ⟨y, e⟩
          · rw [e, pd_zero]; exact zero_le
          · rcases zero_or_succ (tg U) with e' | ⟨z, e'⟩
            · rw [e, e'] at a3; exact absurd (a3.antisymm zero_le) (succ_ne_zero _)
            · rw [e, e'] at a3 ⊢; rw [pd_succ, pd_succ]; exact le_of_add_le_add_right a3
        · rw [in_R, H1, A]; exact a4 (in_R.mp k)
  · obtain ⟨hT, hU⟩ := gd_K.mp h
    have i (m X : 𝔐.N) := ih T (lt_K C T U).1 m X hT
    have j (m X : 𝔐.N) := ih U (lt_K C T U).2 m X hU
    have oT := nf_tO T hT
    have oU := nf_tO U hU
    have H := hdr_K (C := C) (T := T) (U := U)
    -- the premises, for a premise e of T and for a premise e of U
    have left {m m' e : 𝔐.N} (a : StC T m X e) (R : In T X ∨ (¬ kd T = L 3 ∧ X = Adf m T) → X ≠ C → In (sK C T U) X ∨ (¬ kd (sK C T U) = L 3 ∧ X = Adf m' (sK C T U))) :
        StC (sK C T U) m' X (sK C e U) := by
      obtain ⟨a1, a2, a3, a4⟩ := a
      refine ⟨gd_K.mpr ⟨a1, hU⟩, by rw [tO_K, tO_K]; exact ns_l (nf_tO _ a1).1 oU.1 oT.1 a2, by rw [tg_K, tg_K]; exact max_le_max (max_le_max a3 le_rfl) le_rfl, fun k => ?_⟩
      rcases in_K.mp k with ⟨k, n⟩ | k
      exacts [R (a4 k) n, .inl (in_K.mpr (.inr k))]
    have right {m m' e : 𝔐.N} (a : StC U m X e) (R : In U X ∨ (¬ kd U = L 3 ∧ X = Adf m U) → X ≠ ng C → In (sK C T U) X ∨ (¬ kd (sK C T U) = L 3 ∧ X = Adf m' (sK C T U))) :
        StC (sK C T U) m' X (sK C T e) := by
      obtain ⟨a1, a2, a3, a4⟩ := a
      refine ⟨gd_K.mpr ⟨hT, a1⟩, by rw [tO_K, tO_K]; exact ns_r (nf_tO _ a1).1 oT.1 oU.1 a2, by rw [tg_K, tg_K]; exact max_le_max (max_le_max le_rfl a3) le_rfl, fun k => ?_⟩
      rcases in_K.mp k with k | ⟨k, n⟩
      exacts [.inl (in_K.mpr (.inl k)), R (a4 k) n]
    have gT : tg T ≤ tg (sK C T U) := by rw [tg_K]; exact (le_max_left _ _).trans (le_max_left _ _)
    have gU : tg U ≤ tg (sK C T U) := by rw [tg_K]; exact (le_max_right _ _).trans (le_max_left _ _)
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
        exact ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨hU, by rw [tO_K]; exact lt_pos oT.1 oU.1 oT.2, gU, fun k => .inl (in_K.mpr (.inr ⟨k, fun e => in_nfls hU k (e ▸ t.ng)⟩))⟩⟩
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
          · rw [H2, tg_K]; exact (rk_sub cd _).trans_le (le_max_right _ _)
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
              .inr (.inr (.inl ⟨h.1, h.2.1, in_K.mpr (.inr ⟨h.2.2, n (.inr (.inr h.1))⟩)⟩)), .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr ⟨h.1, h.2.trans_le gU⟩)))]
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
          .inr (.inr (.inl ⟨h.1, h.2.1, in_K.mpr (.inl ⟨h.2.2, n (.inr (.inr h.1))⟩)⟩)), .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr ⟨h.1, h.2.trans_le gT⟩)))]
      · rw [H1] at nz
        exact left ((i m X).2 nz) fun k n => k.imp (fun k => in_K.mpr (.inl ⟨k, n⟩)) fun k => ⟨H1 ▸ k.1, A ▸ k.2⟩

/-- **The step for the empty end sequent**: without a formula and with rank bound 0 the last rule is a repetition. -/
theorem step_empty {T : 𝔐.N} (h : Gd T) (e : ∀ X, ¬ In T X) (g : tg T = 0) : Gd (ch 0 T) ∧ (∀ X, ¬ In (ch 0 T) X) ∧ tg (ch 0 T) = 0 ∧ NxE.Cvo.nLt (tO (ch 0 T)) (tO T) := by
  have k : kd T = L 3 := by
    rcases (step T 0 0 h).1 with h | h | h | h | h
    exacts [absurd h.2.2 (e _), absurd h.2.2 (e _), absurd h.2.2 (e _), h, absurd (g ▸ h.2) (not_lt_zero _)]
  have s X := (step T 0 X h).2 (by rw [k]; exact one_ne' (by norm_num))
  exact ⟨(s 0).1, fun X c => ((s X).2.2.2 c).elim (e X) fun c => c.1 k, le_antisymm (g ▸ (s 0).2.2.1) zero_le, (s 0).2.1⟩

/-! ### No derivation of the empty sequent -/

/-- **If no sequence of notations of N descends, then no derivation of PAT with the rule TI along N₀ has the empty end sequent**, in every model of RCA₀. -/
theorem con_of_next (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NFW (f.val n)) ∧ ∀ n, NxE.Cvo.nLt (f.val (n + 1)) (f.val n)) : ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := by
  rintro ⟨d, hd, h0⟩
  -- lower the rank bound to 0
  obtain ⟨R, hR, R0, Rs⟩ := Gtz.iter_ex (𝔐 := 𝔐) (G := sR) (by ddd) (sL d 0)
  have r (n X : 𝔐.N) : Gd (R n) ∧ ¬ In (R n) X ∧ (n ≤ dg d → tg (R n) + n = dg d) := by
    refine strong1 (R := fun n => Gd (R n) ∧ ¬ In (R n) X ∧ (n ≤ dg d → tg (R n) + n = dg d)) (by gdd [sig_gd.ap1, sig_in.ap2, fn_tg.app1, hR.app1]) (fun n ih => ?_) n
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · rw [R0]; exact ⟨gd_L.mpr hd, fun k => by obtain ⟨-, Y, m, -⟩ := in_L.mp k; rw [h0] at m; exact mem_nil m, fun _ => by rw [tg_L, _root_.add_zero]⟩
    · obtain ⟨a, b, c⟩ := ih n (lt_succ_self n)
      rw [Rs]
      refine ⟨gd_R.mpr a, fun k => b (in_R.mp k), fun l => ?_⟩
      have c := c ((lt_succ_self n).le.trans l)
      rcases zero_or_succ (tg (R n)) with e | ⟨z, e⟩
      · rw [e, _root_.zero_add] at c; exact absurd ((lt_succ_self n).trans_le (l.trans c.symm.le)) (lt_irrefl _)
      · rw [tg_R, e, pd_succ, ← c, e, add_assoc, add_comm 1 n]
  have g0 : tg (R (dg d)) = 0 := by
    have := (r (dg d) 0).2.2 le_rfl
    exact add_right_cancel (this.trans (_root_.zero_add _).symm)
  -- the sequence of the reductions
  obtain ⟨F, hF, F0, Fs⟩ := Gtz.iter_ex (𝔐 := 𝔐) (G := ch 0) (fn_ch.app2 (.const 0) (.var 0)) (R (dg d))
  have p (n : 𝔐.N) : ∀ X, Gd (F n) ∧ ¬ In (F n) X ∧ tg (F n) = 0 := by
    refine strong2 (R := fun n X => Gd (F n) ∧ ¬ In (F n) X ∧ tg (F n) = 0) (by gdd [sig_gd.ap1, sig_in.ap2, fn_tg.app1, hF.app1]) (fun n ih X => ?_) n
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · rw [F0]; exact ⟨(r _ X).1, (r _ X).2.1, g0⟩
    · have i := ih n (lt_succ_self n)
      obtain ⟨a, b, c, -⟩ := step_empty (i 0).1 (fun X => (i X).2.1) (i 0).2.2
      rw [Fs]; exact ⟨a, b X, c⟩
  have f : IsFun (relSet fun n y : 𝔐.N => y = tO (F n)) := ⟨relSet_mem (by rdd [fn_tO.app1, hF.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have v (n : 𝔐.N) : f.val n = tO (F n) := (mem_relSet (R := fun n y : 𝔐.N => y = tO (F n))).mp (f.pair_val n)
  refine w ⟨_, f, fun n => by rw [v]; exact (nf_tO _ (p n 0).1).1, fun n => ?_⟩
  rw [v, v, Fs]; exact (step_empty (p n 0).1 (fun X => (p n X).2.1) (p n 0).2.2).2.2.2
end LogicUnity.CrossRepo.WeakBase.MSep
#print axioms LogicUnity.CrossRepo.WeakBase.MSep.con_of_next
