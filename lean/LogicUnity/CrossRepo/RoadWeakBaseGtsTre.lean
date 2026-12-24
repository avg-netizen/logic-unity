import LogicUnity.CrossRepo.RoadWeakBaseGtsDrv
import LogicUnity.CrossRepo.RoadWeakBaseGtsSum

/-!
# WEAK BASE, the system S: closed trees, their end sequents and notations, in every model of RCA₀

* **Upper trees** (`Gd false T`): `sL d ρ`, the derivation d with the values of ρ; `sR T`, "lower the bound by one"; `sK C T U`, a cut on C; `sI C`, with the end sequent C, ¬C, for an evaluated closed C without quantifiers over sets;
  `sJ C m`, its premise, with the end sequent C_m, ¬C. Their bound `tb false T` is for the heights `sh` of the quantifiers over sets.
* **Lower trees** (`Gd true T`): `sE U` for an upper tree U with bound 0; `sR T`; `sK C T U` with `sh C = 0`. Their bound `tb true T` is for the ranks `fr`.
* `In T X`: X is in the end sequent of T; false closed literals are left out (`in_nfls`).
* `dO d`, `tO T`: the notation of a derivation and of a tree. The set axiom has ω, `sI C` has 2·fr C + 1, `sR T` has ω^(o(T)+1), **`sE T` has ε_(o(T)+1)**. `vn_dO`, `vn_tO`: it is a normal form and not 0.
* `Cj P`, `Dj P`: the formulas with an infinitary rule for "and" and for "or"; `Sub P n`: the part number n. For ∀X F and ∃X F the parts are F(B) for all values B.
* `Cc e b P`: the cut on P is allowed below the bound b. `cc_sub`: the parts of C are allowed below the rank of C.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The parts of a formula -/

/-- P is a conjunction, ∀x F, ∀X F or a closed t ∈ {x : A}. -/
def Cj (P : 𝔐.N) : Prop := P = An (p1 P) (p2 P) ∨ P = Al (p1 P) ∨ P = As (p1 P) ∨ (P = El (p1 P) (p2 P) ∧ Cl 0 0 P)
/-- P is a disjunction, ∃x F, ∃X F or a closed t ∉ {x : A}. -/
def Dj (P : 𝔐.N) : Prop := P = Or' (p1 P) (p2 P) ∨ P = Ex' (p1 P) ∨ P = Es (p1 P) ∨ (P = Nl (p1 P) (p2 P) ∧ Cl 0 0 P)
section
variable {F : (Fin n → 𝔐.N) → 𝔐.N}
theorem sig_cj (h : Fn F) : Sig0 𝔐 fun v => Cj (F v) := by unfold Cj; gdd [(sig_w _).ap3]
theorem sig_dj (h : Fn F) : Sig0 𝔐 fun v => Dj (F v) := by unfold Dj; gdd [(sig_w _).ap3]
end
open Classical in
/-- **The part number n of the formula P.** -/
noncomputable def Sub (P n : 𝔐.N) : 𝔐.N :=
  if hd P = L 8 ∨ hd P = L 9 then (if n = 0 then p1 P else p2 P) else if hd P = L 10 ∨ hd P = L 11 then rep false (cst n) 0 (p1 P)
  else if hd P = L 17 ∨ hd P = L 18 then rep true (nrm n) 0 (p1 P) else if hd P = L 15 then rep false (p1 P) 0 (p1 (p2 P)) else ng (rep false (p1 P) 0 (p1 (p2 P)))
theorem fn_Sub : Fn fun v : Fin 2 → 𝔐.N => Sub (v 0) (v 1) := by unfold Sub; gdd [(fn_rep _).app3, fn_nrm.app1, fn_ng.app1]
section
variable {A B F P t n : 𝔐.N}
@[simp] theorem sub_An : Sub (An A B) n = open Classical in if n = 0 then A else B := by simp [Sub]
@[simp] theorem sub_Or : Sub (Or' A B) n = open Classical in if n = 0 then A else B := by simp [Sub]
@[simp] theorem sub_Al : Sub (Al F) n = rep false (cst n) 0 F := by simp [Sub]
@[simp] theorem sub_Ex : Sub (Ex' F) n = rep false (cst n) 0 F := by simp [Sub]
@[simp] theorem sub_As : Sub (As F) n = rep true (nrm n) 0 F := by simp [Sub]
@[simp] theorem sub_Es : Sub (Es F) n = rep true (nrm n) 0 F := by simp [Sub]
@[simp] theorem sub_El : Sub (El t (Cm A)) n = rep false t 0 A := by simp [Sub]
@[simp] theorem sub_Nl : Sub (Nl t (Cm A)) n = ng (rep false t 0 A) := by simp [Sub]
/-- A closed evaluated t ∈ X. -/
theorem cl_mem {X : 𝔐.N} (h : Cl 0 0 (El t X)) : ∃ a A, t = cst a ∧ X = Cm A ∧ sh A = 0 ∧ Cl 1 0 A := by
  obtain ⟨h1, h2⟩ := w_El.mp h
  obtain ⟨A, h⟩ := Vs.lab h2
  exact ⟨_, A, ct_closed h1, h⟩
theorem cl_nmem {X : 𝔐.N} (h : Cl 0 0 (Nl t X)) : ∃ a A, t = cst a ∧ X = Cm A ∧ sh A = 0 ∧ Cl 1 0 A := cl_mem (w_El.mpr (w_Nl.mp h))
theorem cl_mem_iff {a : 𝔐.N} : Cl 0 0 (El (cst a) (Cm A)) ↔ sh A = 0 ∧ Cl 1 0 A := w_El.trans (by rw [sw_Cm, _root_.zero_add]; exact and_iff_right ct_cst)
theorem cl_nmem_iff {a : 𝔐.N} : Cl 0 0 (Nl (cst a) (Cm A)) ↔ sh A = 0 ∧ Cl 1 0 A := w_Nl.trans (by rw [sw_Cm, _root_.zero_add]; exact and_iff_right ct_cst)
theorem cl_part (n : 𝔐.N) (h : Cl 1 0 A) : Cl 0 0 (rep false (cst n) 0 A) := cl_inst n (by rwa [_root_.zero_add])
/-- The shapes, with names. -/
theorem cj_cases (h : Cj P) : (∃ A B, P = An A B) ∨ (∃ F, P = Al F) ∨ (∃ F, P = As F) ∨ ∃ a A, P = El (cst a) (Cm A) ∧ sh A = 0 ∧ Cl 1 0 A := by
  rcases h with h | h | h | ⟨h, k⟩
  · exact .inl ⟨_, _, h⟩
  · exact .inr (.inl ⟨_, h⟩)
  · exact .inr (.inr (.inl ⟨_, h⟩))
  · rw [h] at k; obtain ⟨a, A, e, e', k⟩ := cl_mem k; rw [e, e'] at h; exact .inr (.inr (.inr ⟨a, A, h, k⟩))
theorem dj_cases (h : Dj P) : (∃ A B, P = Or' A B) ∨ (∃ F, P = Ex' F) ∨ (∃ F, P = Es F) ∨ ∃ a A, P = Nl (cst a) (Cm A) ∧ sh A = 0 ∧ Cl 1 0 A := by
  rcases h with h | h | h | ⟨h, k⟩
  · exact .inl ⟨_, _, h⟩
  · exact .inr (.inl ⟨_, h⟩)
  · exact .inr (.inr (.inl ⟨_, h⟩))
  · rw [h] at k; obtain ⟨a, A, e, e', k⟩ := cl_nmem k; rw [e, e'] at h; exact .inr (.inr (.inr ⟨a, A, h, k⟩))
theorem cj_An : Cj (An A B) := .inl (by simp)
theorem cj_Al : Cj (Al F) := .inr (.inl (by simp))
theorem cj_As : Cj (As F) := .inr (.inr (.inl (by simp)))
theorem cj_El (h : Cl 0 0 (El t F)) : Cj (El t F) := .inr (.inr (.inr ⟨by simp, h⟩))
theorem dj_Or : Dj (Or' A B) := .inl (by simp)
theorem dj_Ex : Dj (Ex' F) := .inr (.inl (by simp))
theorem dj_Es : Dj (Es F) := .inr (.inr (.inl (by simp)))
theorem dj_Nl (h : Cl 0 0 (Nl t F)) : Dj (Nl t F) := .inr (.inr (.inr ⟨by simp, h⟩))
theorem cj_dj (h : Cj P) : ¬ Dj P := by rcases cj_cases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, -⟩ <;> (rw [h]; simp [Dj])
theorem Cj.ng (h : Cj P) : Dj (ng P) := by
  rcases cj_cases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, k⟩ <;> rw [h]
  exacts [by rw [ng_An]; exact dj_Or, by rw [ng_Al]; exact dj_Ex, by rw [ng_As]; exact dj_Es, by rw [ng_El]; exact dj_Nl (cl_nmem_iff.mpr k)]
theorem Dj.ng (h : Dj P) : Cj (ng P) := by
  rcases dj_cases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, k⟩ <;> rw [h]
  exacts [by rw [ng_Or]; exact cj_An, by rw [ng_Ex]; exact cj_Al, by rw [ng_Es]; exact cj_As, by rw [ng_Nl]; exact cj_El (cl_mem_iff.mpr k)]
theorem cj_lab (h : Cj P ∨ Dj P) : ∃ j : ℕ, hd P = L j ∧ 8 ≤ j := by
  rcases h with h | h
  · rcases cj_cases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, -⟩ <;> rw [h] <;> exact ⟨_, hd_nd _ _ _, by norm_num⟩
  · rcases dj_cases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, -⟩ <;> rw [h] <;> exact ⟨_, hd_nd _ _ _, by norm_num⟩
theorem cj_nfls (h : Cj P ∨ Dj P) : ¬ Fls P := by obtain ⟨j, e, l⟩ := cj_lab h; exact nfls_hd e (by omega)
theorem cj_ntru (h : Cj P ∨ Dj P) : ¬ Tru P := by
  obtain ⟨j, e, l⟩ := cj_lab h
  rintro (⟨k, -⟩ | ⟨k, -⟩) <;> (rw [k, hd_nd, L_inj] at e; omega)
theorem ng_nrm (n : 𝔐.N) : ng (nrm n) = 0 ∧ sh (nrm n) = 0 := by obtain ⟨A, h, -⟩ := (vs_nrm n).lab; rw [h]; exact ⟨ng_lab (hd_nd _ _ _) (by norm_num), sh_Cm _⟩
/-- **The part of the negation is the negation of the part.** -/
theorem sub_ng (h : Cj P ∨ Dj P) (n : 𝔐.N) : Sub (ng P) n = ng (Sub P n) := by
  have c (a : 𝔐.N) : ng (cst a) = 0 := ng_lab (hd_nd _ _ _) (by norm_num)
  rcases h with h | h
  · rcases cj_cases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, -⟩ <;> rw [h]
    · rw [ng_An, sub_Or, sub_An]; split_ifs <;> rfl
    · rw [ng_Al, sub_Ex, sub_Al, rep_ng (c _)]
    · rw [ng_As, sub_Es, sub_As, rep_ng (ng_nrm _).1]
    · rw [ng_El, sub_Nl, sub_El]
  · rcases dj_cases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨a, A, h, -, k⟩ <;> rw [h]
    · rw [ng_Or, sub_An, sub_Or]; split_ifs <;> rfl
    · rw [ng_Ex, sub_Al, sub_Ex, rep_ng (c _)]
    · rw [ng_Es, sub_As, sub_Es, rep_ng (ng_nrm _).1]
    · rw [ng_Nl, sub_El, sub_Nl, (w_ng _ _ _ (cl_part a k)).2.1]
theorem pd_up (n : 𝔐.N) : pd (up n) = n := by unfold up; split_ifs with h; exacts [by rw [h, pd_zero], pd_succ n]
/-- **The parts of a formula have a smaller height of quantifiers over sets**, or both have 0; for ∀X F and ∃X F also, for each value. -/
theorem sh_sub (h : Cj P ∨ Dj P) (n : 𝔐.N) : sh (Sub P n) ≤ pd (sh P) := by
  rcases h with h | h
  · rcases cj_cases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, k, -⟩ <;> rw [h]
    · rw [sub_An, sh_An, pd_up]; split_ifs; exacts [le_max_left _ _, le_max_right _ _]
    · rw [sub_Al, sh_Al, pd_up, sh_rep (sh_cst _)]
    · rw [sub_As, sh_As, pd_succ, sh_rep (ng_nrm _).2]
    · rw [sub_El, sh_rep (sh_cst _), k]; exact zero_le
  · rcases dj_cases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨a, _, h, k, k'⟩ <;> rw [h]
    · rw [sub_Or, sh_Or, pd_up]; split_ifs; exacts [le_max_left _ _, le_max_right _ _]
    · rw [sub_Ex, sh_Ex, pd_up, sh_rep (sh_cst _)]
    · rw [sub_Es, sh_Es, pd_succ, sh_rep (ng_nrm _).2]
    · rw [sub_Nl, (w_ng _ _ _ (cl_part a k')).2.2.1, sh_rep (sh_cst _), k]; exact zero_le
/-- **Without quantifiers over sets the parts have a smaller rank.** -/
theorem fr_sub (h : Cj P ∨ Dj P) (s : sh P = 0) (n : 𝔐.N) : fr (Sub P n) < fr P := by
  have l {x y z : 𝔐.N} (h : z = x ∨ z = y) : z < max x y + 1 := (lt_succ_le _ _).mpr (h.elim (fun h => h ▸ le_max_left _ _) fun h => h ▸ le_max_right _ _)
  have c (a : 𝔐.N) : fr (cst a) = 0 := fr_lab (hd_nd _ _ _) (by norm_num)
  rcases h with h | h
  · rcases cj_cases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, -⟩ <;> rw [h] at s ⊢
    · rw [sub_An, fr_An]; split_ifs; exacts [l (.inl rfl), l (.inr rfl)]
    · rw [sub_Al, fr_Al, fr_rep (c _)]; exact lt_succ_self _
    · rw [sh_As] at s; exact absurd s (succ_ne_zero _)
    · rw [sub_El, fr_El, fr_Cm, fr_rep (c _)]; exact lt_succ_self _
  · rcases dj_cases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨a, _, h, -, k'⟩ <;> rw [h] at s ⊢
    · rw [sub_Or, fr_Or]; split_ifs; exacts [l (.inl rfl), l (.inr rfl)]
    · rw [sub_Ex, fr_Ex, fr_rep (c _)]; exact lt_succ_self _
    · rw [sh_Es] at s; exact absurd s (succ_ne_zero _)
    · rw [sub_Nl, fr_Nl, fr_Cm, (w_ng _ _ _ (cl_part a k')).2.2.2, fr_rep (c _)]; exact lt_succ_self _
/-- Evaluated closed formulas without quantifiers over sets: a literal, or with parts of the same sort. -/
theorem cl_cases (h : Cl 0 0 P) (s : sh P = 0) : Tru P ∨ Tru (ng P) ∨ ((Cj P ∨ Dj P) ∧ ∀ n, Cl 0 0 (Sub P n)) := by
  rcases w_iff.mp h with ⟨c, w1, w2⟩ | ⟨c, -⟩ | ⟨c, w1, w2⟩ | ⟨c, w1⟩ | ⟨c, -⟩
  · have e1 := ct_closed w1; have e2 := ct_closed w2
    rcases c with c | c <;> rw [e1, e2] at c <;> rw [c]
    · rw [ng_Eq, tru_Eq, tru_Ne]; exact (em _).imp id .inl
    · rw [ng_Ne, tru_Eq, tru_Ne]; exact (em _).elim (fun h => .inr (.inl h)) .inl
  · rcases c with c | c <;> rw [c] at h ⊢
    · obtain ⟨a, A, e, e', -, k⟩ := cl_mem h
      refine .inr (.inr ⟨.inl (cj_El h), fun n => ?_⟩); rw [e, e', sub_El]; exact cl_part a k
    · obtain ⟨a, A, e, e', -, k⟩ := cl_nmem h
      refine .inr (.inr ⟨.inr (dj_Nl h), fun n => ?_⟩); rw [e, e', sub_Nl]; exact (w_ng _ _ _ (cl_part a k)).1
  · refine .inr (.inr ?_)
    rcases c with c | c <;> rw [c]
    · exact ⟨.inl cj_An, fun n => by rw [sub_An]; split_ifs; exacts [w1, w2]⟩
    · exact ⟨.inr dj_Or, fun n => by rw [sub_Or]; split_ifs; exacts [w1, w2]⟩
  · refine .inr (.inr ?_)
    rcases c with c | c <;> rw [c]
    · exact ⟨.inl cj_Al, fun n => by rw [sub_Al]; exact cl_inst n w1⟩
    · exact ⟨.inr dj_Ex, fun n => by rw [sub_Ex]; exact cl_inst n w1⟩
  · rcases c with c | c <;> rw [c] at s
    · rw [sh_As] at s; exact absurd s (succ_ne_zero _)
    · rw [sh_Es] at s; exact absurd s (succ_ne_zero _)
end

/-! ### The notation and the bound of a derivation -/

/-- One step of the two recursions. -/
noncomputable def dOT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 then one' else if hd x = L 7 then vom else if hd x = L 2 ∨ hd x = L 6 then vS (vs (N (q4 x)) (N (q5 x))) else if hd x = L 5 then vw (vs (N (q4 x)) (N (q5 x))) else vS (N (q4 x))
noncomputable def dhT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 ∨ hd x = L 7 then 0 else if hd x = L 2 then max (N (q4 x)) (N (q5 x)) else if hd x = L 5 ∨ hd x = L 6 then max (max (N (q4 x)) (N (q5 x))) (sh (q1 x)) else N (q4 x)
theorem dO_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = dOT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => dOT (fun y => ent s y) x) (by unfold dOT one' vom one'; ddd [fn_vs.app2, fn_vS.app1, fn_vw.app1, Fn.tv])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold dOT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
theorem dh_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = dhT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => dhT (fun y => ent s y) x) (by unfold dhT; ddd [Fn.max, fn_sh.app1])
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
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ | ⟨s, t, X, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨F, T, e, rfl⟩ | ⟨F, a, e, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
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

/-- The rank of a formula: for upper trees `sh`, for lower trees `fr`. -/
noncomputable def rk' (e : Bool) (C : 𝔐.N) : 𝔐.N := if e then fr C else sh C
theorem fn_rk' (e : Bool) : Fn fun v : Fin 1 → 𝔐.N => rk' e (v 0) := by cases e <;> [exact fn_sh; exact fn_fr]
noncomputable def tbT (e : Bool) (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 1 then pd (N (q4 x)) else if hd x = L 2 then max (max (N (q4 x)) (N (q5 x))) (rk' e (q1 x)) else if hd x = L 0 then dh (q4 x) else 0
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
def BU (x : 𝔐.N) : Prop := (x = sL (q4 x) (q5 x) ∧ Der (q4 x)) ∨ (x = sI (q1 x) ∧ Cl 0 0 (q1 x) ∧ sh (q1 x) = 0) ∨ (x = sJ (q1 x) (q2 x) ∧ Cl 0 0 (q1 x) ∧ sh (q1 x) = 0 ∧ Cj (q1 x))
theorem sig_BU : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => BU (v 0) := by unfold BU; ddd [sig_der.ap1, (sig_w _).ap3, fn_sh.app1, sig_cj]
/-- Upper trees. -/
def GUp (T : 𝔐.N) : Prop := (gd_ex false sig_BU (by simp [BU])).choose T
theorem sig_GU : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => GUp (v 0) := (gd_ex false sig_BU (by simp [BU])).choose_spec.1
def BL (x : 𝔐.N) : Prop := x = sE (q4 x) ∧ GUp (q4 x) ∧ tb false (q4 x) = 0
theorem sig_BL : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => BL (v 0) := by unfold BL; ddd [sig_GU.ap1, (fn_tb _).app1]
def GLo (T : 𝔐.N) : Prop := (gd_ex true sig_BL (by simp [BL])).choose T
/-- **T is a closed tree**: an upper one (e = false), or a lower one (e = true). -/
def Gd (e : Bool) (T : 𝔐.N) : Prop := if e then GLo T else GUp T
theorem sig_gd (e : Bool) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Gd e (v 0) := by cases e <;> [exact sig_GU; exact (gd_ex true sig_BL (by simp [BL])).choose_spec.1]
theorem gu_iff {T : 𝔐.N} : Gd false T ↔ GdT false BU (Gd false) T := (gd_ex false sig_BU (by simp [BU])).choose_spec.2 T
theorem gl_iff {T : 𝔐.N} : Gd true T ↔ GdT true BL (Gd true) T := (gd_ex true sig_BL (by simp [BL])).choose_spec.2 T

def InT (D : 𝔐.N → 𝔐.N → Prop) (X x : 𝔐.N) : Prop :=
  (hd x = L 0 ∧ ¬ Fls X ∧ ∃ Y, Y < need (q4 x) ∧ Mem Y (need (q4 x)) ∧ X = ev (q5 x) Y) ∨ ((hd x = L 1 ∨ hd x = L 3) ∧ D X (q4 x)) ∨ (hd x = L 2 ∧ (D X (q4 x) ∧ ¬ X = q1 x ∨ D X (q5 x) ∧ ¬ X = ng (q1 x))) ∨
  (hd x = L 4 ∧ ¬ Fls X ∧ (X = q1 x ∨ X = ng (q1 x))) ∨ (hd x = L 5 ∧ ¬ Fls X ∧ (X = Sub (q1 x) (q2 x) ∨ X = ng (q1 x)))
set_option maxHeartbeats 1000000 in
theorem in_ex : ∃ R : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) ∧ ∀ X x, x ≠ 0 → (R X x ↔ InT R X x) := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun X _ x s => InT (fun X y => ent s (pair X (pair 0 y)) = 1) X x) (by unfold InT; ddd [sig_fls, sig_mem.ap2, fn_need.app1, fn_ev.app2, fn_ng.app1, fn_Sub.app2])
  refine ⟨fun X x => R X 0 x, hR.ap3 (.var 0) (.const 0) (.var 1), fun X x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e X 0 x
  beta_reduce; rw [h]
  unfold InT; beta_reduce; rw [val _ _ zero_le (q4_lt x0), val _ _ zero_le (q5_lt x0)]
/-- **X is in the end sequent of T.** -/
def In (T X : 𝔐.N) : Prop := in_ex.choose X T
theorem sig_in : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => In (v 0) (v 1) := in_ex.choose_spec.1.ap2 (.var 1) (.var 0)
theorem in_iff {T X : 𝔐.N} (x0 : T ≠ 0) : In T X ↔ InT (fun X T => In T X) X T := in_ex.choose_spec.2 X T x0

/-- 2·fr C, and 2·fr C + 1. -/
noncomputable def f2 (C : 𝔐.N) : 𝔐.N := fr C + fr C
noncomputable def f3 (C : 𝔐.N) : 𝔐.N := f2 C + 1
theorem fn_f2 : Fn fun v : Fin 1 → 𝔐.N => f2 (v 0) := by unfold f2; rdd [fn_fr.app1]
theorem fn_f3 : Fn fun v : Fin 1 → 𝔐.N => f3 (v 0) := by unfold f3; rdd [fn_f2.app1]
noncomputable def tOT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 then dO (q4 x) else if hd x = L 1 then vw (N (q4 x)) else if hd x = L 2 then vs (N (q4 x)) (N (q5 x)) else if hd x = L 3 then ve (N (q4 x)) else if hd x = L 4 then vk (f3 (q1 x)) else vk (f2 (q1 x))
attribute [local irreducible] vw ve vk vs f2 f3 in
theorem tO_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = tOT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => tOT (fun y => ent s y) x) (by unfold tOT; ddd [fn_vs.app2, fn_vw.app1, fn_ve.app1, fn_vk.app1, fn_f2.app1, fn_f3.app1, fn_dO.app1])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold tOT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
/-- **The notation of the tree T.** -/
noncomputable def tO (T : 𝔐.N) : 𝔐.N := tO_ex.choose T
theorem fn_tO : Fn fun v : Fin 1 → 𝔐.N => tO (v 0) := tO_ex.choose_spec.1
theorem tO_def {x : 𝔐.N} (x0 : x ≠ 0) : tO x = tOT tO x := tO_ex.choose_spec.2 x x0
section
variable {e : Bool} {d ρ T U C X m : 𝔐.N}
@[simp] theorem gd_L : Gd false (sL d ρ) ↔ Der d := by rw [gu_iff]; simp [GdT, BU]
@[simp] theorem gd_I : Gd false (sI C) ↔ Cl 0 0 C ∧ sh C = 0 := by rw [gu_iff]; simp [GdT, BU]
@[simp] theorem gd_J : Gd false (sJ C m) ↔ Cl 0 0 C ∧ sh C = 0 ∧ Cj C := by rw [gu_iff]; simp [GdT, BU]
/-- **`sE` takes an upper tree with bound 0.** -/
@[simp] theorem gd_E : Gd true (sE T) ↔ Gd false T ∧ tb false T = 0 := by rw [gl_iff]; simp only [GdT, BL, dn_inj, q4_dn, q5_dn, q1_dn]; norm_num; exact fun _ => Iff.rfl
@[simp] theorem gd_R : Gd e (sR T) ↔ Gd e T := by cases e <;> [rw [gu_iff]; rw [gl_iff]] <;> simp [GdT, BU, BL]
/-- A cut; in a lower tree only on a formula without quantifiers over sets. -/
@[simp] theorem gd_K : Gd e (sK C T U) ↔ (sh C = 0 ∨ e = false) ∧ Gd e T ∧ Gd e U := by cases e <;> [rw [gu_iff]; rw [gl_iff]] <;> simp [GdT, BU, BL]
theorem gu_cases (h : Gd false T) : (∃ d ρ, T = sL d ρ) ∨ (∃ C, T = sI C) ∨ (∃ C m, T = sJ C m) ∨ (∃ U, T = sR U) ∨ ∃ C U V, T = sK C U V := by
  rcases gu_iff.mp h with (h | h | h) | h | h
  exacts [.inl ⟨_, _, h.1⟩, .inr (.inl ⟨_, h.1⟩), .inr (.inr (.inl ⟨_, _, h.1⟩)), .inr (.inr (.inr (.inl ⟨_, h.1⟩))), .inr (.inr (.inr (.inr ⟨_, _, _, h.1⟩)))]
theorem gl_cases (h : Gd true T) : (∃ U, T = sE U) ∨ (∃ U, T = sR U) ∨ ∃ C U V, T = sK C U V := by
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
    (j : e = false → ∀ C m, Cl 0 0 C → sh C = 0 → Cj C → ∀ x y, R (sJ C m) x y) (E : e = true → ∀ U, Gd false U → tb false U = 0 → ∀ x y, R (sE U) x y) (r : ∀ U, Gd e U → (∀ x y, R U x y) → ∀ x y, R (sR U) x y)
    (k : ∀ C U V, (sh C = 0 ∨ e = false) → Gd e U → Gd e V → (∀ x y, R U x y) → (∀ x y, R V x y) → ∀ x y, R (sK C U V) x y) : ∀ T, Gd e T → ∀ x y, R T x y := by
  have q := strong3 (R := fun T x y => Gd e T → R T x y) (by gdd [(sig_gd _).ap1, h.ap3]) fun T ih x y h => ?_
  · exact fun T h x y => q T x y h
  have r' {U : 𝔐.N} (e' : T = sR U) : R T x y := by subst e'; exact r U (gd_R.mp h) (fun x y => ih U (lt_R U) x y (gd_R.mp h)) x y
  have k' {C U V : 𝔐.N} (e' : T = sK C U V) : R T x y := by
    subst e'; obtain ⟨c, a, b⟩ := gd_K.mp h; exact k C U V c a b (fun x y => ih U (lt_K C U V).1 x y a) (fun x y => ih V (lt_K C U V).2 x y b) x y
  cases e
  · rcases gu_cases h with ⟨d, ρ, rfl⟩ | ⟨C, rfl⟩ | ⟨C, m, rfl⟩ | ⟨U, e'⟩ | ⟨C, U, V, e'⟩
    · exact l rfl d ρ (gd_L.mp h) x y
    · obtain ⟨a, b⟩ := gd_I.mp h; exact i rfl C a b x y
    · obtain ⟨a, b, c⟩ := gd_J.mp h; exact j rfl C m a b c x y
    · exact r' e'
    · exact k' e'
  · rcases gl_cases h with ⟨U, rfl⟩ | ⟨U, e'⟩ | ⟨C, U, V, e'⟩
    · obtain ⟨a, b⟩ := gd_E.mp h; exact E rfl U a b x y
    · exact r' e'
    · exact k' e'
/-- Induction on trees. -/
theorem tree_ind {R : 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => R (v 0)) (l : e = false → ∀ d ρ, Der d → R (sL d ρ)) (i : e = false → ∀ C, Cl 0 0 C → sh C = 0 → R (sI C)) (j : e = false → ∀ C m, Cl 0 0 C → sh C = 0 → Cj C → R (sJ C m))
    (E : e = true → ∀ U, Gd false U → tb false U = 0 → R (sE U)) (r : ∀ U, Gd e U → R U → R (sR U)) (k : ∀ C U V, (sh C = 0 ∨ e = false) → Gd e U → Gd e V → R U → R V → R (sK C U V)) (T : 𝔐.N) (hT : Gd e T) : R T :=
  tree_ind3 (R := fun T _ _ => R T) (h.ap1 (.var 0)) (fun a b c d _ _ => l a b c d) (fun a b c d _ _ => i a b c d) (fun a b c d f g _ _ => j a b c d f g) (fun a b c d _ _ => E a b c d) (fun a b c _ _ => r a b (c 0 0)) (fun a b c d f g h h' _ _ => k a b c d f g (h 0 0) (h' 0 0)) T hT 0 0
theorem pos_K {a b : 𝔐.N} (h : Vn a ∧ vLt 0 a) (k : Vn b ∧ vLt 0 b) : Vn (vs a b) ∧ vLt 0 (vs a b) := ⟨vn_vs h.1 k.1, vLt_le h.2 (le_vs h.1 k.1)⟩
/-- The rank of a formula with an infinitary rule is not 0. -/
theorem fr_pos {P : 𝔐.N} (h : Cj P ∨ Dj P) (s : sh P = 0) : 0 < fr P := zero_le.trans_lt (fr_sub h s 0)
theorem vk_pos {n : 𝔐.N} (h : 0 < n) : Vn (vk n) ∧ vLt 0 (vk n) := ⟨(vn_vk n).1, by have := vk_lt h; rwa [vk_zero] at this⟩
/-- **The notation of a tree is a normal form, and not 0.** -/
theorem vn_tO : ∀ T : 𝔐.N, Gd e T → Vn (tO T) ∧ vLt 0 (tO T) := by
  have K {e : Bool} (E : e = true → ∀ U : 𝔐.N, Gd false U → tb false U = 0 → Vn (tO (sE U)) ∧ vLt 0 (tO (sE U))) : ∀ T : 𝔐.N, Gd e T → Vn (tO T) ∧ vLt 0 (tO T) := by
    refine tree_ind (R := fun T => Vn (tO T) ∧ vLt 0 (tO T)) (by gdd [sig_vn.ap1, fn_tO.app1, sig_vLt.ap2]) ?_ ?_ ?_ E ?_ ?_
    · intro _ d ρ h; rw [tO_L]; exact vn_dO d h
    · intro _ C _ _; rw [tO_I]; exact vk_pos (zero_le.trans_lt (lt_succ_self _))
    · intro _ C m _ s c; rw [tO_J]; exact vk_pos ((fr_pos (.inl c) s).trans_le le_self_add)
    · intro U _ i; rw [tO_R]; exact ⟨vn_vw i.1, pos_vw _⟩
    · intro C U V _ _ _ i k; rw [tO_K]; exact pos_K i k
  refine K fun _ U h _ => ?_
  rw [tO_E]; exact ⟨vn_ve (K (e := false) (fun h => by cases h) U h).1, pos_ve _⟩
/-- **No false closed literal is in the end sequent of a tree.** -/
theorem in_nfls {T X : 𝔐.N} : Gd e T → In T X → ¬ Fls X := by
  have K {e : Bool} (E : e = true → ∀ U : 𝔐.N, Gd false U → tb false U = 0 → In (sE U) X → ¬ Fls X) : ∀ T : 𝔐.N, Gd e T → In T X → ¬ Fls X := by
    refine tree_ind (R := fun T => In T X → ¬ Fls X) (by gdd [sig_in.ap2, sig_fls]) ?_ ?_ ?_ E ?_ ?_
    · intro _ d ρ _ k; exact (in_L.mp k).1
    · intro _ C _ _ k; exact (in_I.mp k).1
    · intro _ C m _ _ _ k; exact (in_J.mp k).1
    · intro U _ i k; exact i (in_R.mp k)
    · intro C U V _ _ _ i i' k; exact (in_K.mp k).elim (fun k => i k.1) fun k => i' k.1
  exact K (fun _ U h _ k => K (e := false) (fun h => by cases h) U h (in_E.mp k)) T
end
end LogicUnity.CrossRepo.WeakBase.Gts
