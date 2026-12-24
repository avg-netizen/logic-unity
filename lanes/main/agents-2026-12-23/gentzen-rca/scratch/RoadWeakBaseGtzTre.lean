import RoadWeakBaseGtzDrv
import LogicUnity.CrossRepo.RoadWeakBaseGtzSum

/-!
# WEAK BASE, the system PAT: closed trees, their end sequents and notations, in every model of RCA₀

* Closed trees: `sL d ρ`, the derivation d of PAT with the numbers of the assignment ρ for its free variables; `sR T`, "lower the cut rank by one"; `sK C T U`, a cut on the evaluated formula C. `Gd T`: T is such a tree.
* `In T X`: X is in the end sequent of T. At a leaf these are the values of the formulas in `need d`, without the false closed literals. **`in_nfls`**: no false closed literal is in the end sequent of a tree.
* `dO d`, `tO T`: the notation below ε₀ of a derivation and of a tree; `nf_dO`, `nf_tO`: it is a normal form and not 0. `dg d`, `tg T`: the bound for the ranks of the cuts.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gtz
open LogicUnity.CrossRepo.WeakBase RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Notations, on codes -/

section
variable {a b c d : 𝔐.N}
theorem ns_l (ha : NF a) (hb : NF b) (hc : NF c) (h : nLt a c) : nLt (ns a b) (ns c b) := NT.nadd_lt_left (a := ⟨a, ha⟩) (c := ⟨c, hc⟩) h ⟨b, hb⟩
theorem ns_r (ha : NF a) (hb : NF b) (hc : NF c) (h : nLt a c) : nLt (ns b a) (ns b c) := NT.nadd_lt_right (a := ⟨a, ha⟩) (c := ⟨c, hc⟩) h ⟨b, hb⟩
theorem nlt_tr (ha : NF a) (hb : NF b) (hc : NF c) (h : nLt a b) (k : nLt b c) : nLt a c := @lt_trans (NT 𝔐) _ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ h k
theorem ns_w (ha : NF a) (hb : NF b) (hc : NF c) (h : nLt a (om c 0 0)) (k : nLt b (om c 0 0)) : nLt (ns a b) (om c 0 0) := NT.nadd_lt_pw (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) h k
theorem nf_w (hc : NF c) : NF (om c 0 0) := nf_om.mpr ⟨hc, nf_zero, .inl rfl⟩
theorem w_lt (ha : NF a) (hb : NF b) (h : nLt a b) : nLt (om a 0 0) (om b 0 0) := NT.pw_lt (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) h
/-- The summands of γ are below ω^γ. -/
theorem lt_w (ha : NF a) (hb : NF b) : nLt a (om (ns a b) 0 0) ∧ nLt b (om (ns a b) 0 0) :=
  ⟨(NT.le_nadd_left ⟨a, ha⟩ ⟨b, hb⟩).trans_lt (NT.lt_pw (NT.nadd ⟨a, ha⟩ ⟨b, hb⟩)), (NT.le_nadd_right ⟨a, ha⟩ ⟨b, hb⟩).trans_lt (NT.lt_pw (NT.nadd ⟨a, ha⟩ ⟨b, hb⟩))⟩
/-- The notation of 1. -/
def one' : 𝔐.N := om 0 0 0
theorem nf_one' : NF (one' : 𝔐.N) := nf_w nf_zero
theorem zero_lt_om (e n r : 𝔐.N) : nLt 0 (om e n r) := by rcases cN_zero (om e n r) with h | h; exacts [absurd h.2 (om_ne _ _ _), h.1]
theorem lt_one' (ha : NF a) : nLt a (ns a one') := by have := ns_r nf_zero ha nf_one' (zero_lt_om _ _ _); rwa [ns_zr] at this
theorem lt_pos (ha : NF a) (hb : NF b) (h : nLt 0 a) : nLt b (ns a b) := NT.lt_nadd_pos ⟨a, ha⟩ ⟨b, hb⟩ h
theorem pos_l (ha : NF a) (hb : NF b) (h : nLt 0 a) : nLt 0 (ns a b) := NT.nadd_pos (a := ⟨a, ha⟩) h ⟨b, hb⟩
end
theorem _root_.LogicUnity.CrossRepo.WeakBase.Fn.max {F G : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn F) (k : Fn G) : Fn fun v => Max.max (F v) (G v) := by simp only [max_def]; rdd

/-! ### The notation and the rank bound of a derivation -/

/-- One step of the two recursions. -/
noncomputable def dOT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 then one' else if hd x = L 2 ∨ hd x = L 6 then ns (ns (N (q4 x)) (N (q5 x))) one' else if hd x = L 5 then om (ns (N (q4 x)) (N (q5 x))) 0 0 else ns (N (q4 x)) one'
noncomputable def dgT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 then 0 else if hd x = L 2 then max (N (q4 x)) (N (q5 x)) else if hd x = L 5 ∨ hd x = L 6 then max (max (N (q4 x)) (N (q5 x))) (rk (q1 x)) else N (q4 x)
theorem dO_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = dOT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => dOT (fun y => ent s y) x) (by unfold dOT one'; ddd [fn_ns.app2, Fn.om])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold dOT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
theorem dg_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = dgT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => dgT (fun y => ent s y) x) (by unfold dgT; ddd [Fn.max, fn_rk.app1])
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
@[simp] theorem dO_or : dO (dOr i A B d) = ns (dO d) one' := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_and : dO (dAnd A B d e) = ns (ns (dO d) (dO e)) one' := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_exi : dO (dEx A t d) = ns (dO d) one' := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_all : dO (dAl A a d) = ns (dO d) one' := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_ind : dO (dInd A a t d e) = om (ns (dO d) (dO e)) 0 0 := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dO_cut : dO (dCut C d e) = ns (ns (dO d) (dO e)) one' := by rw [dO_def (dn_ne _ _ _ _ _ _), dOT]; simp
@[simp] theorem dg_or : dg (dOr i A B d) = dg d := by rw [dg_def (dn_ne _ _ _ _ _ _), dgT]; simp
@[simp] theorem dg_and : dg (dAnd A B d e) = max (dg d) (dg e) := by rw [dg_def (dn_ne _ _ _ _ _ _), dgT]; simp
@[simp] theorem dg_exi : dg (dEx A t d) = dg d := by rw [dg_def (dn_ne _ _ _ _ _ _), dgT]; simp
@[simp] theorem dg_all : dg (dAl A a d) = dg d := by rw [dg_def (dn_ne _ _ _ _ _ _), dgT]; simp
@[simp] theorem dg_ind : dg (dInd A a t d e) = max (max (dg d) (dg e)) (rk A) := by rw [dg_def (dn_ne _ _ _ _ _ _), dgT]; simp
@[simp] theorem dg_cut : dg (dCut C d e) = max (max (dg d) (dg e)) (rk C) := by rw [dg_def (dn_ne _ _ _ _ _ _), dgT]; simp
end
theorem nf_dO (d : 𝔐.N) : Der d → NF (dO d) ∧ nLt 0 (dO d) := by
  refine strong1 (R := fun d => Der d → NF (dO d) ∧ nLt 0 (dO d)) (by gdd [sig_der.ap1, sig_nf.ap1, fn_dO.app1, sig_nLt.ap2]) (fun d ih h => ?_) d
  have d0 : d ≠ 0 := by rintro rfl; exact derT_zero (der_iff.mp h)
  have i4 := ih _ (q4_lt d0)
  have i5 := ih _ (q5_lt d0)
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ <;> simp only [q4_dn, q5_dn] at i4 i5
  · rw [dO_ax]; exact ⟨nf_one', zero_lt_om _ _ _⟩
  · have i := i4 (der_or.mp h).2.2; rw [dO_or]; exact ⟨nf_ns i.1 nf_one', pos_l i.1 nf_one' i.2⟩
  · have i := i4 (der_and.mp h).2.1; have k := i5 (der_and.mp h).2.2; rw [dO_and]; have l := nf_ns i.1 k.1; exact ⟨nf_ns l nf_one', pos_l l nf_one' (pos_l i.1 k.1 i.2)⟩
  · have i := i4 (der_ex.mp h).2.2; rw [dO_exi]; exact ⟨nf_ns i.1 nf_one', pos_l i.1 nf_one' i.2⟩
  · have i := i4 (der_all.mp h).2.1; rw [dO_all]; exact ⟨nf_ns i.1 nf_one', pos_l i.1 nf_one' i.2⟩
  · have i := i4 (der_ind.mp h).2.2.1; have k := i5 (der_ind.mp h).2.2.2.1; rw [dO_ind]; exact ⟨nf_w (nf_ns i.1 k.1), zero_lt_om _ _ _⟩
  · have i := i4 (der_cut.mp h).2.1; have k := i5 (der_cut.mp h).2.2; rw [dO_cut]; have l := nf_ns i.1 k.1; exact ⟨nf_ns l nf_one', pos_l l nf_one' (pos_l i.1 k.1 i.2)⟩

/-! ### Closed trees -/

/-- The derivation d with the numbers of ρ for its free variables. -/
abbrev sL (d ρ : 𝔐.N) : 𝔐.N := dn 0 0 0 0 d ρ
/-- "Lower the cut rank by one." -/
abbrev sR (T : 𝔐.N) : 𝔐.N := dn 1 0 0 0 T 0
/-- The cut on the evaluated formula C. -/
abbrev sK (C T U : 𝔐.N) : 𝔐.N := dn 2 C 0 0 T U

def GdT (D : 𝔐.N → Prop) (x : 𝔐.N) : Prop := (x = sL (q4 x) (q5 x) ∧ Der (q4 x)) ∨ (x = sR (q4 x) ∧ D (q4 x)) ∨ (x = sK (q1 x) (q4 x) (q5 x) ∧ D (q4 x) ∧ D (q5 x))
theorem gd_ex : ∃ R : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => R (v 0)) ∧ ∀ x, R x ↔ GdT R x := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun _ _ x s => GdT (fun y => ent s (pair 0 (pair 0 y)) = 1) x) (by unfold GdT; ddd [sig_der.ap1])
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
  (hd x = L 0 ∧ ¬ Fls X ∧ ∃ Y, Y < need (q4 x) ∧ Mem Y (need (q4 x)) ∧ X = ev (q5 x) Y) ∨ (hd x = L 1 ∧ D X (q4 x)) ∨ (hd x = L 2 ∧ (D X (q4 x) ∧ ¬ X = q1 x ∨ D X (q5 x) ∧ ¬ X = ng (q1 x)))
theorem in_ex : ∃ R : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) ∧ ∀ X x, x ≠ 0 → (R X x ↔ InT R X x) := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun X _ x s => InT (fun X y => ent s (pair X (pair 0 y)) = 1) X x) (by unfold InT; ddd [sig_fls, sig_mem.ap2, fn_need.app1, fn_ev.app2, fn_ng.app1])
  refine ⟨fun X x => R X 0 x, hR.ap3 (.var 0) (.const 0) (.var 1), fun X x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e X 0 x
  beta_reduce; rw [h]
  unfold InT; beta_reduce; rw [val _ _ zero_le (q4_lt x0), val _ _ zero_le (q5_lt x0)]
/-- **X is in the end sequent of T.** -/
def In (T X : 𝔐.N) : Prop := in_ex.choose X T
theorem sig_in : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => In (v 0) (v 1) := in_ex.choose_spec.1.ap2 (.var 1) (.var 0)
theorem in_iff {T X : 𝔐.N} (x0 : T ≠ 0) : In T X ↔ InT (fun X T => In T X) X T := in_ex.choose_spec.2 X T x0

noncomputable def tOT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in if hd x = L 0 then dO (q4 x) else if hd x = L 1 then om (N (q4 x)) 0 0 else ns (N (q4 x)) (N (q5 x))
noncomputable def tgT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in if hd x = L 0 then dg (q4 x) else if hd x = L 1 then pd (N (q4 x)) else max (max (N (q4 x)) (N (q5 x))) (rk (q1 x))
theorem tO_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = tOT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => tOT (fun y => ent s y) x) (by unfold tOT; ddd [fn_ns.app2, Fn.om, fn_dO.app1])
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
variable {d ρ T U C X : 𝔐.N}
@[simp] theorem gd_L : Gd (sL d ρ) ↔ Der d := by rw [gd_iff]; simp [GdT]
@[simp] theorem gd_R : Gd (sR T) ↔ Gd T := by rw [gd_iff]; simp [GdT]
@[simp] theorem gd_K : Gd (sK C T U) ↔ Gd T ∧ Gd U := by rw [gd_iff]; simp [GdT]
theorem gd_cases (h : Gd T) : (∃ d ρ, T = sL d ρ) ∨ (∃ U, T = sR U) ∨ ∃ C U V, T = sK C U V := by
  rcases gd_iff.mp h with h | h | h
  exacts [.inl ⟨_, _, h.1⟩, .inr (.inl ⟨_, h.1⟩), .inr (.inr ⟨_, _, _, h.1⟩)]
theorem in_L : In (sL d ρ) X ↔ ¬ Fls X ∧ ∃ Y, Mem Y (need d) ∧ X = ev ρ Y := by
  rw [in_iff (dn_ne _ _ _ _ _ _)]; simp only [InT, hd_dn, L_inj, q4_dn, q5_dn]; norm_num
  exact fun _ => ⟨fun ⟨Y, _, h⟩ => ⟨Y, h⟩, fun ⟨Y, h⟩ => ⟨Y, mem_lt h.1, h⟩⟩
theorem in_R : In (sR T) X ↔ In T X := by rw [in_iff (dn_ne _ _ _ _ _ _)]; simp [InT]
theorem in_K : In (sK C T U) X ↔ In T X ∧ X ≠ C ∨ In U X ∧ X ≠ ng C := by rw [in_iff (dn_ne _ _ _ _ _ _)]; simp [InT]
@[simp] theorem tO_L : tO (sL d ρ) = dO d := by rw [tO, tO_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tOT]; simp
@[simp] theorem tO_R : tO (sR T) = om (tO T) 0 0 := by rw [tO, tO_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tOT]; simp [tO]
@[simp] theorem tO_K : tO (sK C T U) = ns (tO T) (tO U) := by rw [tO, tO_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tOT]; simp [tO]
@[simp] theorem tg_L : tg (sL d ρ) = dg d := by rw [tg, tg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tgT]; simp
@[simp] theorem tg_R : tg (sR T) = pd (tg T) := by rw [tg, tg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tgT]; simp [tg]
@[simp] theorem tg_K : tg (sK C T U) = max (max (tg T) (tg U)) (rk C) := by rw [tg, tg_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), tgT]; simp [tg]
theorem lt_R (T : 𝔐.N) : T < sR T := by simpa using q4_lt (dn_ne 1 0 0 0 T 0)
theorem lt_K (C T U : 𝔐.N) : T < sK C T U ∧ U < sK C T U := ⟨by simpa using q4_lt (dn_ne 2 C 0 0 T U), by simpa using q5_lt (dn_ne 2 C 0 0 T U)⟩
end
theorem nf_tO (T : 𝔐.N) : Gd T → NF (tO T) ∧ nLt 0 (tO T) := by
  refine strong1 (R := fun d => Gd d → NF (tO d) ∧ nLt 0 (tO d)) (by gdd [sig_gd.ap1, sig_nf.ap1, fn_tO.app1, sig_nLt.ap2]) (fun T ih h => ?_) T
  rcases gd_cases h with ⟨d, ρ, rfl⟩ | ⟨U, rfl⟩ | ⟨C, U, V, rfl⟩
  · rw [tO_L]; exact nf_dO d (gd_L.mp h)
  · have i := ih U (lt_R U) (gd_R.mp h)
    rw [tO_R]; exact ⟨nf_w i.1, zero_lt_om _ _ _⟩
  · have i := ih U (lt_K C U V).1 (gd_K.mp h).1
    have k := ih V (lt_K C U V).2 (gd_K.mp h).2
    rw [tO_K]; exact ⟨nf_ns i.1 k.1, pos_l i.1 k.1 i.2⟩
/-- **No false closed literal is in the end sequent of a tree.** -/
theorem in_nfls {T X : 𝔐.N} : Gd T → In T X → ¬ Fls X := by
  refine strong2 (R := fun T X => Gd T → In T X → ¬ Fls X) (by gdd [sig_gd.ap1, sig_in.ap2, sig_fls]) (fun T ih X h k => ?_) T X
  rcases gd_cases h with ⟨d, ρ, rfl⟩ | ⟨U, rfl⟩ | ⟨C, U, V, rfl⟩
  · exact (in_L.mp k).1
  · exact ih U (lt_R U) X (gd_R.mp h) (in_R.mp k)
  · rcases in_K.mp k with k | k
    · exact ih U (lt_K C U V).1 X (gd_K.mp h).1 k.1
    · exact ih V (lt_K C U V).2 X (gd_K.mp h).2 k.1
end LogicUnity.CrossRepo.WeakBase.Gtz
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.in_nfls
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.nf_tO
