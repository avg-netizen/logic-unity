import RoadWeakBaseGtzTrm

/-!
# WEAK BASE: the system PAT and its derivations as codes, in every model of RCA₀

A derivation is a tree of rule nodes that carry their formulas and terms, but no sequents. The end sequent `need d` is computed from the leaves down: the principal formula of the last rule, together with the end sequents of
the premises without the formulas that the rule uses up. d derives the finite set Γ of formulas iff `Der d` and every member of `need d` is in Γ.

* `Mem X l`, `rem X l`: membership in a list, the list without X.
* `axl j s t u v`: the axiom number j, a list of literals. The twelve axioms:
  s=t, s≠t | s=s | s≠t, s≠u, t=u | s≠t, Ss=St | s≠t, u≠v, s+u=t+v | s≠t, u≠v, s·u=t·v | Ss≠0 | Ss≠St, s=t | t+0=t | t+Su=S(t+u) | t·0=0 | t·Su=t·u+t.
* The rules: `dOr`, `dAnd`, `dEx`, `dAl`, `dInd` (induction for all formulas), `dCut`. `need_ax`, …, `need_cut`: the end sequent of each node.
* **`der_ax`, `der_or`, `der_and`, `der_ex`, `der_all`, `der_ind`, `der_cut`: what `Der` says at each node**; `der_cases`: there are no others. `Fresh a A l`: the variable a occurs neither in A nor in a member of l.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gtz
open LogicUnity.CrossRepo.WeakBase RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Lists as finite sets -/

theorem mem_ex : ∃ R : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) ∧ ∀ X l, R X l ↔ l ≠ 0 ∧ (X = hd l ∨ R X (tl l)) := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun X _ l s => l ≠ 0 ∧ (X = hd l ∨ ent s (pair X (pair 0 (tl l))) = 1)) (by simp only [ne_eq]; gdd)
  refine ⟨fun X l => R X 0 l, hR.ap3 (.var 0) (.const 0) (.var 1), fun X l => ?_⟩
  obtain ⟨s, h, val⟩ := e X 0 l
  beta_reduce; rw [h]
  exact and_congr_right fun l0 => by rw [val _ _ zero_le (tl_lt l0)]
/-- **X is an entry of the list l.** -/
def Mem (X l : 𝔐.N) : Prop := mem_ex.choose X l
theorem sig_mem : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Mem (v 0) (v 1) := mem_ex.choose_spec.1
theorem mem_iff {X l : 𝔐.N} : Mem X l ↔ l ≠ 0 ∧ (X = hd l ∨ Mem X (tl l)) := mem_ex.choose_spec.2 X l
@[simp] theorem mem_nil {X : 𝔐.N} : ¬ Mem X 0 := fun h => (mem_iff.mp h).1 rfl
@[simp] theorem mem_cons {X Y l : 𝔐.N} : Mem X (cons Y l) ↔ X = Y ∨ Mem X l := by rw [mem_iff, hd_cons, tl_cons]; exact and_iff_right (cons_ne _ _)
/-- The list 0 is the only one without entries. -/
theorem nil_iff {l : 𝔐.N} : l = 0 ↔ ∀ X, ¬ Mem X l := ⟨fun h _ => h ▸ mem_nil, fun h => by_contra fun l0 => h _ (mem_iff.mpr ⟨l0, .inl rfl⟩)⟩
theorem mem_lt {X l : 𝔐.N} : Mem X l → X < l := by
  refine strong1 (R := fun l => Mem X l → X < l) (by gdd [sig_mem.ap2]) (fun l ih h => ?_) l
  obtain ⟨l0, h | h⟩ := mem_iff.mp h
  · rw [h]; exact hd_lt l0
  · exact (ih _ (tl_lt l0) h).trans (tl_lt l0)
/-- Induction on lists. -/
theorem list_ind {R : 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => R (v 0)) (z : R 0) (s : ∀ l, l ≠ 0 → R (tl l) → R l) (l : 𝔐.N) : R l :=
  strong1 h (fun l ih => by by_cases l0 : l = 0; exacts [l0 ▸ z, s l l0 (ih _ (tl_lt l0))]) l

theorem app_def {l k : 𝔐.N} (l0 : l ≠ 0) : app l k = cons (hd l) (app (tl l) k) := by rw [app, app_ex.choose_spec.2, if_neg l0]; rfl
@[simp] theorem mem_app {X l k : 𝔐.N} : Mem X (app l k) ↔ Mem X l ∨ Mem X k := by
  refine list_ind (R := fun l => Mem X (app l k) ↔ Mem X l ∨ Mem X k) (by gdd [sig_mem.ap2, fn_app.app2]) (by simp) (fun l l0 ih => ?_) l
  rw [app_def l0, mem_cons, ih, mem_iff (l := l), and_iff_right l0, or_assoc]

open Classical in
theorem rem_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ X l, F X l = if l = 0 then 0 else if hd l = X then F X (tl l) else cons (hd l) (F X (tl l)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun X l s => if l = 0 then 0 else if hd l = X then ent s (pair X (tl l)) else cons (hd l) (ent s (pair X (tl l)))) (by gdd)
  refine ⟨F, hF, fun X l => ?_⟩
  obtain ⟨s, h, val⟩ := e X l
  rw [h]
  by_cases l0 : l = 0
  · simp [l0]
  rw [val _ _ (add_lt_add_right (tl_lt l0) X)]
/-- **The list l without X.** -/
noncomputable def rem (X l : 𝔐.N) : 𝔐.N := rem_ex.choose X l
theorem fn_rem : Fn fun v : Fin 2 → 𝔐.N => rem (v 0) (v 1) := rem_ex.choose_spec.1
open Classical in
theorem rem_def (X l : 𝔐.N) : rem X l = if l = 0 then 0 else if hd l = X then rem X (tl l) else cons (hd l) (rem X (tl l)) := rem_ex.choose_spec.2 X l
@[simp] theorem mem_rem {X Y l : 𝔐.N} : Mem Y (rem X l) ↔ Mem Y l ∧ Y ≠ X := by
  refine list_ind (R := fun l => Mem Y (rem X l) ↔ Mem Y l ∧ Y ≠ X) (by simp only [ne_eq]; gdd [sig_mem.ap2, fn_rem.app2]) (by rw [rem_def]; simp) (fun l l0 ih => ?_) l
  rw [rem_def, if_neg l0, mem_iff (l := l), and_iff_right l0]
  split_ifs with h
  · rw [ih]; exact ⟨fun h => ⟨.inr h.1, h.2⟩, fun k => ⟨k.1.resolve_left fun e => k.2 (e.trans h), k.2⟩⟩
  · rw [mem_cons, ih]
    exact ⟨fun k => k.elim (fun e => ⟨.inl e, fun e' => h (e.symm.trans e')⟩) fun k => ⟨.inr k.1, k.2⟩, fun k => k.1.imp id fun e => ⟨e, k.2⟩⟩

/-! ### The axioms -/

/-- **The axiom number j** with the terms s, t, u, v: a list of literals. -/
noncomputable def axl (j s t u v : 𝔐.N) : 𝔐.N := open Classical in
  if j = L 0 then cons (Eq' s t) (cons (Ne' s t) 0)
  else if j = L 1 then cons (Eq' s s) 0
  else if j = L 2 then cons (Ne' s t) (cons (Ne' s u) (cons (Eq' t u) 0))
  else if j = L 3 then cons (Ne' s t) (cons (Eq' (Sc s) (Sc t)) 0)
  else if j = L 4 then cons (Ne' s t) (cons (Ne' u v) (cons (Eq' (Ad s u) (Ad t v)) 0))
  else if j = L 5 then cons (Ne' s t) (cons (Ne' u v) (cons (Eq' (Mu s u) (Mu t v)) 0))
  else if j = L 6 then cons (Ne' (Sc s) (cst 0)) 0
  else if j = L 7 then cons (Ne' (Sc s) (Sc t)) (cons (Eq' s t) 0)
  else if j = L 8 then cons (Eq' (Ad t (cst 0)) t) 0
  else if j = L 9 then cons (Eq' (Ad t (Sc u)) (Sc (Ad t u))) 0
  else if j = L 10 then cons (Eq' (Mu t (cst 0)) (cst 0)) 0
  else if j = L 11 then cons (Eq' (Mu t (Sc u)) (Ad (Mu t u) t)) 0
  else 0
theorem fn_axl : Fn fun v : Fin 5 → 𝔐.N => axl (v 0) (v 1) (v 2) (v 3) (v 4) := by unfold axl; gdd
/-- j is the number of an axiom. -/
def Ix (j : 𝔐.N) : Prop := j = L 0 ∨ j = L 1 ∨ j = L 2 ∨ j = L 3 ∨ j = L 4 ∨ j = L 5 ∨ j = L 6 ∨ j = L 7 ∨ j = L 8 ∨ j = L 9 ∨ j = L 10 ∨ j = L 11

/-! ### The nodes -/

/-- A node with label j and five fields; the premises are in the last two. -/
def dn (j : ℕ) (a b c d e : 𝔐.N) : 𝔐.N := cons (L j) (cons a (cons b (cons c (cons d e))))
noncomputable def q1 (x : 𝔐.N) : 𝔐.N := hd (tl x)
noncomputable def q2 (x : 𝔐.N) : 𝔐.N := hd (tl (tl x))
noncomputable def q3 (x : 𝔐.N) : 𝔐.N := hd (tl (tl (tl x)))
noncomputable def q4 (x : 𝔐.N) : 𝔐.N := hd (tl (tl (tl (tl x))))
noncomputable def q5 (x : 𝔐.N) : 𝔐.N := tl (tl (tl (tl (tl x))))
section
variable (j : ℕ) (a b c d e : 𝔐.N)
@[simp] theorem hd_dn : hd (dn j a b c d e) = L j := hd_cons _ _
@[simp] theorem q1_dn : q1 (dn j a b c d e) = a := by simp [q1, dn]
@[simp] theorem q2_dn : q2 (dn j a b c d e) = b := by simp [q2, dn]
@[simp] theorem q3_dn : q3 (dn j a b c d e) = c := by simp [q3, dn]
@[simp] theorem q4_dn : q4 (dn j a b c d e) = d := by simp [q4, dn]
@[simp] theorem q5_dn : q5 (dn j a b c d e) = e := by simp [q5, dn]
@[simp] theorem dn_ne : dn j a b c d e ≠ 0 := cons_ne _ _
@[simp] theorem zero_ne_dn : (0 : 𝔐.N) ≠ dn j a b c d e := (cons_ne _ _).symm
end
@[simp] theorem dn_inj {i j : ℕ} {a b c d e a' b' c' d' e' : 𝔐.N} : dn i a b c d e = dn j a' b' c' d' e' ↔ i = j ∧ a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by simp only [dn, cons_inj, L_inj]
theorem q4_lt {x : 𝔐.N} (h : x ≠ 0) : q4 x < x := (hd_le _).trans_lt ((tl_le _).trans_lt ((tl_le _).trans_lt ((tl_le _).trans_lt (tl_lt h))))
theorem q5_lt {x : 𝔐.N} (h : x ≠ 0) : q5 x < x := (tl_le _).trans_lt ((tl_le _).trans_lt ((tl_le _).trans_lt ((tl_le _).trans_lt (tl_lt h))))
namespace _root_.LogicUnity.CrossRepo.WeakBase.Fn
variable {A B C D E : (Fin n → 𝔐.N) → 𝔐.N}
theorem dn (j : ℕ) (a : Fn A) (b : Fn B) (c : Fn C) (d : Fn D) (e : Fn E) : Fn fun v => Gtz.dn j (A v) (B v) (C v) (D v) (E v) := .cons (.const _) (.cons a (.cons b (.cons c (.cons d e))))
theorem q1 (h : Fn A) : Fn fun v => Gtz.q1 (A v) := h.tl.hd
theorem q2 (h : Fn A) : Fn fun v => Gtz.q2 (A v) := h.tl.tl.hd
theorem q3 (h : Fn A) : Fn fun v => Gtz.q3 (A v) := h.tl.tl.tl.hd
theorem q4 (h : Fn A) : Fn fun v => Gtz.q4 (A v) := h.tl.tl.tl.tl.hd
theorem q5 (h : Fn A) : Fn fun v => Gtz.q5 (A v) := h.tl.tl.tl.tl.tl
theorem axl (a : Fn A) (b : Fn B) (c : Fn C) (d : Fn D) (e : Fn E) : Fn fun v => Gtz.axl (A v) (B v) (C v) (D v) (E v) :=
  fn_axl.comp (σ := ![A, B, C, D, E]) (by intro i; fin_cases i; exacts [a, b, c, d, e])
end _root_.LogicUnity.CrossRepo.WeakBase.Fn
/-- `gdd` with the functions on derivation nodes. -/
syntax "ddd" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| ddd) => `(tactic| gdd [Fn.q1, Fn.q2, Fn.q3, Fn.q4, Fn.q5, Fn.dn])
  | `(tactic| ddd [$ts,*]) => `(tactic| gdd [$ts,*, Fn.q1, Fn.q2, Fn.q3, Fn.q4, Fn.q5, Fn.dn])

/-- The axiom number j with the terms s, t, u, v. -/
abbrev dAx (j s t u v : 𝔐.N) : 𝔐.N := dn 0 j s t u v
/-- ∨: from A (i = 0) or from B (i = 1) to A ∨ B. -/
abbrev dOr (i A B d : 𝔐.N) : 𝔐.N := dn 1 i A B d 0
/-- ∧: from A and B to A ∧ B. -/
abbrev dAnd (A B d e : 𝔐.N) : 𝔐.N := dn 2 A B 0 d e
/-- ∃: from A(t) to ∃xA. -/
abbrev dEx (A t d : 𝔐.N) : 𝔐.N := dn 3 A t 0 d 0
/-- ∀: from A(a) to ∀xA. -/
abbrev dAl (A a d : 𝔐.N) : 𝔐.N := dn 4 A a 0 d 0
/-- Induction: from A(0) and from ¬A(a), A(Sa) to A(t). -/
abbrev dInd (A a t d e : 𝔐.N) : 𝔐.N := dn 5 A a t d e
/-- The cut: from C and from ¬C. -/
abbrev dCut (C d e : 𝔐.N) : 𝔐.N := dn 6 C 0 0 d e

/-! ### The end sequent -/

/-- One step of `need`: N is the end sequent of the premises. -/
noncomputable def needT (N : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N := open Classical in
  if hd x = L 0 then axl (q1 x) (q2 x) (q3 x) (q4 x) (q5 x)
  else if hd x = L 1 then cons (Or' (q2 x) (q3 x)) (rem (if q1 x = 0 then q2 x else q3 x) (N (q4 x)))
  else if hd x = L 2 then cons (An (q1 x) (q2 x)) (app (rem (q1 x) (N (q4 x))) (rem (q2 x) (N (q5 x))))
  else if hd x = L 3 then cons (Ex' (q1 x)) (rem (ins (q2 x) 0 (q1 x)) (N (q4 x)))
  else if hd x = L 4 then cons (Al (q1 x)) (rem (ins (fv (q2 x)) 0 (q1 x)) (N (q4 x)))
  else if hd x = L 5 then cons (ins (q3 x) 0 (q1 x)) (app (rem (ins (cst 0) 0 (q1 x)) (N (q4 x))) (rem (ng (ins (fv (q2 x)) 0 (q1 x))) (rem (ins (Sc (fv (q2 x))) 0 (q1 x)) (N (q5 x)))))
  else if hd x = L 6 then app (rem (q1 x) (N (q4 x))) (rem (ng (q1 x)) (N (q5 x)))
  else 0
theorem need_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = needT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => needT (fun y => ent s y) x) (by unfold needT; ddd [Fn.axl, fn_rem.app2, fn_app.app2, fn_ins.app3, fn_ng.app1])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold needT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
/-- **The end sequent of d**, as a list of formulas. -/
noncomputable def need (d : 𝔐.N) : 𝔐.N := need_ex.choose d
theorem fn_need : Fn fun v : Fin 1 → 𝔐.N => need (v 0) := need_ex.choose_spec.1
theorem need_def {x : 𝔐.N} (x0 : x ≠ 0) : need x = needT need x := need_ex.choose_spec.2 x x0
section
variable {X i j s t u v a A B C d e : 𝔐.N}
theorem need_ax : need (dAx j s t u v) = axl j s t u v := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
/-- **The end sequent at each node**: the principal formula, and the end sequents of the premises without the formulas that are used up. -/
theorem need_or : Mem X (need (dOr i A B d)) ↔ X = Or' A B ∨ Mem X (need d) ∧ X ≠ open Classical in if i = 0 then A else B := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_and : Mem X (need (dAnd A B d e)) ↔ X = An A B ∨ Mem X (need d) ∧ X ≠ A ∨ Mem X (need e) ∧ X ≠ B := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_exi : Mem X (need (dEx A t d)) ↔ X = Ex' A ∨ Mem X (need d) ∧ X ≠ ins t 0 A := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_all : Mem X (need (dAl A a d)) ↔ X = Al A ∨ Mem X (need d) ∧ X ≠ ins (fv a) 0 A := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
theorem need_ind : Mem X (need (dInd A a t d e)) ↔ X = ins t 0 A ∨ Mem X (need d) ∧ X ≠ ins (cst 0) 0 A ∨ Mem X (need e) ∧ X ≠ ng (ins (fv a) 0 A) ∧ X ≠ ins (Sc (fv a)) 0 A := by
  rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp [and_assoc, and_comm (a := X ≠ ins (Sc (fv a)) 0 A), -ne_eq]
theorem need_cut : Mem X (need (dCut C d e)) ↔ Mem X (need d) ∧ X ≠ C ∨ Mem X (need e) ∧ X ≠ ng C := by rw [need_def (dn_ne _ _ _ _ _ _), needT]; simp
end

/-! ### Derivations -/

/-- **The variable a occurs neither in A nor in a formula of the list l.** -/
def Fresh (a A l : 𝔐.N) : Prop := ¬ Oc a A ∧ ∀ X, X < l → Mem X l → ¬ Oc a X
theorem fresh_iff {a A l : 𝔐.N} : Fresh a A l ↔ ¬ Oc a A ∧ ∀ X, Mem X l → ¬ Oc a X := and_congr_right fun _ => ⟨fun h X m => h X (mem_lt m) m, fun h X _ m => h X m⟩
theorem sig_fresh : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Fresh (v 0) (v 1) (v 2) := by unfold Fresh; gdd [sig_oc.ap2, sig_mem.ap2]

/-- One step of `Der`: D says it of the premises. -/
def DerT (D : 𝔐.N → Prop) (x : 𝔐.N) : Prop :=
  (x = dAx (q1 x) (q2 x) (q3 x) (q4 x) (q5 x) ∧ Ix (q1 x) ∧ Tm 0 (q2 x) ∧ Tm 0 (q3 x) ∧ Tm 0 (q4 x) ∧ Tm 0 (q5 x)) ∨
  (x = dOr (q1 x) (q2 x) (q3 x) (q4 x) ∧ (q1 x = 0 ∨ q1 x = 1) ∧ Fm 0 (Or' (q2 x) (q3 x)) ∧ D (q4 x)) ∨
  (x = dAnd (q1 x) (q2 x) (q4 x) (q5 x) ∧ Fm 0 (An (q1 x) (q2 x)) ∧ D (q4 x) ∧ D (q5 x)) ∨
  (x = dEx (q1 x) (q2 x) (q4 x) ∧ Fm 0 (Ex' (q1 x)) ∧ Tm 0 (q2 x) ∧ D (q4 x)) ∨
  (x = dAl (q1 x) (q2 x) (q4 x) ∧ Fm 0 (Al (q1 x)) ∧ D (q4 x) ∧ Fresh (q2 x) (q1 x) (rem (ins (fv (q2 x)) 0 (q1 x)) (need (q4 x)))) ∨
  (x = dInd (q1 x) (q2 x) (q3 x) (q4 x) (q5 x) ∧ Fm 1 (q1 x) ∧ Tm 0 (q3 x) ∧ D (q4 x) ∧ D (q5 x) ∧
    Fresh (q2 x) (q1 x) (rem (ng (ins (fv (q2 x)) 0 (q1 x))) (rem (ins (Sc (fv (q2 x))) 0 (q1 x)) (need (q5 x))))) ∨
  (x = dCut (q1 x) (q4 x) (q5 x) ∧ Fm 0 (q1 x) ∧ D (q4 x) ∧ D (q5 x))
theorem derT_zero {D : 𝔐.N → Prop} : ¬ DerT D 0 := by simp [DerT]
theorem der_ex' : ∃ R : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => R (v 0)) ∧ ∀ x, R x ↔ DerT R x := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun _ _ x s => DerT (fun y => ent s (pair 0 (pair 0 y)) = 1) x)
    (by unfold DerT Ix; ddd [sig_tm.ap2, sig_fm.ap2, sig_fresh.ap3, fn_rem.app2, fn_need.app1, fn_ins.app3, fn_ng.app1])
  refine ⟨fun x => R 0 0 x, hR.ap3 (.const 0) (.const 0) (.var 0), fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e 0 0 x
  beta_reduce; rw [h]
  by_cases x0 : x = 0
  · subst x0; exact iff_of_false derT_zero derT_zero
  unfold DerT; beta_reduce; rw [val _ _ zero_le (q4_lt x0), val _ _ zero_le (q5_lt x0)]
/-- **d is a derivation of PAT.** -/
def Der (d : 𝔐.N) : Prop := der_ex'.choose d
theorem sig_der : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Der (v 0) := der_ex'.choose_spec.1
theorem der_iff {d : 𝔐.N} : Der d ↔ DerT Der d := der_ex'.choose_spec.2 d

section
variable {i j s t u v a A B C d e : 𝔐.N}
/-- **What `Der` says at each node.** An axiom: a number of an axiom, and four terms without bound variables. -/
theorem der_ax : Der (dAx j s t u v) ↔ Ix j ∧ Tm 0 s ∧ Tm 0 t ∧ Tm 0 u ∧ Tm 0 v := by rw [der_iff]; simp [DerT]
theorem der_or : Der (dOr i A B d) ↔ (i = 0 ∨ i = 1) ∧ Fm 0 (Or' A B) ∧ Der d := by rw [der_iff]; simp [DerT, -fm_Or]
theorem der_and : Der (dAnd A B d e) ↔ Fm 0 (An A B) ∧ Der d ∧ Der e := by rw [der_iff]; simp [DerT, -fm_An]
theorem der_ex : Der (dEx A t d) ↔ Fm 0 (Ex' A) ∧ Tm 0 t ∧ Der d := by rw [der_iff]; simp [DerT, -fm_Ex]
/-- ∀: the variable a occurs neither in A nor in the end sequent of the premise without A(a). -/
theorem der_all : Der (dAl A a d) ↔ Fm 0 (Al A) ∧ Der d ∧ ¬ Oc a A ∧ ∀ X, Mem X (need d) → X ≠ ins (fv a) 0 A → ¬ Oc a X := by
  rw [der_iff]; simp [DerT, -fm_Al, fresh_iff, -ne_eq]
/-- Induction: the variable a occurs neither in A nor in the end sequent of the second premise without ¬A(a), A(Sa). -/
theorem der_ind : Der (dInd A a t d e) ↔ Fm 1 A ∧ Tm 0 t ∧ Der d ∧ Der e ∧ ¬ Oc a A ∧ ∀ X, Mem X (need e) → X ≠ ng (ins (fv a) 0 A) → X ≠ ins (Sc (fv a)) 0 A → ¬ Oc a X := by
  rw [der_iff]; simp only [DerT, fresh_iff, mem_rem, and_imp, dn_inj, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn]; norm_num
  intro _ _ _ _ _; exact forall_congr' fun X => ⟨fun h a b c => h a c b, fun h a b c => h a c b⟩
theorem der_cut : Der (dCut C d e) ↔ Fm 0 C ∧ Der d ∧ Der e := by rw [der_iff]; simp [DerT]
/-- **There are no other derivations.** -/
theorem der_cases (h : Der d) : (∃ j s t u v, d = dAx j s t u v) ∨ (∃ i A B e, d = dOr i A B e) ∨ (∃ A B e f, d = dAnd A B e f) ∨ (∃ A t e, d = dEx A t e) ∨ (∃ A a e, d = dAl A a e) ∨
    (∃ A a t e f, d = dInd A a t e f) ∨ ∃ C e f, d = dCut C e f := by
  rcases der_iff.mp h with h | h | h | h | h | h | h
  exacts [.inl ⟨_, _, _, _, _, h.1⟩, .inr (.inl ⟨_, _, _, _, h.1⟩), .inr (.inr (.inl ⟨_, _, _, _, h.1⟩)), .inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩))), .inr (.inr (.inr (.inr (.inl ⟨_, _, _, h.1⟩)))),
    .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, h.1⟩))))), .inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, h.1⟩)))))]
end
end LogicUnity.CrossRepo.WeakBase.Gtz
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.der_ind
