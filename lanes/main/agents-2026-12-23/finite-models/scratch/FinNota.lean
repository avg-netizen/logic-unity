import FinOrd

/-!
# WEAK BASE, finite objects: the notations below ε₀ in every model of RCA₀ (section 4 of the paper proof)

* `om e n r` = `cons e (cons (n+1) r)`: the code of ω^e·(n+1) + r. `NF x`: x is a code in normal form, hereditarily. `NT 𝔐`: the type of these codes; `NT.ind`: induction on them, for Π⁰₁ formulas.
* `ad`, `mp`: the functions a + b and a·ω^f of the model on all numbers; on normal forms they give normal forms, so they are operations on `NT 𝔐`.
* (N1) `NT 𝔐` is a linear order by the comparison `cN` (≡ is equality on normal forms). (N2) `NT 𝔐` is an additive monoid. (N3) `le_add_r`, `le_add_l`, `lt_add_pos`, `add_mono`.
  (N4) `mw_add`, `pw_add`, `one_mw`, `mw_pos`, `le_mw`, `pw_le_mw`, `mw_mono`, `lt_pw`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Codes in normal form -/

/-- ω^e·(n+1) + r. -/
def om (e n r : 𝔐.N) : 𝔐.N := cons e (cons (n + 1) r)
/-- The exponent, the coefficient minus 1, the rest. -/
noncomputable def ex (x : 𝔐.N) : 𝔐.N := hd x
noncomputable def co (x : 𝔐.N) : 𝔐.N := pd (hd (tl x))
noncomputable def re (x : 𝔐.N) : 𝔐.N := tl (tl x)
section
variable (e n r : 𝔐.N)
@[simp] theorem ex_om : ex (om e n r) = e := by simp [ex, om]
@[simp] theorem co_om : co (om e n r) = n := by simp [co, om]
@[simp] theorem re_om : re (om e n r) = r := by simp [re, om]
@[simp] theorem om_ne : om e n r ≠ 0 := cons_ne _ _
end
theorem om_inj {e n r e' n' r' : 𝔐.N} : om e n r = om e' n' r' ↔ e = e' ∧ n = n' ∧ r = r' := by simp only [om, cons_inj, add_left_inj]
theorem ex_lt {x : 𝔐.N} (h : x ≠ 0) : ex x < x := hd_lt h
theorem re_lt {x : 𝔐.N} (h : x ≠ 0) : re x < x := (tl_le _).trans_lt (tl_lt h)
namespace Fn
variable {F G H : (Fin n → 𝔐.N) → 𝔐.N}
theorem om (h : Fn F) (k : Fn G) (l : Fn H) : Fn fun v => om (F v) (G v) (H v) := .cons h (.cons (k.add (.const 1)) l)
theorem ex (h : Fn F) : Fn fun v => ex (F v) := h.hd
theorem co (h : Fn F) : Fn fun v => co (F v) := h.tl.hd.pd
theorem re (h : Fn F) : Fn fun v => re (F v) := h.tl.tl
end Fn

theorem cN_om (e n r e' n' r' : 𝔐.N) : cN (om e n r) (om e' n' r') = sel (cN e e') .lt (sel (cO n n') .lt (cN r r') .gt) .gt := by
  rw [cN_def]
  have : cO (n + 1) (n' + 1) = cO n n' := by
    rcases lt_trichotomy n n' with h | h | h
    · rw [cO_lt.mpr h, cO_lt]; exact add_lt_add_left h 1
    · rw [cO_eq.mpr h, cO_eq, h]
    · rw [cO_gt.mpr h, cO_gt]; exact add_lt_add_left h 1
  simp [om, this]

/-- The leading exponent of r is below e. -/
def Below (e r : 𝔐.N) : Prop := r = 0 ∨ cN (ex r) e = .lt
theorem sig_below : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Below (v 0) (v 1) := by unfold Below; odd [Fn.ex, OFn.sig, ofn_cN.app2]

open Classical in
theorem nf_ex : ∃ P : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ ∀ x, P x ↔ x = 0 ∨ x = om (ex x) (co x) (re x) ∧ P (ex x) ∧ P (re x) ∧ Below (ex x) (re x) := by
  obtain ⟨F, hF, e⟩ := rec_cov (𝔐 := 𝔐) (h := fun x s => if x = 0 ∨ x = om (ex x) (co x) (re x) ∧ ent s (ex x) = 1 ∧ ent s (re x) = 1 ∧ Below (ex x) (re x) then 1 else 0)
    (by odd [Fn.om, Fn.ex, Fn.co, Fn.re, sig_below.ap2])
  refine ⟨fun t => F t = 1, by rdd [hF.app1], fun t => ?_⟩
  beta_reduce
  have key : F t = 1 ↔ t = 0 ∨ t = om (ex t) (co t) (re t) ∧ ent (mkS t F) (ex t) = 1 ∧ ent (mkS t F) (re t) = 1 ∧ Below (ex t) (re t) := by
    conv_lhs => rw [e]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false one_ne.symm h
  rw [key]
  by_cases t0 : t = 0
  · simp [t0]
  · rw [(mkS_spec hF t).2.2 _ (ex_lt t0), (mkS_spec hF t).2.2 _ (re_lt t0)]

/-- x is a notation in normal form. -/
def NF (x : 𝔐.N) : Prop := nf_ex.choose x
theorem sig_nf : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => NF (v 0) := nf_ex.choose_spec.1
theorem nf_iff {x : 𝔐.N} : NF x ↔ x = 0 ∨ x = om (ex x) (co x) (re x) ∧ NF (ex x) ∧ NF (re x) ∧ Below (ex x) (re x) := nf_ex.choose_spec.2 x
theorem nf_zero : NF (0 : 𝔐.N) := nf_iff.mpr (.inl rfl)
theorem nf_om {e n r : 𝔐.N} : NF (om e n r) ↔ NF e ∧ NF r ∧ Below e r := by rw [nf_iff]; simp

/-! ### The functions -/

/-- The first term ω^e·(n+1) added on the left. -/
noncomputable def ins (e n x : 𝔐.N) : 𝔐.N := if x = 0 then om e n 0 else sel (cN e (ex x)) x (om e (n + co x + 1) (re x)) (om e n x)
theorem Fn.sel {F : (Fin n → 𝔐.N) → Ordering} {G H K : (Fin n → 𝔐.N) → 𝔐.N} (h : OFn F) (a : Fn G) (b : Fn H) (c : Fn K) : Fn fun v => sel (F v) (G v) (H v) (K v) := by
  classical
  have : (fun v => WeakBase.sel (F v) (G v) (H v) (K v)) = fun v => if F v = .lt then G v else if F v = .eq then H v else K v := by funext v; cases F v <;> simp
  rw [this]
  exact .ite (h.sig _) a (.ite (h.sig _) b c)
theorem fn_ins : Fn fun v : Fin 3 → 𝔐.N => ins (v 0) (v 1) (v 2) := by unfold ins; odd [Fn.sel, Fn.om, Fn.ex, Fn.co, Fn.re, ofn_cN.app2]

open Classical in
theorem ad_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ ∀ a b, A a b = if a = 0 then b else ins (ex a) (co a) (A (re a) b) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun a b w => if a = 0 then b else ins (ex a) (co a) (ent w (pair (re a) b))) (by odd [fn_ins.app3, Fn.ex, Fn.co, Fn.re])
  refine ⟨F, hF, fun a b => ?_⟩
  obtain ⟨w, hw, val⟩ := e a b
  rw [hw]
  split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_left (re_lt h) b)]
/-- **a + b**, on all numbers. -/
noncomputable def ad (a b : 𝔐.N) : 𝔐.N := ad_ex.choose a b
theorem fn_ad : Fn fun v : Fin 2 → 𝔐.N => ad (v 0) (v 1) := ad_ex.choose_spec.1
theorem ad_zero (b : 𝔐.N) : ad 0 b = b := by rw [ad, ad_ex.choose_spec.2, if_pos rfl]
theorem ad_om (e n r b : 𝔐.N) : ad (om e n r) b = ins e n (ad r b) := by rw [ad, ad_ex.choose_spec.2, if_neg (om_ne _ _ _), ex_om, co_om, re_om]; rfl
/-- **a·ω^f**, on all numbers. -/
noncomputable def mp (a f : 𝔐.N) : 𝔐.N := if a = 0 then 0 else if f = 0 then a else om (ad (ex a) f) 0 0
theorem fn_mp : Fn fun v : Fin 2 → 𝔐.N => mp (v 0) (v 1) := by unfold mp; odd [Fn.om, Fn.ex, fn_ad.app2]

theorem nf_ins {e n x : 𝔐.N} (h : NF e) (k : NF x) : NF (ins e n x) := by
  unfold ins
  split_ifs with x0
  · exact nf_om.mpr ⟨h, nf_zero, .inl rfl⟩
  obtain ⟨a, b, c, d⟩ := (nf_iff.mp k).resolve_left x0
  cases l : cN e (ex x)
  · exact k
  · refine nf_om.mpr ⟨h, c, d.imp id fun d => ?_⟩
    have := (cN_T3 (ex (re x)) (ex x) e).2.1 d; rw [cN_swap (ex x) e, l] at this; exact this (by simp)
  · exact nf_om.mpr ⟨h, k, .inr (by rw [cN_swap, l]; rfl)⟩
theorem nf_ad {a b : 𝔐.N} (h : NF a) (k : NF b) : NF (ad a b) := by
  refine strong1 (R := fun a => NF a → NF (ad a b)) (by odd [sig_nf.ap1, fn_ad.app2]) (fun a ih h => ?_) a h
  rcases nf_iff.mp h with rfl | ⟨e, h1, h2, -⟩
  · rwa [ad_zero]
  · have a0 : a ≠ 0 := by rw [e]; exact om_ne _ _ _
    have := ih _ (re_lt a0) h2
    rw [e, ad_om]; exact nf_ins h1 this
theorem nf_mp {a f : 𝔐.N} (h : NF a) (k : NF f) : NF (mp a f) := by
  unfold mp; split_ifs with a0
  · exact nf_zero
  · exact h
  · exact nf_om.mpr ⟨nf_ad ((nf_iff.mp h).resolve_left a0).2.1 k, nf_zero, .inl rfl⟩

/-! ### (N1): the order on normal forms -/

theorem eq_of_cN {a b : 𝔐.N} (h : NF a) (k : NF b) (e : cN a b = .eq) : a = b := by
  revert h k e
  refine ind_sum2 (R := fun a b => NF a → NF b → cN a b = .eq → a = b) (by odd [sig_nf.ap1, OFn.sig, ofn_cN.app2]) (fun a b ih h k e => ?_) a b
  rcases nf_iff.mp h with rfl | ⟨p, h1, h2, -⟩
  · rcases cN_zero b with ⟨-, q⟩ | ⟨q, -⟩
    · exact q.symm
    · rw [q] at e; cases e
  rcases nf_iff.mp k with rfl | ⟨q, k1, k2, -⟩
  · rcases cN_zero a with ⟨-, q⟩ | ⟨q, -⟩
    · exact q
    · rw [cN_swap, q] at e; cases e
  have a0 : a ≠ 0 := by rw [p]; exact om_ne _ _ _
  have b0 : b ≠ 0 := by rw [q]; exact om_ne _ _ _
  have i1 := ih _ _ (add_lt_add (ex_lt a0) (ex_lt b0)) h1 k1
  have i2 := ih _ _ (add_lt_add (re_lt a0) (re_lt b0)) h2 k2
  rw [p, q, cN_om] at e
  rw [p, q, om_inj]
  revert e i1 i2
  cases cN (ex a) (ex b) <;> cases o : cO (co a) (co b) <;> cases cN (re a) (re b) <;> simp
  exact fun a b => ⟨a, cO_eq.mp o, b⟩

/-- **The notations of the model**: the codes in normal form. -/
def NT (𝔐 : Model.{u}) [RCA0 𝔐] : Type u := {x : 𝔐.N // NF x}

namespace NT
theorem ext {a b : NT 𝔐} (h : a.1 = b.1) : a = b := Subtype.ext h
instance : Zero (NT 𝔐) := ⟨⟨0, nf_zero⟩⟩
noncomputable instance : Add (NT 𝔐) := ⟨fun a b => ⟨ad a.1 b.1, nf_ad a.2 b.2⟩⟩

/-- **(N1)**: a linear order. -/
noncomputable instance : LinearOrder (NT 𝔐) where
  le a b := cN a.1 b.1 ≠ .gt
  lt a b := cN a.1 b.1 = .lt
  le_refl a := by
    have := cN_swap a.1 a.1; revert this; cases cN a.1 a.1 <;> simp
  le_trans a b c := (cN_T3 a.1 b.1 c.1).1
  lt_iff_le_not_ge a b := by rw [cN_swap b.1 a.1]; cases cN a.1 b.1 <;> simp
  le_antisymm a b h k := by
    refine ext (eq_of_cN a.2 b.2 ?_)
    rw [cN_swap b.1 a.1] at k; revert h k; cases cN a.1 b.1 <;> simp
  le_total a b := by rw [cN_swap b.1 a.1]; cases cN a.1 b.1 <;> simp
  toDecidableLE := Classical.decRel _

/-- ω^e·(n+1) + a, for a below ω^e. -/
def oadd (e : NT 𝔐) (n : 𝔐.N) (a : NT 𝔐) (t : Below e.1 a.1) : NT 𝔐 := ⟨om e.1 n a.1, nf_om.mpr ⟨e.2, a.2, t⟩⟩

variable {a b c e f g x y : NT 𝔐} {k l : 𝔐.N}

theorem cases' {C : NT 𝔐 → Prop} (z : C 0) (s : ∀ e k a t, C (oadd e k a t)) (x : NT 𝔐) : C x := by
  obtain ⟨x, h⟩ := x
  rcases nf_iff.mp h with rfl | ⟨e, h1, h2, h3⟩
  · exact z
  · have : (⟨x, h⟩ : NT 𝔐) = oadd ⟨_, h1⟩ (co x) ⟨_, h2⟩ h3 := ext e
    rw [this]; exact s _ _ _ _

/-- **Induction on notations**, for Π⁰₁ formulas. -/
theorem ind {R : 𝔐.N → Prop} (h : Pi1 𝔐 fun v : Fin 1 → 𝔐.N => R (v 0)) (z : R 0) (s : ∀ (e : NT 𝔐) k (a : NT 𝔐) t, R e.1 → R a.1 → R (oadd e k a t).1) (x : NT 𝔐) : R x.1 := by
  have h' : Pi1 𝔐 fun v : Fin 1 → 𝔐.N => NF (v 0) → R (v 0) := by
    obtain ⟨θ, k, e⟩ := h
    exact ⟨_, (Sig0.ap1 (P := NF) sig_nf (.var 1)).imp k, fun v => (imp_congr_right fun _ => e v).trans ⟨fun h x k => h k x, fun h k x => h x k⟩⟩
  refine pi_strong (P := fun x => NF x → R x) h' (fun x ih hx => ?_) x.1 x.2
  rcases nf_iff.mp hx with rfl | ⟨e, h1, h2, h3⟩
  · exact z
  · have x0 : x ≠ 0 := by rw [e]; exact om_ne _ _ _
    have := s ⟨_, h1⟩ (co x) ⟨_, h2⟩ h3 (ih _ (ex_lt x0) h1) (ih _ (re_lt x0) h2)
    rw [e]; exact this

theorem below_iff {e : NT 𝔐} {k : 𝔐.N} {a : NT 𝔐} {t} {f : NT 𝔐} : Below f.1 (oadd e k a t).1 ↔ e < f := by
  change (om e.1 k a.1 = 0 ∨ cN (ex (om e.1 k a.1)) f.1 = .lt) ↔ _
  rw [ex_om]; exact or_iff_right (om_ne _ _ _)
theorem below_zero : Below e.1 (0 : NT 𝔐).1 := .inl rfl
theorem oadd_congr {t} (h : e = f) (h' : k = l) (h'' : a = b) : ∃ t', oadd e k a t = oadd f l b t' := by subst h h' h''; exact ⟨t, rfl⟩

theorem zero_le' (a : NT 𝔐) : 0 ≤ a := by change cN 0 a.1 ≠ .gt; rcases cN_zero a.1 with h | h <;> rw [h.1] <;> simp
theorem zero_lt {t} : 0 < oadd e k a t := by
  change cN 0 (oadd e k a t).1 = .lt; rcases cN_zero (oadd e k a t).1 with h | h
  · exact absurd h.2 (om_ne _ _ _)
  · exact h.1
theorem oadd_ne {t} : oadd e k a t ≠ 0 := zero_lt.ne'
theorem lt_oadd {t t'} : oadd e k a t < oadd f l b t' ↔ e < f ∨ e = f ∧ (k < l ∨ k = l ∧ a < b) := by
  change cN (om e.1 k a.1) (om f.1 l b.1) = .lt ↔ cN e.1 f.1 = .lt ∨ e = f ∧ (k < l ∨ k = l ∧ cN a.1 b.1 = .lt)
  rw [cN_om, ← cO_lt, ← cO_eq]
  have : e = f ↔ cN e.1 f.1 = .eq := ⟨fun h => by subst h; have := cN_swap e.1 e.1; revert this; cases cN e.1 e.1 <;> simp, fun h => ext (eq_of_cN e.2 f.2 h)⟩
  rw [this]
  cases cN e.1 f.1 <;> cases cO k l <;> simp
theorem le_oadd {t t'} : oadd e k a t ≤ oadd f l b t' ↔ e < f ∨ e = f ∧ (k < l ∨ k = l ∧ a ≤ b) := by
  rw [← not_lt, lt_oadd]
  rcases lt_trichotomy e f with h | rfl | h
  · simp [h, h.le, h.ne']
  · rcases lt_trichotomy k l with h | rfl | h
    · simp [h, h.le, h.ne']
    · simp
    · simp [h, not_lt.mpr h.le, h.ne']
  · simp [h, not_lt.mpr h.le, h.ne']

/-! ### (N2): addition -/

/-- The first term ω^e·(k+1) added on the left. -/
noncomputable def aux (e : NT 𝔐) (k : 𝔐.N) (x : NT 𝔐) : NT 𝔐 := ⟨ins e.1 k x.1, nf_ins e.2 x.2⟩
theorem oadd_add {t} : oadd e k a t + b = aux e k (a + b) := ext (ad_om _ _ _ _)
theorem zero_add' (a : NT 𝔐) : 0 + a = a := ext (ad_zero _)
theorem aux_zero : aux e k 0 = oadd e k 0 below_zero := ext (if_pos rfl)
theorem aux_ne (t) : (aux e k (oadd f l b t)).1 = sel (cN e.1 f.1) (oadd f l b t).1 (om e.1 (k + l + 1) b.1) (om e.1 k (oadd f l b t).1) := by
  change ins _ _ (om f.1 l b.1) = _
  rw [ins, if_neg (om_ne _ _ _), ex_om, co_om, re_om]; rfl
theorem aux_lt {t} (h : e < f) : aux e k (oadd f l b t) = oadd f l b t := ext (by rw [aux_ne, show cN e.1 f.1 = .lt from h]; rfl)
theorem aux_eq {t} : aux e k (oadd e l b t) = oadd e (k + l + 1) b t :=
  ext (by have h : cN e.1 e.1 = .eq := by { have := cN_swap e.1 e.1; revert this; cases cN e.1 e.1 <;> simp }
          rw [aux_ne, h]; rfl)
theorem aux_gt {t} (h : f < e) : aux e k (oadd f l b t) = oadd e k (oadd f l b t) (below_iff.mpr h) := ext (by rw [aux_ne, cN_swap, show cN f.1 e.1 = .lt from h]; rfl)
theorem aux_top (t : Below e.1 a.1) : aux e k a = oadd e k a t := by
  induction a using cases' with
  | z => exact aux_zero
  | s f l b t' => exact aux_gt (below_iff.mp t)

theorem lt_num (k l : 𝔐.N) : k < k + l + 1 := lt_add_succ k l
theorem lt_num' (k l : 𝔐.N) : l < k + l + 1 := by rw [add_comm k l]; exact lt_add_succ l k

theorem aux_aux (e : NT 𝔐) (k l : 𝔐.N) (x : NT 𝔐) : aux e k (aux e l x) = aux e (k + l + 1) x := by
  induction x using cases' with
  | z => rw [aux_zero, aux_eq, aux_zero]
  | s f m b t =>
    rcases lt_trichotomy e f with h | rfl | h
    · rw [aux_lt h, aux_lt h, aux_lt h]
    · rw [aux_eq, aux_eq, aux_eq]; exact ext (congrArg (fun z => om _ z _) (by ring))
    · rw [aux_gt h, aux_gt h, aux_eq]
theorem aux_absorb (h : e < f) (k l : 𝔐.N) (x : NT 𝔐) : aux e k (aux f l x) = aux f l x := by
  induction x using cases' with
  | z => rw [aux_zero, aux_lt h]
  | s g m b t =>
    rcases lt_trichotomy f g with u | rfl | u
    · rw [aux_lt u, aux_lt (h.trans u)]
    · rw [aux_eq, aux_lt h]
    · rw [aux_gt u, aux_lt h]
theorem aux_add (e : NT 𝔐) (k : 𝔐.N) (x c : NT 𝔐) : aux e k x + c = aux e k (x + c) := by
  induction x using cases' with
  | z => rw [aux_zero, oadd_add]
  | s f m b t =>
    rcases lt_trichotomy e f with u | rfl | u
    · rw [aux_lt u, oadd_add, aux_absorb u]
    · rw [aux_eq, oadd_add, oadd_add, aux_aux]
    · rw [aux_gt u, oadd_add]
theorem add_assoc' (a b c : NT 𝔐) : a + b + c = a + (b + c) := by
  refine ext (ind (R := fun x => ad (ad x b.1) c.1 = ad x (ad b.1 c.1)) (Sig0.pi1 (by odd [fn_ad.app2])) ?_ ?_ a)
  · rw [ad_zero, ad_zero]
  · intro e k a t _ h
    have h : a + b + c = a + (b + c) := ext h
    exact congrArg Subtype.val (show oadd e k a t + b + c = oadd e k a t + (b + c) by rw [oadd_add, aux_add, h, oadd_add])
theorem add_zero' (a : NT 𝔐) : a + 0 = a := by
  refine ext (ind (R := fun x => ad x 0 = x) (Sig0.pi1 (by odd [fn_ad.app2])) (ad_zero _) ?_ a)
  intro e k a t _ h
  have h : a + 0 = a := ext h
  exact congrArg Subtype.val (show oadd e k a t + 0 = oadd e k a t by rw [oadd_add, h, aux_top t])
/-- **(N2)**: an additive monoid. -/
noncomputable instance : AddMonoid (NT 𝔐) where
  add_assoc := add_assoc'
  zero_add := zero_add'
  add_zero := add_zero'
  nsmul := nsmulRec

/-! ### (N3): monotonicity of the sum -/

theorem le_aux (e : NT 𝔐) (k : 𝔐.N) (x : NT 𝔐) : x ≤ aux e k x := by
  induction x using cases' with
  | z => exact zero_le' _
  | s f m b t =>
    rcases lt_trichotomy e f with h | rfl | h
    · rw [aux_lt h]
    · rw [aux_eq, le_oadd]; exact .inr ⟨rfl, .inl (lt_num' _ _)⟩
    · rw [aux_gt h, le_oadd]; exact .inl h
theorem head_le_aux (e : NT 𝔐) (k : 𝔐.N) (x : NT 𝔐) : oadd e k 0 below_zero ≤ aux e k x := by
  induction x using cases' with
  | z => rw [aux_zero]
  | s f m b t =>
    rcases lt_trichotomy e f with h | rfl | h
    · rw [aux_lt h, le_oadd]; exact .inl h
    · rw [aux_eq, le_oadd]; exact .inr ⟨rfl, .inl (lt_num _ _)⟩
    · rw [aux_gt h, le_oadd]; exact .inr ⟨rfl, .inr ⟨rfl, zero_le' _⟩⟩
theorem aux_mono (h : x ≤ y) : aux e k x ≤ aux e k y := by
  induction x using cases' with
  | z => rw [aux_zero]; exact head_le_aux e k y
  | s f l a t =>
    induction y using cases' with
    | z => exact absurd (zero_lt.trans_le h) (lt_irrefl _)
    | s g m b t' =>
      have h' := h
      rw [le_oadd] at h'
      rcases lt_trichotomy e f with u | rfl | u
      · have : e < g := by rcases h' with h' | ⟨rfl, -⟩; exacts [u.trans h', u]
        rw [aux_lt u, aux_lt this]; exact h
      · rcases h' with h' | ⟨rfl, h'⟩
        · rw [aux_eq, aux_lt h', le_oadd]; exact .inl h'
        · rw [aux_eq, aux_eq, le_oadd]
          refine .inr ⟨rfl, h'.imp (fun h => ?_) fun h => ⟨by rw [h.1], h.2⟩⟩
          exact add_lt_add_left (add_lt_add_right h k) 1
      · rw [aux_gt u]
        rcases lt_trichotomy e g with v | rfl | v
        · rw [aux_lt v, le_oadd]; exact .inl v
        · rw [aux_eq, le_oadd]; exact .inr ⟨rfl, .inl (lt_num _ _)⟩
        · rw [aux_gt v, le_oadd]; exact .inr ⟨rfl, .inr ⟨rfl, h⟩⟩
theorem aux_num (h : k < l) (x : NT 𝔐) : aux e k x ≤ aux e l x := by
  induction x using cases' with
  | z => rw [aux_zero, aux_zero, le_oadd]; exact .inr ⟨rfl, .inl h⟩
  | s f m b t =>
    rcases lt_trichotomy e f with u | rfl | u
    · rw [aux_lt u, aux_lt u]
    · rw [aux_eq, aux_eq, le_oadd]; exact .inr ⟨rfl, .inl (add_lt_add_left (add_lt_add_left h m) 1)⟩
    · rw [aux_gt u, aux_gt u, le_oadd]; exact .inr ⟨rfl, .inl h⟩

theorem le_add_l (a b : NT 𝔐) : b ≤ a + b := by
  refine ind (R := fun x => cN b.1 (ad x b.1) ≠ .gt) (Sig0.pi1 (by simp only [ne_eq]; odd [OFn.sig, ofn_cN.app2, fn_ad.app2])) ?_ ?_ a
  · rw [ad_zero]; exact le_refl b
  · intro e k a t _ h
    have h : b ≤ a + b := h
    change b ≤ oadd e k a t + b
    rw [oadd_add]; exact h.trans (le_aux _ _ _)
theorem add_mono_right (h : a ≤ b) (c : NT 𝔐) : c + a ≤ c + b := by
  refine ind (R := fun x => cN (ad x a.1) (ad x b.1) ≠ .gt) (Sig0.pi1 (by simp only [ne_eq]; odd [OFn.sig, ofn_cN.app2, fn_ad.app2])) ?_ ?_ c
  · rw [ad_zero, ad_zero]; exact h
  · intro e k c t _ h
    have h : c + a ≤ c + b := h
    change oadd e k c t + a ≤ oadd e k c t + b
    rw [oadd_add, oadd_add]; exact aux_mono h
theorem le_add_r (a b : NT 𝔐) : a ≤ a + b := by
  have := add_mono_right (zero_le' b) a; rwa [_root_.add_zero] at this
theorem lt_add_pos (a : NT 𝔐) (h : 0 < b) : a < a + b := by
  refine ind (R := fun x => cN x (ad x b.1) = .lt) (Sig0.pi1 (by odd [OFn.sig, ofn_cN.app2, fn_ad.app2])) ?_ ?_ a
  · rw [ad_zero]; exact h
  · intro e k a t _ h
    have h : a < a + b := h
    change oadd e k a t < oadd e k a t + b
    rw [oadd_add]
    generalize a + b = x at h ⊢
    induction x using cases' with
    | z => exact absurd h (not_lt.mpr (zero_le' _))
    | s f m c t' =>
      rcases lt_trichotomy e f with u | rfl | u
      · rw [aux_lt u, lt_oadd]; exact .inl u
      · rw [aux_eq, lt_oadd]; exact .inr ⟨rfl, .inl (lt_num _ _)⟩
      · rw [aux_gt u, lt_oadd]; exact .inr ⟨rfl, .inr ⟨rfl, h⟩⟩
theorem add_pos_iff : 0 < a + b ↔ 0 < a ∨ 0 < b := by
  constructor
  · intro h
    by_contra c
    obtain ⟨c1, c2⟩ := not_or.mp c
    rw [le_antisymm (not_lt.mp c1) (zero_le' _), le_antisymm (not_lt.mp c2) (zero_le' _), _root_.add_zero] at h
    exact lt_irrefl _ h
  · rintro (h | h)
    exacts [h.trans_le (le_add_r a b), h.trans_le (le_add_l a b)]

/-- A sum whose left part lies below ω^e is the right part, or lies below ω^e. -/
theorem absorb_or (t : Below e.1 a.1) (c : NT 𝔐) : a + c = c ∨ Below e.1 (a + c).1 := by
  have key := ind (R := fun x => ∀ e, Below e x → ad x c.1 = c.1 ∨ Below e (ad x c.1)) (Pi1.mk (R := fun v e => Below e (v 0) → ad (v 0) c.1 = c.1 ∨ Below e (ad (v 0) c.1)) (by odd [fn_ad.app2, sig_below.ap2])) ?_ ?_ a
  · exact (key e.1 t).imp ext id
  · intro _ _; exact .inl (ad_zero _)
  · intro f k a t _ ih e s
    have s : cN f.1 e = .lt := by have := s.resolve_left (om_ne _ _ _); rwa [show (oadd f k a t).1 = om f.1 k a.1 from rfl, ex_om] at this
    have R {l : 𝔐.N} {b : NT 𝔐} {t} : Below e (oadd f l b t).1 := .inr (by rw [show (oadd f l b t).1 = om f.1 l b.1 from rfl, ex_om]; exact s)
    change (oadd f k a t + c).1 = c.1 ∨ Below e (oadd f k a t + c).1
    rw [oadd_add]
    rcases ih f.1 t with h | h
    · rw [show a + c = c from ext h]
      induction c using cases' with
      | z => rw [aux_zero]; exact .inr R
      | s g m c t' =>
        rcases lt_trichotomy f g with u | rfl | u
        · rw [aux_lt u]; exact .inl rfl
        · rw [aux_eq]; exact .inr R
        · rw [aux_gt u]; exact .inr R
    · have h : Below f.1 (a + c).1 := h
      rw [aux_top h]; exact .inr R
theorem lt_of_below (t : Below e.1 x.1) (k : 𝔐.N) (b : NT 𝔐) (t') : x < oadd e k b t' := by
  induction x using cases' with
  | z => exact zero_lt
  | s f l a s => exact lt_oadd.mpr (.inl (below_iff.mp t))

/-- **Addition is monotone on the left.** -/
theorem add_mono_left (h : a ≤ b) (c : NT 𝔐) : a + c ≤ b + c := by
  have key := ind (R := fun x => ∀ y, NF y → cN x y ≠ .gt → cN (ad x c.1) (ad y c.1) ≠ .gt)
    (Pi1.mk (R := fun v y => NF y → cN (v 0) y ≠ .gt → cN (ad (v 0) c.1) (ad y c.1) ≠ .gt) (by simp only [ne_eq]; odd [fn_ad.app2, sig_nf.ap1, OFn.sig, ofn_cN.app2])) ?_ ?_ a
  · exact key b.1 b.2 h
  · intro y hy _
    rw [ad_zero]; exact le_add_l ⟨y, hy⟩ c
  · intro e k a t _ ih y hy h
    have ih {b : NT 𝔐} (h : a ≤ b) : a + c ≤ b + c := ih b.1 b.2 h
    revert h
    change oadd e k a t ≤ ⟨y, hy⟩ → oadd e k a t + c ≤ ⟨y, hy⟩ + c
    generalize (⟨y, hy⟩ : NT 𝔐) = b
    intro h
    induction b using cases' with
    | z => exact absurd (zero_lt.trans_le h) (lt_irrefl _)
    | s f l b t' =>
      rcases le_oadd.mp h with v | ⟨rfl, v | ⟨rfl, v⟩⟩
      · rcases absorb_or (below_iff.mpr v) c with u | u
        · rw [u]; exact le_add_l _ _
        · exact ((lt_of_below u l b t').trans_le (le_add_r _ _)).le
      · rw [oadd_add, oadd_add]
        rcases absorb_or t c with u | u
        · rw [u]; exact (aux_mono (le_add_l b c)).trans (aux_num v _)
        · rw [aux_top u]
          refine le_trans ?_ (head_le_aux e l (b + c))
          rw [le_oadd]; exact .inr ⟨rfl, .inl v⟩
      · rw [oadd_add, oadd_add]; exact aux_mono (ih v)
theorem add_mono (h : a ≤ b) (h' : e ≤ f) : a + e ≤ b + f := (add_mono_left h e).trans (add_mono_right h' b)

/-! ### (N4): the powers of ω -/

/-- ω^e. -/
def pw (e : NT 𝔐) : NT 𝔐 := oadd e 0 0 below_zero
/-- a·ω^f. -/
noncomputable def mw (a f : NT 𝔐) : NT 𝔐 := ⟨mp a.1 f.1, nf_mp a.2 f.2⟩

theorem ne_iff : a.1 ≠ 0 ↔ a ≠ 0 := not_congr ⟨fun h => ext h, fun h => by rw [h]; rfl⟩
theorem pos_iff : 0 < a ↔ a ≠ 0 := ⟨fun h => h.ne', fun h => lt_of_le_of_ne (zero_le' a) h.symm⟩
theorem zero_mw (f : NT 𝔐) : mw 0 f = 0 := ext (if_pos rfl)
theorem mw_zero (a : NT 𝔐) : mw a 0 = a := by
  refine ext ?_
  change (if a.1 = 0 then 0 else if (0 : 𝔐.N) = 0 then a.1 else _) = a.1
  by_cases h : a.1 = 0
  · rw [if_pos h, h]
  · rw [if_neg h, if_pos rfl]
theorem mw_oadd (t) (h : f ≠ 0) : mw (oadd e k a t) f = pw (e + f) := by
  refine ext ?_
  change (if om e.1 k a.1 = 0 then 0 else if f.1 = 0 then _ else om (ad (ex (om e.1 k a.1)) f.1) 0 0) = om (ad e.1 f.1) 0 0
  rw [if_neg (om_ne _ _ _), if_neg (ne_iff.mpr h), ex_om]
theorem add_ne (h : f ≠ 0) (e : NT 𝔐) : e + f ≠ 0 := pos_iff.mp (add_pos_iff.mpr (.inr (pos_iff.mpr h)))

/-- ω^(e+f) = ω^e·ω^f. -/
theorem pw_add (e f : NT 𝔐) : pw (e + f) = mw (pw e) f := by
  by_cases h : f = 0
  · subst h; rw [mw_zero, _root_.add_zero]
  · exact (mw_oadd _ h).symm
/-- (a·ω^e)·ω^f = a·ω^(e+f). -/
theorem mw_add (a e f : NT 𝔐) : mw (mw a e) f = mw a (e + f) := by
  induction a using cases' with
  | z => rw [zero_mw, zero_mw, zero_mw]
  | s g k a t =>
    by_cases h : e = 0
    · subst h; rw [mw_zero, _root_.zero_add]
    by_cases h' : f = 0
    · subst h'; rw [mw_zero, _root_.add_zero]
    rw [mw_oadd _ h, mw_oadd _ (add_ne h' e), pw, mw_oadd _ h', _root_.add_assoc]
theorem one_mw (f : NT 𝔐) : mw (pw 0) f = pw f := by rw [← pw_add, _root_.zero_add]
theorem mw_pos : 0 < mw a f ↔ 0 < a := by
  induction a using cases' with
  | z => rw [zero_mw]
  | s g k a t =>
    by_cases h : f = 0
    · subst h; rw [mw_zero]
    · rw [mw_oadd _ h]; exact iff_of_true zero_lt zero_lt
theorem pw_mono (h : e ≤ f) : pw e ≤ pw f := by
  rcases h.lt_or_eq with h | rfl
  · exact (lt_oadd.mpr (.inl h)).le
  · exact le_refl _
theorem le_mw (a f : NT 𝔐) : a ≤ mw a f := by
  induction a using cases' with
  | z => exact zero_le' _
  | s g k a t =>
    by_cases h : f = 0
    · subst h; rw [mw_zero]
    · rw [mw_oadd _ h]; exact (lt_oadd.mpr (.inl (lt_add_pos g (pos_iff.mpr h)))).le
theorem one_le (h : 0 < a) : pw 0 ≤ a := by
  induction a using cases' with
  | z => exact absurd h (lt_irrefl _)
  | s g k a t =>
    rw [pw, le_oadd]
    rcases (zero_le' g).lt_or_eq with u | u
    · exact .inl u
    · rcases (_root_.zero_le (a := k)).lt_or_eq with v | v
      exacts [.inr ⟨u, .inl v⟩, .inr ⟨u, .inr ⟨v, zero_le' _⟩⟩]
theorem pw_le_mw (h : 0 < a) (f : NT 𝔐) : pw f ≤ mw a f := by
  by_cases u : f = 0
  · subst u; rw [mw_zero]; exact one_le h
  · induction a using cases' with
    | z => exact absurd h (lt_irrefl _)
    | s g k a t => rw [mw_oadd _ u]; exact pw_mono (le_add_l g f)
theorem mw_mono (h : a ≤ b) (h' : e ≤ f) : mw a e ≤ mw b f := by
  have right : mw b e ≤ mw b f := by
    induction b using cases' with
    | z => rw [zero_mw]; exact zero_le' _
    | s g k b t =>
      by_cases u : e = 0
      · subst u; rw [mw_zero]; exact le_mw _ _
      have v : f ≠ 0 := pos_iff.mp ((pos_iff.mpr u).trans_le h')
      rw [mw_oadd _ u, mw_oadd _ v]; exact pw_mono (add_mono_right h' g)
  refine le_trans ?_ right
  by_cases u : e = 0
  · subst u; rwa [mw_zero, mw_zero]
  induction a using cases' with
  | z => rw [zero_mw]; exact zero_le' _
  | s g k a t =>
    induction b using cases' with
    | z => exact absurd (zero_lt.trans_le h) (lt_irrefl _)
    | s g' l b t' =>
      rw [mw_oadd _ u, mw_oadd _ u]
      apply pw_mono
      rcases le_oadd.mp h with h | ⟨rfl, -⟩
      exacts [add_mono_left h.le e, le_refl _]
/-- The leading exponent is below the notation. -/
theorem exp_lt (e : NT 𝔐) (k : 𝔐.N) (a : NT 𝔐) (t) : e < oadd e k a t := by
  have key := ind (R := fun x => ∀ p, cN x (om x (fst p) (snd p)) = .lt) (Pi1.mk (R := fun v p => cN (v 0) (om (v 0) (fst p) (snd p)) = .lt) (by odd [OFn.sig, ofn_cN.app2, Fn.om])) ?_ ?_ e
  · have := key (pair k a.1); rw [fst_pair, snd_pair] at this; exact this
  · intro p; rcases cN_zero (om 0 (fst p) (snd p)) with h | h
    · exact absurd h.2 (om_ne _ _ _)
    · exact h.1
  · intro f l b t ih _ p
    change cN (om f.1 l b.1) (om (om f.1 l b.1) _ _) = .lt
    have := ih (pair l b.1); rw [fst_pair, snd_pair] at this
    rw [cN_om, this]; rfl
/-- a < ω^a. -/
theorem lt_pw (a : NT 𝔐) : a < pw a := by
  induction a using cases' with
  | z => exact zero_lt
  | s e k a t => exact lt_oadd.mpr (.inl (exp_lt e k a t))
end NT
end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.NT.mw_mono
#print axioms LogicUnity.CrossRepo.WeakBase.NT.lt_pw
