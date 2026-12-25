import RoadWeakBaseUnprovPaCal
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetEmb

/-!
# WEAK BASE: derivations of PAT go into the usual coded Peano arithmetic, in every model of RCA₀

* `un A`, `dn' A`: the formula A of PAT, and its negation, with ⊥, → and ∀ only: s ≠ t is ¬ s = t, A ∨ B is ¬A → B, A ∧ B is ¬(A → ¬B), ∃xA is ¬∀x¬A. One of the two is always the negation of the other (`un_dn`), and `un (ng A) = dn' A`.
* `ds l`: for a list l of formulas, ¬A₁ → (¬A₂ → … → ⊥). `ds_in`, **`ds_el`**: its rules, for lists of the model.
* **`der_hv`**: if d is a derivation of PAT, the usual system derives `ds (need d)`. Σ⁰₁ induction on d; one case for each rule and axiom. The two axioms for equal terms in sums and products are `add_cg`, `mul_cg`.
* **`pat_pa`**: so a derivation of the empty sequent gives one of ⊥. With `hder_bot`: `pat_iff`, the two are equivalent.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gtz.Hil
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Gtz.Std RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐] {A B C F G s t x y a k K c l D X : 𝔐.N} {Γ : List 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The translation -/

open Classical in
/-- One step: the translation of x and of ¬x, from those of the parts. -/
noncomputable def udT (G : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N :=
  if hd x = L 6 then cons (Eq' (p1 x) (p2 x)) (Im (Eq' (p1 x) (p2 x)) Fa)
  else if hd x = L 7 then cons (Im (Eq' (p1 x) (p2 x)) Fa) (Eq' (p1 x) (p2 x))
  else if hd x = L 8 then cons (Im (Im (hd (G (p1 x))) (tl (G (p2 x)))) Fa) (Im (hd (G (p1 x))) (tl (G (p2 x))))
  else if hd x = L 9 then cons (Im (tl (G (p1 x))) (hd (G (p2 x)))) (Im (Im (tl (G (p1 x))) (hd (G (p2 x)))) Fa)
  else if hd x = L 10 then cons (Al (hd (G (p1 x)))) (Im (Al (hd (G (p1 x)))) Fa)
  else if hd x = L 11 then cons (Im (Al (tl (G (p1 x)))) Fa) (Al (tl (G (p1 x))))
  else 0
theorem ud_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = udT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => udT (fun y => ent s y) x) (by unfold udT; gdd)
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold udT; beta_reduce; rw [val _ (p1_lt x0), val _ (p2_lt x0)]
noncomputable def ud (x : 𝔐.N) : 𝔐.N := ud_ex.choose x
theorem fn_ud : Fn fun v : Fin 1 → 𝔐.N => ud (v 0) := ud_ex.choose_spec.1
theorem ud_def (h : x ≠ 0) : ud x = udT ud x := ud_ex.choose_spec.2 x h
/-- **A in the usual form**, and **¬A in the usual form**. -/
noncomputable def un (x : 𝔐.N) : 𝔐.N := hd (ud x)
noncomputable def dn' (x : 𝔐.N) : 𝔐.N := tl (ud x)
theorem fn_un : Fn fun v : Fin 1 → 𝔐.N => un (v 0) := (fn_ud.app1 (.var 0)).hd
theorem fn_dn' : Fn fun v : Fin 1 → 𝔐.N => dn' (v 0) := (fn_ud.app1 (.var 0)).tl
@[simp] theorem un_Eq : un (Eq' s t) = Eq' s t := by rw [un, ud_def (nd_ne _ _ _), udT]; simp
@[simp] theorem dn_Eq : dn' (Eq' s t) = Im (Eq' s t) Fa := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp
@[simp] theorem un_Ne : un (Ne' s t) = Im (Eq' s t) Fa := by rw [un, ud_def (nd_ne _ _ _), udT]; simp
@[simp] theorem dn_Ne : dn' (Ne' s t) = Eq' s t := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp
@[simp] theorem un_An : un (An A B) = Im (Im (un A) (dn' B)) Fa := by rw [un, ud_def (nd_ne _ _ _), udT]; simp [un, dn']
@[simp] theorem dn_An : dn' (An A B) = Im (un A) (dn' B) := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp [un, dn']
@[simp] theorem un_Or : un (Or' A B) = Im (dn' A) (un B) := by rw [un, ud_def (nd_ne _ _ _), udT]; simp [un, dn']
@[simp] theorem dn_Or : dn' (Or' A B) = Im (Im (dn' A) (un B)) Fa := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp [un, dn']
@[simp] theorem un_Al : un (Al F) = Al (un F) := by rw [un, ud_def (nd_ne _ _ _), udT]; simp [un]
@[simp] theorem dn_Al : dn' (Al F) = Im (Al (un F)) Fa := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp [un]
@[simp] theorem un_Ex : un (Ex' F) = Im (Al (dn' F)) Fa := by rw [un, ud_def (nd_ne _ _ _), udT]; simp [dn']
@[simp] theorem dn_Ex : dn' (Ex' F) = Al (dn' F) := by rw [dn', ud_def (nd_ne _ _ _), udT]; simp [dn']

theorem hf_un (h : Fm K A) : Hf K (un A) ∧ Hf K (dn' A) :=
  fm_ind (R := fun A K _ => Hf K (un A) ∧ Hf K (dn' A)) (by gdd [sig_hf.ap2, fn_un.app1, fn_dn'.app1]) (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ a b => by simp [a, b])
    (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ a => by simp [a]) (fun _ _ _ _ a => by simp [a]) h 0
theorem un_ng (h : Fm K A) : un (ng A) = dn' A ∧ dn' (ng A) = un A :=
  fm_ind (R := fun A _ _ => un (ng A) = dn' A ∧ dn' (ng A) = un A) (by gdd [fn_ng.app1, fn_un.app1, fn_dn'.app1]) (by simp) (by simp)
    (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ a => by simp [a]) (fun _ _ _ _ a => by simp [a]) h 0
theorem un_ins (h : Fm K A) (c k : 𝔐.N) : un (ins c k A) = ins c k (un A) ∧ dn' (ins c k A) = ins c k (dn' A) :=
  fm_ind (R := fun A _ k => un (ins c k A) = ins c k (un A) ∧ dn' (ins c k A) = ins c k (dn' A)) (by gdd [fn_ins.app3, fn_un.app1, fn_dn'.app1]) (by simp) (by simp)
    (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ _ _ a b => by simp [a, b]) (fun _ _ _ _ a => by simp [a]) (fun _ _ _ _ a => by simp [a]) h k
theorem oc_un (h : Fm K A) (o : ¬ Oc a A) : ¬ Oc a (un A) ∧ ¬ Oc a (dn' A) :=
  fm_ind (R := fun A _ _ => ¬ Oc a A → ¬ Oc a (un A) ∧ ¬ Oc a (dn' A)) (by gdd [sig_oc.ap2, fn_un.app1, fn_dn'.app1]) (fun _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ => by simp)
    (fun _ _ _ _ _ _ a b => by simp only [oc_An, un_An, dn_An, oc_Or, oc_Ne, oc_cst]; tauto) (fun _ _ _ _ _ _ a b => by simp only [un_Or, dn_Or, oc_Or, oc_Ne, oc_cst]; tauto)
    (fun _ _ _ _ a => by simp only [oc_Al, un_Al, dn_Al, oc_Or, oc_Ne, oc_cst]; tauto) (fun _ _ _ _ a => by simp only [oc_Al, oc_Ex, un_Ex, dn_Ex, oc_Or, oc_Ne, oc_cst]; tauto) h 0 o
/-- **One of the two is the negation of the other.** -/
theorem un_dn (h : Fm K A) : dn' A = Im (un A) Fa ∨ un A = Im (dn' A) Fa := by
  rcases fm_iff.mp h with ⟨e | e, -⟩ | ⟨e | e, -⟩ | ⟨e | e, -⟩ <;> rw [e] <;> simp
theorem clash (f : Fm K A) (h : HG Γ (un A)) (k : HG Γ (dn' A)) : HG Γ Fa := by
  rcases un_dn f with e | e
  · rw [e] at k; exact k.mp h
  · rw [e] at h; exact h.mp k

/-! ### Lists of formulas -/

theorem ds_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, F x = open Classical in if x = 0 then Fa else Im (Im (un (hd x)) Fa) (F (tl x)) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then Fa else Im (Im (un (hd x)) Fa) (ent s (tl x))) (by gdd [fn_un.app1])
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]
  by_cases x0 : x = 0
  · simp [x0]
  · simp only [if_neg x0]; rw [val _ (tl_lt x0)]
/-- **¬A₁ → (¬A₂ → … → ⊥)** for the list A₁, A₂, …. -/
noncomputable def ds (l : 𝔐.N) : 𝔐.N := ds_ex.choose l
theorem fn_ds : Fn fun v : Fin 1 → 𝔐.N => ds (v 0) := ds_ex.choose_spec.1
theorem ds_z : ds (0 : 𝔐.N) = Fa := by rw [ds, ds_ex.choose_spec.2, if_pos rfl]
theorem ds_c (h : l ≠ 0) : ds l = Im (Im (un (hd l)) Fa) (ds (tl l)) := by rw [ds, ds_ex.choose_spec.2, if_neg h]; rfl
/-- The entries of l are formulas. -/
def Fl (l : 𝔐.N) : Prop := ∀ X, Mem X l → Fm 0 X
theorem mem_hd (h : l ≠ 0) : Mem (hd l) l := mem_iff.mpr ⟨h, .inl rfl⟩
theorem mem_tl (h : l ≠ 0) (m : Mem X (tl l)) : Mem X l := mem_iff.mpr ⟨h, .inr m⟩
theorem hf_ds (h : Fl l) : Hf 0 (ds l) := by
  refine list_ind (R := fun l => (∀ X, X < l → Mem X l → Fm 0 X) → Hf 0 (ds l)) (by gdd [sig_mem.ap2, sig_fm.ap2, sig_hf.ap2, fn_ds.app1]) (fun _ => by rw [ds_z]; exact hf_fa) (fun l l0 ih h => ?_) l fun X _ => h X
  have h' X (m : Mem X l) := h X (mem_lt m) m
  rw [ds_c l0, hf_im, hf_ne]
  exact ⟨(hf_un (h' _ (mem_hd l0))).1, ih fun X _ m => h' X (mem_tl l0 m)⟩
theorem oc_ds (h : Fl l) (o : ∀ X, Mem X l → ¬ Oc a X) : ¬ Oc a (ds l) := by
  refine list_ind (R := fun l => (∀ X, X < l → Mem X l → Fm 0 X ∧ ¬ Oc a X) → ¬ Oc a (ds l)) (by gdd [sig_mem.ap2, sig_fm.ap2, sig_oc.ap2, fn_ds.app1]) (fun _ => by rw [ds_z]; simp) (fun l l0 ih h => ?_) l fun X _ m => ⟨h X m, o X m⟩
  have h' X (m : Mem X l) := h X (mem_lt m) m
  have a := oc_un (h' _ (mem_hd l0)).1 (h' _ (mem_hd l0)).2
  have b := ih fun X _ m => h' X (mem_tl l0 m)
  rw [ds_c l0]; simp only [oc_Or, oc_Ne, oc_cst]; tauto
/-- Induction for "the usual system derives F x", F a function of the model. -/
theorem hv_ind {P : 𝔐.N → Prop} {H : 𝔐.N → 𝔐.N} (hP : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) (hH : Fn fun v : Fin 1 → 𝔐.N => H (v 0)) (s : ∀ x, (∀ y, y < x → P y → Hv (H y)) → P x → Hv (H x)) (x : 𝔐.N) (h : P x) : Hv (H x) := by
  obtain ⟨e, r⟩ := ex_ind (R := fun x _ e => P x → HDer e ∧ fml e = H x) (by gdd [hP.ap1, sig_hder.ap1, fn_fml.app1, hH.app1]) x (fun y ih k lk => by
    by_cases p : P y
    · obtain ⟨e, r⟩ := s y (fun z l pz => by obtain ⟨e, r⟩ := ih z l k ((add_le_add_right l.le k).trans lk); exact ⟨e, r pz⟩) p
      exact ⟨e, fun _ => r⟩
    · exact ⟨0, fun q => absurd q p⟩) x 0 (by rw [zero_add])
  exact ⟨e, r h⟩
/-- Each entry implies `ds l`. -/
theorem ds_in (h : Fl l) (m : Mem A l) : Hv (Im (un A) (ds l)) := by
  have f := (hf_un (h _ m)).1
  refine hv_ind (P := fun l => (∀ X, X < l → Mem X l → Fm 0 X) ∧ Mem A l) (H := fun l => Im (un A) (ds l)) (by gdd [sig_mem.ap2, sig_fm.ap2]) (by gdd [fn_ds.app1]) (fun l ih h => ?_) l ⟨fun X _ => h X, m⟩
  obtain ⟨h, m⟩ := h
  have h : Fl l := fun X m => h X (mem_lt m) m
  obtain ⟨l0, m⟩ := mem_iff.mp m
  have ht : Fl (tl l) := fun X m => h X (mem_tl l0 m)
  have fh := (hf_un (h _ (mem_hd l0))).1
  rw [ds_c l0]
  have o : OK [Im (un (hd l)) Fa, un A] := (ok_nil.cons f).cons (hf_ne.mpr fh)
  change HG [Im (un (hd l)) Fa, un A] (ds (tl l))
  rcases m with e | m
  · have b : HG [Im (un (hd l)) Fa, un A] (Im (un (hd l)) Fa) := HG.at o List.mem_cons_self
    have b' : HG [Im (un (hd l)) Fa, un A] (un (hd l)) := by rw [← e]; exact HG.at (by rw [e]; rwa [e] at o) (by simp)
    exact HG.exf (b.mp b') (hf_ds ht)
  · exact ((ih _ (tl_lt l0) ⟨fun X _ => ht X, m⟩).up o).mp (HG.at o (by simp))
/-- **What follows from each entry follows from `ds l`.** -/
theorem ds_im (g : Fl l) (c : Hf 0 C) (e : ∀ X, Mem X l → Hv (Im (un X) C)) : Hv (Im (ds l) C) := by
  refine hv_ind (P := fun k => ∀ X, X < k → Mem X k → Mem X l) (H := fun k => Im (ds k) C) (by gdd [sig_mem.ap2]) (by gdd [fn_ds.app1]) (fun k ih s => ?_) l fun X _ m => m
  have s : ∀ X, Mem X k → Mem X l := fun X m => s X (mem_lt m) m
  have fk : Fl k := fun X m => g X (s X m)
  by_cases k0 : k = 0
  · subst k0; rw [ds_z]
    exact HG.exf (Γ := [Fa]) (HG.at (ok_nil.cons hf_fa) (by simp)) c
  have ft : Fl (tl k) := fun X m => fk X (mem_tl k0 m)
  have i := ih _ (tl_lt k0) fun X _ m => s X (mem_tl k0 m)
  have q := e _ (s _ (mem_hd k0))
  have fh := (hf_un (fk _ (mem_hd k0))).1
  have fd := hf_ds fk
  rw [ds_c k0] at fd ⊢
  -- if ¬C, then ¬A₁, so the rest, so C
  change HG [Im (Im (un (hd k)) Fa) (ds (tl k))] C
  refine HG.byc ?_
  have o : OK [Im C Fa, Im (Im (un (hd k)) Fa) (ds (tl k))] := (ok_nil.cons fd).cons (hf_ne.mpr c)
  have n : HG [Im C Fa, Im (Im (un (hd k)) Fa) (ds (tl k))] (Im (un (hd k)) Fa) := by
    have o' := o.cons fh
    have a : HG [un (hd k), Im C Fa, Im (Im (un (hd k)) Fa) (ds (tl k))] (Im C Fa) := HG.at o' (by simp)
    have b : HG [un (hd k), Im C Fa, Im (Im (un (hd k)) Fa) (ds (tl k))] (un (hd k)) := HG.at o' (by simp)
    exact a.mp ((q.up o').mp b)
  have a : HG [Im C Fa, Im (Im (un (hd k)) Fa) (ds (tl k))] (Im C Fa) := HG.at o (by simp)
  have b : HG [Im C Fa, Im (Im (un (hd k)) Fa) (ds (tl k))] (Im (Im (un (hd k)) Fa) (ds (tl k))) := HG.at o (by simp)
  exact a.mp ((i.up o).mp (b.mp n))
theorem ds_el (h : Hv (ds l)) (g : Fl l) (c : Hf 0 C) (e : ∀ X, Mem X l → Hv (Im (un X) C)) : Hv C := (ds_im g c e).mp h

/-! ### The rules of PAT -/

/-- D is implied by each entry of l. -/
def Im1 (l D : 𝔐.N) : Prop := Hf 0 D ∧ ∀ X, Mem X l → Hv (Im (un X) D)
theorem Im1.hit (h : Im1 l D) (m : Mem X l) (k : HG Γ (un X)) : HG Γ D := ((h.2 X m).up k.fo.1).mp k
/-- X, in the assumptions, gives D. -/
theorem Im1.th (h : Im1 l D) (o : OK Γ) (m : Mem X l) (k : un X ∈ Γ) : HG Γ D := h.hit m (HG.at o k)
/-- With s ≠ t in the list, s = t may be assumed. -/
theorem Im1.ne (h : Im1 l D) (m : Mem (Ne' s t) l) (k : HG (Eq' s t :: Γ) D) : HG Γ D := by
  have o := k.fo.1
  have n : Hf 0 (Im D Fa) := hf_ne.mpr h.1
  refine HG.byc (Γ := Γ) (A := D) ?_
  have o1 : OK (Im D Fa :: Γ) := o.tl.cons n
  have a : HG (Im D Fa :: Γ) (Im D Fa) := HG.at o1 (by simp)
  suffices q : HG (Im D Fa :: Γ) (Im (Eq' s t) Fa) from HG.mp (B := Fa) a (h.hit m (by rw [un_Ne]; exact q))
  have k' : HG (Im D Fa :: Γ) (Im (Eq' s t) D) := HG.wk (Γ := Γ) k n
  have k2 : HG (Eq' s t :: Im D Fa :: Γ) (Im (Eq' s t) D) := HG.wk (Γ := Im D Fa :: Γ) k' o.hd
  have b : HG (Eq' s t :: Im D Fa :: Γ) D := HG.mp k2 (HG.at (o1.cons o.hd) (by simp))
  have a' : HG (Eq' s t :: Im D Fa :: Γ) (Im D Fa) := HG.wk (Γ := Im D Fa :: Γ) a o.hd
  have q : HG (Eq' s t :: Im D Fa :: Γ) Fa := HG.mp a' b
  exact q
/-- **Each axiom of PAT.** -/
theorem ax_hv {j s t u v : 𝔐.N} (i : Ix j) (hs : Tm 0 s) (ht : Tm 0 t) (hu : Tm 0 u) (hv : Tm 0 v) (h : Im1 (axl j s t u v) D) : Hv D := by
  have E {a b : 𝔐.N} (p : Tm 0 a) (q : Tm 0 b) : OK [Eq' a b] := ok_nil.cons (hf_eq.mpr ⟨p, q⟩)
  have E2 {a b c d : 𝔐.N} (p : Tm 0 a) (q : Tm 0 b) (p' : Tm 0 c) (q' : Tm 0 d) : OK [Eq' c d, Eq' a b] := (E p q).cons (hf_eq.mpr ⟨p', q'⟩)
  have hit {Γ : List 𝔐.N} {a b : 𝔐.N} (m : Mem (Eq' a b) (axl j s t u v)) (k : HG Γ (Eq' a b)) : HG Γ D := h.hit m (by rwa [un_Eq])
  rcases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine h.ne (Γ := []) (s := s) (t := t) (by simp [axl]) (hit (a := s) (b := t) (by simp [axl]) (HG.at (E hs ht) (by simp)))
  · exact hit (Γ := []) (a := s) (b := s) (by simp [axl]) (hv_r hs)
  · refine h.ne (Γ := []) (s := s) (t := t) (by simp [axl]) (h.ne (Γ := [_]) (s := s) (t := u) (by simp [axl]) (hit (a := t) (b := u) (by simp [axl]) ?_))
    have o := E2 hs ht hs hu
    exact HG.eu (r := s) (HG.at o (by simp)) (HG.at o (by simp))
  · refine h.ne (Γ := []) (s := s) (t := t) (by simp [axl]) (hit (a := Sc s) (b := Sc t) (by simp [axl]) (HG.sc (HG.at (E hs ht) (by simp))))
  · refine h.ne (Γ := []) (s := s) (t := t) (by simp [axl]) (h.ne (Γ := [_]) (s := u) (t := v) (by simp [axl]) (hit (a := Ad s u) (b := Ad t v) (by simp [axl]) ?_))
    have o := E2 hs ht hu hv
    exact add_cg (HG.at o (by simp)) (HG.at o (by simp))
  · refine h.ne (Γ := []) (s := s) (t := t) (by simp [axl]) (h.ne (Γ := [_]) (s := u) (t := v) (by simp [axl]) (hit (a := Mu s u) (b := Mu t v) (by simp [axl]) ?_))
    have o := E2 hs ht hu hv
    exact mul_cg (HG.at o (by simp)) (HG.at o (by simp))
  · refine h.ne (Γ := []) (s := Sc s) (t := cst 0) (by simp [axl]) (HG.exf ?_ h.1)
    exact ⟨_, hder_k15.1.mpr ⟨hs, tm_zero, tm_zero⟩, hder_k15.2⟩
  · refine h.ne (Γ := []) (s := Sc s) (t := Sc t) (by simp [axl]) (hit (a := s) (b := t) (by simp [axl]) (HG.pr (HG.at (E (tm_Sc.mpr hs) (tm_Sc.mpr ht)) (by simp))))
  · exact hit (Γ := []) (a := Ad t (cst 0)) (b := t) (by simp [axl]) (e_z ht)
  · exact hit (Γ := []) (a := Ad t (Sc u)) (b := Sc (Ad t u)) (by simp [axl]) (e_S ht hu)
  · exact hit (Γ := []) (a := Mu t (cst 0)) (b := cst 0) (by simp [axl]) (e_mz ht)
  · exact hit (Γ := []) (a := Mu t (Sc u)) (b := Ad (Mu t u) t) (by simp [axl]) (e_mS ht hu)

/-- The entries of an end sequent are formulas. -/
theorem fl_need {d : 𝔐.N} (h : Der d) : Fl (need d) := fun X m => (Gts.der_emb h).2.2 X (mem_lt m) m
/-- **What PAT derives, the usual system derives.** -/
theorem der_hv {d : 𝔐.N} (h : Der d) : Hv (ds (need d)) := by
  refine hv_ind (P := fun d => Der d) (H := fun d => ds (need d)) (by gdd [sig_der.ap1]) (by gdd [fn_ds.app1, fn_need.app1]) (fun d ih H => ?_) d h
  have fl := fl_need H
  have K : Im1 (need d) (ds (need d)) := ⟨hf_ds fl, fun X m => ds_in fl m⟩
  have oD : ∀ a, (∀ X, Mem X (need d) → ¬ Oc a X) → ¬ Oc a (ds (need d)) := fun a => oc_ds fl
  have hD := K.1
  have hN := hf_ne.mpr hD
  -- from a premise: C follows if it follows from each entry of its end sequent
  have pr {e C : 𝔐.N} (l : e < d) (he : Der e) (c : Hf 0 C) (k : ∀ X, Mem X (need e) → HG [un X] C) : Hv C := ds_el (ih e l he) (fl_need he) c k
  have uf {e X : 𝔐.N} (he : Der e) (m : Mem X (need e)) := (hf_un (fl_need he X m)).1
  have l4 : ∀ {j a b c e f}, d = dn j a b c e f → e < d := fun {j a b c e f} g => by
    have := q4_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q4 d = e by rw [g]; simp] at this
  have l5 : ∀ {j a b c e f}, d = dn j a b c e f → f < d := fun {j a b c e f} g => by
    have := q5_lt (x := d) (g ▸ dn_ne _ _ _ _ _ _); rwa [show q5 d = f by rw [g]; simp] at this
  generalize ds (need d) = D at *
  rcases der_cases H with ⟨j, s, t, u, v, g⟩ | ⟨i, A, B, e, g⟩ | ⟨A, B, e, f, g⟩ | ⟨F, t, e, g⟩ | ⟨F, a, e, g⟩ | ⟨F, a, t, e, f, g⟩ | ⟨C, e, f, g⟩
  · rw [g] at H K
    obtain ⟨i, hs, ht, hu, hv⟩ := der_ax.mp H
    rw [need_ax] at K
    exact ax_hv i hs ht hu hv K
  · have H' := H; rw [g] at H'
    obtain ⟨hi, fAB, he⟩ := der_or.mp H'
    obtain ⟨fA, fB⟩ := fm_Or.mp fAB
    have nd X : Mem X (need d) ↔ X = Or' A B ∨ Mem X (need e) ∧ X ≠ open Classical in if i = 0 then A else B := by rw [g]; exact need_or
    refine pr (l4 g) he hD fun X m => ?_
    have fX := uf he m
    by_cases x : X = open Classical in if i = 0 then A else B
    · refine K.hit ((nd _).mpr (.inl rfl)) ?_
      rw [un_Or]
      change HG [dn' A, un X] (un B)
      have o : OK [dn' A, un X] := (ok_nil.cons fX).cons (hf_un fA).2
      by_cases i0 : i = 0
      · rw [if_pos i0] at x; subst x
        exact HG.exf (clash fA (HG.at o (by simp)) (HG.at o (by simp))) (hf_un fB).1
      · rw [if_neg i0] at x; subst x
        exact HG.at o (by simp)
    · exact K.th (ok_nil.cons fX) ((nd _).mpr (.inr ⟨m, x⟩)) (by simp)
  · have H' := H; rw [g] at H'
    obtain ⟨fAB, he, hf⟩ := der_and.mp H'
    obtain ⟨fA, fB⟩ := fm_An.mp fAB
    have nd X : Mem X (need d) ↔ X = An A B ∨ Mem X (need e) ∧ X ≠ A ∨ Mem X (need f) ∧ X ≠ B := by rw [g]; exact need_and
    have uB := (hf_un fB).1
    have h1 : Hv (Im (un B) D) := pr (l4 g) he (hf_im.mpr ⟨uB, hD⟩) fun X m => by
      change HG [un B, un X] D
      have o : OK [un B, un X] := (ok_nil.cons (uf he m)).cons uB
      by_cases x : X = A
      · subst x
        refine K.hit ((nd _).mpr (.inl rfl)) ?_
        rw [un_An]
        change HG [Im (un X) (dn' B), un B, un X] Fa
        have o' : OK [Im (un X) (dn' B), un B, un X] := o.cons (hf_im.mpr ⟨(hf_un fA).1, (hf_un fB).2⟩)
        have a : HG [Im (un X) (dn' B), un B, un X] (Im (un X) (dn' B)) := HG.at o' (by simp)
        exact clash fB (HG.at o' (by simp)) (a.mp (HG.at o' (by simp)))
      · exact K.th o ((nd _).mpr (.inr (.inl ⟨m, x⟩))) (by simp)
    refine pr (l5 g) hf hD fun X m => ?_
    by_cases x : X = B
    · subst x; exact h1
    · exact K.th (ok_nil.cons (uf hf m)) ((nd _).mpr (.inr (.inr ⟨m, x⟩))) (by simp)
  · have H' := H; rw [g] at H'
    obtain ⟨fE, ht, he⟩ := der_ex.mp H'
    have fF : Fm 1 F := by have := fm_Ex.mp fE; rwa [zero_add] at this
    have nd X : Mem X (need d) ↔ X = Ex' F ∨ Mem X (need e) ∧ X ≠ ins t 0 F := by rw [g]; exact need_exi
    refine pr (l4 g) he hD fun X m => ?_
    have fX := uf he m
    by_cases x : X = ins t 0 F
    · refine K.hit ((nd _).mpr (.inl rfl)) ?_
      rw [un_Ex]
      change HG [Al (dn' F), un X] Fa
      have o : OK [Al (dn' F), un X] := (ok_nil.cons fX).cons (hf_al.mpr (by rw [zero_add]; exact (hf_un fF).2))
      have a : HG [Al (dn' F), un X] (Al (dn' F)) := HG.at o (by simp)
      have b := a.inst ht
      rw [← (un_ins fF t 0).2, ← x] at b
      exact clash (fl_need he X m) (HG.at o (by simp)) b
    · exact K.th (ok_nil.cons fX) ((nd _).mpr (.inr ⟨m, x⟩)) (by simp)
  · have H' := H; rw [g] at H'
    obtain ⟨fA, he, oF, oX⟩ := der_all.mp H'
    have fF : Fm 1 F := by have := fm_Al.mp fA; rwa [zero_add] at this
    have nd X : Mem X (need d) ↔ X = Al F ∨ Mem X (need e) ∧ X ≠ ins (fv a) 0 F := by rw [g]; exact need_all
    have aD : ¬ Oc a (Im D Fa) := by
      have := oD a fun X m => by
        rcases (nd X).mp m with rfl | ⟨m, x⟩
        · rwa [oc_Al]
        · exact oX X m x
      simp only [oc_Or, oc_Ne, oc_cst]; tauto
    have fI : Hf 0 (ins (fv a) 0 (un F)) := hf_ins tm_fv (by rw [zero_add]; exact (hf_un fF).1)
    have h1 : Hv (Im (Im D Fa) (ins (fv a) 0 (un F))) := pr (l4 g) he (hf_im.mpr ⟨hN, fI⟩) fun X m => by
      change HG [Im D Fa, un X] (ins (fv a) 0 (un F))
      have o : OK [Im D Fa, un X] := (ok_nil.cons (uf he m)).cons hN
      by_cases x : X = ins (fv a) 0 F
      · rw [← (un_ins fF _ 0).1, ← x]; exact HG.at o (by simp)
      · have n : HG [Im D Fa, un X] (Im D Fa) := HG.at o (by simp)
        exact HG.exf (n.mp (K.th o ((nd _).mpr (.inr ⟨m, x⟩)) (by simp))) fI
    have h2 : HG [Im D Fa] (Al (un F)) := h1.gen (hf_un fF).1 aD (oc_un fF oF).1
    have n : HG [Im D Fa] (Im D Fa) := HG.at (ok_nil.cons hN) (by simp)
    exact HG.byc (Γ := []) (n.mp (K.hit ((nd _).mpr (.inl rfl)) (by rwa [un_Al])))
  · have H' := H; rw [g] at H'
    obtain ⟨fF, ht, he, hf, oF, oX⟩ := der_ind.mp H'
    have nd X : Mem X (need d) ↔ X = ins t 0 F ∨ Mem X (need e) ∧ X ≠ ins (cst 0) 0 F ∨ Mem X (need f) ∧ X ≠ ng (ins (fv a) 0 F) ∧ X ≠ ins (Sc (fv a)) 0 F := by rw [g]; exact need_ind
    have uF := (hf_un fF).1
    have I {c : 𝔐.N} (hc : Tm 0 c) : Hf 0 (ins c 0 (un F)) := hf_ins hc (by rw [zero_add]; exact uF)
    have n : HG [Im D Fa] (Im D Fa) := HG.at (ok_nil.cons hN) (by simp)
    -- the first premise
    have h0 : HG [Im D Fa] (ins (cst 0) 0 (un F)) := pr (l4 g) he (hf_im.mpr ⟨hN, I tm_zero⟩) fun X m => by
      change HG [Im D Fa, un X] (ins (cst 0) 0 (un F))
      have o : OK [Im D Fa, un X] := (ok_nil.cons (uf he m)).cons hN
      by_cases x : X = ins (cst 0) 0 F
      · rw [← (un_ins fF _ 0).1, ← x]; exact HG.at o (by simp)
      · have n : HG [Im D Fa, un X] (Im D Fa) := HG.at o (by simp)
        exact HG.exf (n.mp (K.th o ((nd _).mpr (.inr (.inl ⟨m, x⟩))) (by simp))) (I tm_zero)
    -- the second premise. Its other entries form a list r without a; D may contain a (in t, or from the first premise)
    let r := rem (ng (ins (fv a) 0 F)) (rem (ins (Sc (fv a)) 0 F) (need f))
    have mr X : Mem X r ↔ (Mem X (need f) ∧ X ≠ ins (Sc (fv a)) 0 F) ∧ X ≠ ng (ins (fv a) 0 F) := by simp only [r, mem_rem]
    have fr : Fl r := fun X m => fl_need hf X ((mr X).mp m).1.1
    have K' : Im1 r (ds r) := ⟨hf_ds fr, fun X m => ds_in fr m⟩
    have aE : ¬ Oc a (ds r) := oc_ds fr fun X m => let q := (mr X).mp m; oX X q.1.1 q.2 q.1.2
    have rD : Hv (Im (ds r) D) := by
      exact ds_im fr hD fun X m => let q := (mr X).mp m; K.2 X ((nd _).mpr (.inr (.inr ⟨q.1.1, q.2, q.1.2⟩)))
    generalize ds r = E at K' aE rD
    have hE := K'.1
    have hN' := hf_ne.mpr hE
    have Ia := I (tm_fv (a := a)); have Is := I (tm_Sc.mpr (tm_fv (a := a)))
    have h1 : HG [Im E Fa] (Im (ins (fv a) 0 (un F)) (ins (Sc (fv a)) 0 (un F))) := pr (l5 g) hf (hf_im.mpr ⟨hN', hf_im.mpr ⟨Ia, Is⟩⟩) fun X m => by
      change HG [ins (fv a) 0 (un F), Im E Fa, un X] (ins (Sc (fv a)) 0 (un F))
      have o : OK [ins (fv a) 0 (un F), Im E Fa, un X] := ((ok_nil.cons (uf hf m)).cons hN').cons Ia
      by_cases x : X = ng (ins (fv a) 0 F)
      · have fI : Fm 0 (ins (fv a) 0 F) := fm_ins tm_fv (by rwa [zero_add])
        have p : HG [ins (fv a) 0 (un F), Im E Fa, un X] (ins (fv a) 0 (un F)) := HG.at o (by simp)
        have q : HG [ins (fv a) 0 (un F), Im E Fa, un X] (un X) := HG.at o (by simp)
        have q' : HG [ins (fv a) 0 (un F), Im E Fa, un X] (dn' (ins (fv a) 0 F)) := by rw [← (un_ng fI).1, ← x]; exact q
        exact HG.exf (clash fI (by rw [(un_ins fF _ 0).1]; exact p) q') Is
      by_cases x' : X = ins (Sc (fv a)) 0 F
      · have q : HG [ins (fv a) 0 (un F), Im E Fa, un X] (un X) := HG.at o (by simp)
        have e : un X = ins (Sc (fv a)) 0 (un F) := by rw [x', (un_ins fF _ 0).1]
        exact e ▸ q
      · have n : HG [ins (fv a) 0 (un F), Im E Fa, un X] (Im E Fa) := HG.at o (by simp)
        exact HG.exf (n.mp (K'.th o ((mr _).mpr ⟨⟨m, x'⟩, x⟩) (by simp))) Is
    -- so ¬E → ∀x(A → A(Sx)), and ¬D → ¬E
    have l : (0 : 𝔐.N) < 1 := lt01
    have h2 : HG [Im E Fa] (Al (Im (un F) (nxt 0 (un F)))) := Hv.gen (a := a) (by rw [ins_Or, ins_nxt uF]; exact h1) (hf_im.mpr ⟨uF, hf_nxt uF l⟩)
      (by simp only [oc_Or, oc_Ne, oc_cst]; tauto) (by rw [oc_Or]; exact fun h => h.elim (oc_un fF oF).1 (oc_nxt (oc_un fF oF).1 0 uF))
    have o : OK [Im D Fa] := ok_nil.cons hN
    have nE : HG [Im D Fa] (Im E Fa) := by
      have o' : OK [E, Im D Fa] := o.cons hE
      have p : HG [E, Im D Fa] (Im D Fa) := HG.at o' (by simp)
      exact p.mp ((rD.up o').mp (HG.at o' (by simp)))
    have h3 : HG [Im D Fa] (Al (Im (un F) (nxt 0 (un F)))) := HG.mp (Hv.up h2 o) nE
    have h4 : HG [Im D Fa] (ins t 0 (un F)) := (HG.mp (HG.mp (Hv.up ⟨_, hder_k13.1.mpr uF, hder_k13 (b := 0) (c := 0).2⟩ o) h0) h3).inst ht
    exact HG.byc (Γ := []) (n.mp (K.hit ((nd _).mpr (.inl rfl)) (by rw [(un_ins fF _ 0).1]; exact h4)))
  · have H' := H; rw [g] at H'
    obtain ⟨fC, he, hf⟩ := der_cut.mp H'
    have nd X : Mem X (need d) ↔ Mem X (need e) ∧ X ≠ C ∨ Mem X (need f) ∧ X ≠ ng C := by rw [g]; exact need_cut
    have dC := (hf_un fC).2
    have h1 : Hv (Im (dn' C) D) := pr (l4 g) he (hf_im.mpr ⟨dC, hD⟩) fun X m => by
      change HG [dn' C, un X] D
      have o : OK [dn' C, un X] := (ok_nil.cons (uf he m)).cons dC
      by_cases x : X = C
      · subst x; exact HG.exf (clash fC (HG.at o (by simp)) (HG.at o (by simp))) hD
      · exact K.th o ((nd _).mpr (.inl ⟨m, x⟩)) (by simp)
    refine pr (l5 g) hf hD fun X m => ?_
    by_cases x : X = ng C
    · change Hv (Im (un X) D); rw [x, (un_ng fC).1]; exact h1
    · exact K.th (ok_nil.cons (uf hf m)) ((nd _).mpr (.inr ⟨m, x⟩)) (by simp)

/-- **A derivation of the empty sequent in PAT gives a derivation of ⊥ in the usual system.** -/
theorem pat_pa (h : ∃ d : 𝔐.N, Der d ∧ need d = 0) : ∃ d : 𝔐.N, HDer d ∧ fml d = Fa := by
  obtain ⟨d, h, e⟩ := h
  have := der_hv h
  rwa [e, ds_z] at this
/-- **The two systems are inconsistent together**, in every model of RCA₀. -/
theorem pat_iff : (∃ d : 𝔐.N, Der d ∧ need d = 0) ↔ ∃ d : 𝔐.N, HDer d ∧ fml d = Fa := ⟨pat_pa, fun ⟨_, h, e⟩ => hder_bot h e⟩
end LogicUnity.CrossRepo.WeakBase.Gtz.Hil
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.Hil.pat_iff
