import LogicUnity.CrossRepo.RoadWeakBaseUnprovCode

/-!
# WEAK BASE: what `PAx` derives, PAT derives on codes, in every model of RCA₀ (condition D1)

* `Bd Γ`: the set Γ of codes is bounded, so there are new variables for it.
* `Dv.refl`, `Dv.symm`, `Dv.trans`, `Dv.cT_congr`: equality. **`leib`**: equal closed terms may be replaced in a formula.
* **`dv_of_drv`**: each rule of the calculus `Drv` on codes. **`dv_ax`**: each axiom of `PAx`.
* **`dv_of_prv`**: if `Prv PAx φ`, then `Dv {cS φ}` in every model of RCA₀.

The derivation in `Prv` is an object of Lean; in a model with nonstandard numbers the derivation on codes that is found here has a standard code.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Unprov
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Gtz.Std
variable {𝔐 : Model.{u}} [RCA0 𝔐] {Γ Δ : Set 𝔐.N} {A B s t u s' t' a x y : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Inclusions between sets that are written out. -/
macro "stt" : tactic => `(tactic| (intro X; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]; tauto))

/-! ### Bounded sets of codes, new variables -/

def Bd (Γ : Set 𝔐.N) : Prop := ∃ b, ∀ X ∈ Γ, X ≤ b
theorem bd_empty : Bd (∅ : Set 𝔐.N) := ⟨0, fun _ h => h.elim⟩
theorem Bd.ins (h : Bd Γ) (A : 𝔐.N) : Bd (insert A Γ) := by
  obtain ⟨b, h⟩ := h
  refine ⟨b + A, ?_⟩
  rintro X (rfl | m)
  exacts [le_add_self, (h X m).trans le_self_add]
/-- A variable that occurs in no formula of Γ. -/
theorem Bd.new (h : Bd Γ) : ∃ a, ∀ X ∈ Γ, ¬ Oc a X := by obtain ⟨b, h⟩ := h; exact ⟨b, fun X m o => (oc_lt o).not_ge (h X m)⟩

/-! ### Equality -/

theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.idm (h : Fo A) (p : A ∈ Γ) (q : ng A ∈ Γ) : Dv Γ := h.idn.mono (by rintro X (rfl | rfl); exacts [p, q])
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.refl (hs : Gtz.Tm 0 s) (p : Eq' s s ∈ Γ) : Dv Γ :=
  Dv.ax (s := s) (t := cst 0) (u := cst 0) (v := cst 0) 1 (by simp [Ix]) hs tm_zero tm_zero tm_zero fun X m => by simp [axl] at m; exact m ▸ p
/-- s = t, s = u ⊢ t = u. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.eucl (hs : Gtz.Tm 0 s) (ht : Gtz.Tm 0 t) (hu : Gtz.Tm 0 u) (h : Dv (insert (Eq' s t) Γ)) (k : Dv (insert (Eq' s u) Γ)) : Dv (insert (Eq' t u) Γ) := by
  refine Dv.cut (C := Eq' s t) (h.mono (by stt)) ?_ (by simp [hs, ht])
  refine Dv.cut (C := Eq' s u) (k.mono (by stt)) ?_ (by simp [hs, hu])
  rw [ng_Eq, ng_Eq]
  exact Dv.ax (s := s) (t := t) (u := u) (v := cst 0) 2 (by simp [Ix]) hs ht hu tm_zero fun X m => by simp [axl] at m ⊢; tauto
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.symm (hs : Gtz.Tm 0 s) (ht : Gtz.Tm 0 t) (h : Dv (insert (Eq' s t) Γ)) : Dv (insert (Eq' t s) Γ) := .eucl hs ht hs h (.refl hs (.inl rfl))
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.trans (hs : Gtz.Tm 0 s) (ht : Gtz.Tm 0 t) (hu : Gtz.Tm 0 u) (h : Dv (insert (Eq' s t) Γ)) (k : Dv (insert (Eq' t u) Γ)) : Dv (insert (Eq' s u) Γ) := .eucl ht hs hu (h.symm hs ht) k
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.sc (hs : Gtz.Tm 0 s) (ht : Gtz.Tm 0 t) (h : Dv (insert (Eq' s t) Γ)) : Dv (insert (Eq' (Sc s) (Sc t)) Γ) := by
  refine Dv.cut (C := Eq' s t) (h.mono (by stt)) ?_ (by simp [hs, ht])
  rw [ng_Eq]
  exact Dv.ax (s := s) (t := t) (u := cst 0) (v := cst 0) 3 (by simp [Ix]) hs ht tm_zero tm_zero fun X m => by simp [axl] at m ⊢; tauto
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.ad (hs : Gtz.Tm 0 s) (ht : Gtz.Tm 0 t) (hs' : Gtz.Tm 0 s') (ht' : Gtz.Tm 0 t') (h : Dv (insert (Eq' s t) Γ)) (k : Dv (insert (Eq' s' t') Γ)) : Dv (insert (Eq' (Ad s s') (Ad t t')) Γ) := by
  refine Dv.cut (C := Eq' s t) (h.mono (by stt)) ?_ (by simp [hs, ht])
  refine Dv.cut (C := Eq' s' t') (k.mono (by stt)) ?_ (by simp [hs', ht'])
  rw [ng_Eq, ng_Eq]
  exact Dv.ax (s := s) (t := t) (u := s') (v := t') 4 (by simp [Ix]) hs ht hs' ht' fun X m => by simp [axl] at m ⊢; tauto
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.mu (hs : Gtz.Tm 0 s) (ht : Gtz.Tm 0 t) (hs' : Gtz.Tm 0 s') (ht' : Gtz.Tm 0 t') (h : Dv (insert (Eq' s t) Γ)) (k : Dv (insert (Eq' s' t') Γ)) : Dv (insert (Eq' (Mu s s') (Mu t t')) Γ) := by
  refine Dv.cut (C := Eq' s t) (h.mono (by stt)) ?_ (by simp [hs, ht])
  refine Dv.cut (C := Eq' s' t') (k.mono (by stt)) ?_ (by simp [hs', ht'])
  rw [ng_Eq, ng_Eq]
  exact Dv.ax (s := s) (t := t) (u := s') (v := t') 5 (by simp [Ix]) hs ht hs' ht' fun X m => by simp [axl] at m ⊢; tauto
/-- An equation from its negation in the set. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.hyp (hs : Gtz.Tm 0 s) (ht : Gtz.Tm 0 t) (p : Ne' s t ∈ Γ) : Dv (insert (Eq' s t) Γ) :=
  Dv.ax (s := s) (t := t) (u := cst 0) (v := cst 0) 0 (by simp [Ix]) hs ht tm_zero tm_zero fun X m => by
    simp [axl] at m; rcases m with rfl | rfl; exacts [.inl rfl, .inr p]

section
variable {n k : ℕ} {c c' : Fin n → 𝔐.N}
theorem fo_gd (h : ∀ i, Cd (c i)) (φ : Fml Syn.Tm n k) : Fo (gc c φ) := Hil.fo_fm (fm_gc h φ)
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.cT_congr (h : ∀ i, Cd (c i)) (h' : ∀ i, Cd (c' i)) (e : ∀ i, Dv (insert (Eq' (c i) (c' i)) Γ)) (t : Syn.Tm n) : Dv (insert (Eq' (cT c t) (cT c' t)) Γ) := by
  have T := fun t => (cd_cT h t).tm0
  have T' := fun t => (cd_cT h' t).tm0
  induction t with
  | var i => exact e i
  | zero => exact .refl (T .zero) (.inl rfl)
  | one => exact .refl (T .one) (.inl rfl)
  | add s t a b => exact .ad (T s) (T' s) (T t) (T' t) a b
  | mul s t a b => exact .mu (T s) (T' s) (T t) (T' t) a b

/-- s < t: a closed term in place of z. -/
theorem ins_lt (hs : Cd s) (ht : Cd t) : Gtz.ins x 0 (Eq' (Ad s (Sc (bv 0))) t) = Eq' (Ad s (Sc x)) t ∧ Gtz.ins x 0 (Ne' (Ad s (Sc (bv 0))) t) = Ne' (Ad s (Sc x)) t := by
  simp only [ins_Eq, ins_Ne, ins_Ad, ins_Sc, hs.ins, ht.ins, ins_bv_same, and_self]
theorem fm_lt (hs : Cd s) (ht : Cd t) : Fm 0 (Ex' (Eq' (Ad s (Sc (bv 0))) t)) ∧ Fm 0 (Al (Ne' (Ad s (Sc (bv 0))) t)) := by
  have a := hs.tm 1; have b := ht.tm 1
  rw [show (L 1 : 𝔐.N) = 1 by simp [L]] at a b
  have z : (0 : 𝔐.N) < 1 := by have := lt_succ_self (0 : 𝔐.N); rwa [zero_add] at this
  simp [a, b, z]
/-- From the premise with a new variable, for ∀. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.alln {F : 𝔐.N} (b : Bd Γ) (f : Fm 0 (Al F)) (h : ∀ a, Dv (insert (Gtz.ins (fv a) 0 F) Γ)) : Dv (insert (Al F) Γ) := by
  obtain ⟨a, n⟩ := (b.ins F).new
  exact (h a).all f (n F (.inl rfl)) fun X m => n X (.inr m)

/-- **Equal terms may be replaced.** -/
theorem leib (φ : Fml Syn.Tm n k) : ∀ {c c' : Fin n → 𝔐.N} {Γ : Set 𝔐.N}, (∀ i, Cd (c i)) → (∀ i, Cd (c' i)) → Bd Γ → (∀ i, Dv (insert (Eq' (c i) (c' i)) Γ)) →
    Dv (insert (ng (gc c φ)) (insert (gc c' φ) Γ)) := by
  induction φ with
  | eq s t =>
    intro c c' Γ h h' b e
    have T := fun t => (cd_cT h t).tm0
    have T' := fun t => (cd_cT h' t).tm0
    rw [gc_eq, gc_eq, ng_Eq]
    have m : Γ ⊆ insert (Ne' (cT c s) (cT c t)) Γ := Set.subset_insert _ _
    have a := (Dv.cT_congr h h' e s).mono (Set.insert_subset_insert m)
    have b := (Dv.cT_congr h h' e t).mono (Set.insert_subset_insert m)
    exact ((a.symm (T s) (T' s)).trans (T' s) (T s) (T' t) ((Dv.hyp (T s) (T t) (.inl rfl)).trans (T s) (T t) (T' t) b)).mono (by stt)
  | lt s t =>
    intro c c' Γ h h' b e
    have K := fun t => cd_cT h t
    have K' := fun t => cd_cT h' t
    rw [gc_lt, gc_lt, ng_Ex, ng_Eq]
    refine Dv.alln (b.ins _) (fm_lt (K s) (K t)).2 fun a => ?_
    rw [(ins_lt (K s) (K t)).2]
    refine (Dv.exi (t := fv a) (A := Eq' (Ad (cT c' s) (Sc (bv 0))) (cT c' t)) (Γ := insert (Ne' (Ad (cT c s) (Sc (fv a))) (cT c t)) Γ) ?_ (fm_lt (K' s) (K' t)).1 tm_fv).mono (by stt)
    rw [(ins_lt (K' s) (K' t)).1]
    have m : Γ ⊆ insert (Ne' (Ad (cT c s) (Sc (fv a))) (cT c t)) Γ := Set.subset_insert _ _
    have p := (Dv.cT_congr h h' e s).mono (Set.insert_subset_insert m)
    have q := (Dv.cT_congr h h' e t).mono (Set.insert_subset_insert m)
    have z : Gtz.Tm 0 (Sc (fv a)) := by simp
    have l : Gtz.Tm 0 (Ad (cT c s) (Sc (fv a))) := by simp [(K s).tm0]
    have l' : Gtz.Tm 0 (Ad (cT c' s) (Sc (fv a))) := by simp [(K' s).tm0]
    exact ((Dv.ad (K s).tm0 (K' s).tm0 z z p (.refl z (.inl rfl))).symm l l').trans l' l (K' t).tm0 ((Dv.hyp l (K t).tm0 (.inl rfl)).trans l (K t).tm0 (K' t).tm0 q)
  | mem t X =>
    intro c c' Γ h h' b e
    exact Dv.refl (s := cst 0) tm_zero (.inl (by simp [gc, cF]))
  | not φ a =>
    intro c c' Γ h h' b e
    rw [gc_not, gc_not, nn_gc]
    exact (a h' h b fun i => (e i).symm (h i).tm0 (h' i).tm0).mono (by stt)
  | and φ ψ p q =>
    intro c c' Γ h h' b e
    have F := fo_gd h (φ ⋏ ψ)
    have F' := fo_gd h' (φ ⋏ ψ)
    have g := F.g
    rw [gc_and, ng_An] at g ⊢
    rw [gc_and]
    refine (Dv.and (Γ := insert (Or' (ng (gc c φ)) (ng (gc c ψ))) Γ) ?_ ?_ F'.f).mono (by stt)
    · exact (Dv.orl (Γ := insert (gc c' φ) Γ) (p h h' b e) g).mono (by stt)
    · exact (Dv.orr (Γ := insert (gc c' ψ) Γ) (q h h' b e) g).mono (by stt)
  | all φ p =>
    intro c c' Γ h h' b e
    have g := (fo_gd h φ.all).g
    have f' := (fo_gd h' φ.all).f
    rw [gc_all, ng_Al] at g ⊢
    rw [gc_all] at f' ⊢
    refine (Dv.alln (F := go c' φ) (b.ins (Ex' (ng (go c φ)))) f' fun a => ?_).mono (by stt)
    rw [(ins_go h' φ _).1]
    refine (Dv.exi (t := fv a) (A := ng (go c φ)) (Γ := insert (gc (Fin.cons (fv a) c') φ) Γ) ?_ g tm_fv).mono (by stt)
    rw [(ins_go h φ _).2]
    exact p (cd_cons h (cd_fv a)) (cd_cons h' (cd_fv a)) b fun i => Fin.cases (.refl tm_fv (.inl rfl)) e i
  | allS φ p => intro c c' Γ h h' b e; exact p h h' b e

/-! ### The rules -/

/-- The negations of the assumptions. -/
def Ng (c : Fin n → 𝔐.N) (l : List (Fml Syn.Tm n k)) : Set 𝔐.N := {X | ∃ ψ ∈ l, X = ng (gc c ψ)}
theorem ng_cons (φ : Fml Syn.Tm n k) (l : List (Fml Syn.Tm n k)) : Ng c (φ :: l) = insert (ng (gc c φ)) (Ng c l) := by
  ext X; simp [Ng]
theorem bd_Ng : ∀ l : List (Fml Syn.Tm n k), Bd (Ng c l)
  | [] => ⟨0, fun X ⟨_, m, _⟩ => by simp at m⟩
  | φ :: l => by rw [ng_cons]; exact (bd_Ng l).ins _
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.andl (h : Dv (insert (An A B) Γ)) (a : Fo A) (b : Fo B) : Dv (insert A Γ) := by
  refine Dv.cut (C := An A B) (h.mono (by stt)) ?_ (by simp [a.f, b.f])
  rw [ng_An]; exact Dv.orl (Dv.idm a (by simp) (by simp)) (by simp [a.g, b.g])
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.andr (h : Dv (insert (An A B) Γ)) (a : Fo A) (b : Fo B) : Dv (insert B Γ) := by
  refine Dv.cut (C := An A B) (h.mono (by stt)) ?_ (by simp [a.f, b.f])
  rw [ng_An]; exact Dv.orr (Dv.idm b (by simp) (by simp)) (by simp [a.g, b.g])
/-- ∀E. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.inst (hc : ∀ i, Cd (c i)) (φ : Fml Syn.Tm (n+1) k) (hx : Cd x) (h : Dv (insert (gc c φ.all) Γ)) : Dv (insert (gc (Fin.cons x c) φ) Γ) := by
  have F := fo_gd hc φ.all
  refine Dv.cut (C := gc c φ.all) (h.mono (by stt)) ?_ F.f
  have g := F.g
  rw [gc_all, ng_Al] at g ⊢
  refine Dv.exi (t := x) ?_ g hx.tm0
  rw [(ins_go hc φ _).2]
  exact Dv.idm (fo_gd (cd_cons hc hx) φ) (by simp) (by simp)
/-- ∀I. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.gen (hc : ∀ i, Cd (c i)) (b : Bd Γ) (φ : Fml Syn.Tm (n+1) k) (h : ∀ x, Cd x → Dv (insert (gc (Fin.cons x c) φ) Γ)) : Dv (insert (gc c φ.all) Γ) := by
  have f := (fo_gd hc φ.all).f
  rw [gc_all] at f ⊢
  exact Dv.alln b f fun a => by rw [(ins_go hc φ _).1]; exact h _ (cd_fv a)

/-- **Each rule of the calculus, on codes.** -/
theorem dv_of_drv {l : List (Fml Syn.Tm n k)} {φ : Fml Syn.Tm n k} (d : Drv l φ) : ∀ {c : Fin n → 𝔐.N}, (∀ i, Cd (c i)) → Dv (insert (gc c φ) (Ng c l)) := by
  induction d with
  | @ax _ _ _ φ m => intro c h; exact Dv.idm (fo_gd h φ) (.inl rfl) (.inr ⟨φ, m, rfl⟩)
  | @andI _ _ _ φ ψ _ _ a b => intro c h; exact Dv.and (a h) (b h) (fo_gd h (φ ⋏ ψ)).f
  | andL _ a => intro c h; exact (a h).andl (fo_gd h _) (fo_gd h _)
  | andR _ a => intro c h; exact (a h).andr (fo_gd h _) (fo_gd h _)
  | @notI _ _ Γ φ ψ _ _ a b =>
    intro c h
    have a := a h; have b := b h
    rw [ng_cons] at a b; rw [gc_not] at b ⊢
    exact Dv.cut a b (fo_gd h ψ).f
  | @raa _ _ Γ φ ψ _ _ a b =>
    intro c h
    have a := a h; have b := b h
    rw [ng_cons, show gc c (∼φ) = ng (gc c φ) from rfl, nn_gc] at a b; rw [gc_not] at b
    exact Dv.cut a b (fo_gd h ψ).f
  | @allI _ _ Γ φ _ a =>
    intro c h
    refine Dv.gen h (bd_Ng _) φ fun x hx => (a (cd_cons h hx)).mono (Set.insert_subset_insert ?_)
    rintro X ⟨ψ, m, rfl⟩
    obtain ⟨χ, m', rfl⟩ := List.mem_map.mp m
    exact ⟨χ, m', by rw [gc_upN]⟩
  | allE t _ a => intro c h; rw [gc_at]; exact (a h).inst h _ (cd_cT h t)
  | @allSI _ _ Γ φ _ a =>
    intro c h
    refine (a h).mono (Set.insert_subset_insert ?_)
    rintro X ⟨ψ, m, rfl⟩
    obtain ⟨χ, m', rfl⟩ := List.mem_map.mp m
    exact ⟨χ, m', by rw [gc_upS]⟩
  | allSE X _ a => intro c h; rw [gc_atS]; exact a h
  | eqI t => intro c h; exact Dv.refl (cd_cT h t).tm0 (.inl rfl)
  | @eqE _ _ Γ s t φ _ _ a b =>
    intro c h
    have a := a h; have b := b h
    rw [gc_eq] at a; rw [gc_at] at b ⊢
    have hs := cd_cons h (cd_cT h s)
    refine Dv.cut (C := gc (Fin.cons (cT c s) c) φ) (b.mono (by stt)) ?_ (fo_gd hs φ).f
    exact leib φ hs (cd_cons h (cd_cT h t)) (bd_Ng _) fun i => Fin.cases a (fun i => .refl (h i).tm0 (.inl rfl)) i
end

/-! ### The axioms of `PAx` -/

theorem gc_imp {n k : ℕ} {c : Fin n → 𝔐.N} (φ ψ : Fml Syn.Tm n k) : gc c (φ ⟹ ψ) = Or' (ng (gc c φ)) (gc c ψ) := by
  rw [Fml.imp, gc_not, gc_and, gc_not, ng_An, nn_gc]
theorem gc_or {n k : ℕ} {c : Fin n → 𝔐.N} (φ ψ : Fml Syn.Tm n k) : gc c (φ ⋎ ψ) = Or' (gc c φ) (gc c ψ) := by
  rw [Fml.or, gc_not, gc_and, gc_not, gc_not, ng_An, nn_gc, nn_gc]
theorem gc_iff {n k : ℕ} {c : Fin n → 𝔐.N} (φ ψ : Fml Syn.Tm n k) : gc c (φ ⟺ ψ) = An (gc c (φ ⟹ ψ)) (gc c (ψ ⟹ φ)) := rfl

/-- One as in the codes. -/
local notation "I1" => (Sc (cst 0) : Model.N 𝔐)
/-- x + 1 = Sx. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.one (hx : Gtz.Tm 0 x) : Dv (insert (Eq' (Ad x I1) (Sc x)) Γ) := by
  have z : Gtz.Tm 0 (cst 0 : 𝔐.N) := tm_zero
  refine Dv.trans (t := Sc (Ad x (cst 0))) (by simp [hx]) (by simp [hx]) (by simp [hx]) ?_ (Dv.sc (by simp [hx]) hx ?_)
  · exact Dv.ax (s := cst 0) (t := x) (u := cst 0) (v := cst 0) 9 (by simp [Ix]) z hx z z fun X m => by simp [axl] at m ⊢; tauto
  · exact Dv.ax (s := cst 0) (t := x) (u := cst 0) (v := cst 0) 8 (by simp [Ix]) z hx z z fun X m => by simp [axl] at m ⊢; tauto
/-- x + Sy = S(x + y). -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.adS (hx : Gtz.Tm 0 x) (hy : Gtz.Tm 0 y) : Dv (insert (Eq' (Ad x (Sc y)) (Sc (Ad x y))) Γ) :=
  Dv.ax (s := cst 0) (t := x) (u := y) (v := cst 0) 9 (by simp [Ix]) tm_zero hx hy tm_zero fun X m => by simp [axl] at m ⊢; tauto
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.ad0 (hx : Gtz.Tm 0 x) : Dv (insert (Eq' (Ad x (cst 0)) x) Γ) :=
  Dv.ax (s := cst 0) (t := x) (u := cst 0) (v := cst 0) 8 (by simp [Ix]) tm_zero hx tm_zero tm_zero fun X m => by simp [axl] at m ⊢; tauto
/-- S is one to one. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.pr (hx : Gtz.Tm 0 x) (hy : Gtz.Tm 0 y) (h : Dv (insert (Eq' (Sc x) (Sc y)) Γ)) : Dv (insert (Eq' x y) Γ) := by
  refine Dv.cut (C := Eq' (Sc x) (Sc y)) (h.mono (by stt)) ?_ (by simp [hx, hy])
  rw [ng_Eq]
  exact Dv.ax (s := x) (t := y) (u := cst 0) (v := cst 0) 7 (by simp [Ix]) hx hy tm_zero tm_zero fun X m => by simp [axl] at m ⊢; tauto
/-- From s = Sx and s = 0 everything follows. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.ne0 (hs : Gtz.Tm 0 s) (hx : Gtz.Tm 0 x) (h : Dv (insert (Eq' s (Sc x)) Γ)) (k : Dv (insert (Eq' s (cst 0)) Γ)) : Dv Γ := by
  have z : Gtz.Tm 0 (cst 0 : 𝔐.N) := tm_zero
  refine Dv.cut (C := Eq' (Sc x) (cst 0)) (Dv.eucl hs (by simp [hx]) z h k) ?_ (by simp [hx])
  rw [ng_Eq]
  exact Dv.ax (s := x) (t := cst 0) (u := cst 0) (v := cst 0) 6 (by simp [Ix]) hx z z z fun X m => by simp [axl] at m ⊢; tauto
/-- A number is 0 or a successor: from the two cases. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.zs (b : Bd Γ) (hx : Gtz.Tm 0 x) (cx : Cd x) (h : Dv (insert (Ne' x (cst 0)) Γ)) (k : ∀ a, Dv (insert (Ne' x (Sc (fv a))) Γ)) : Dv Γ := by
  let F : 𝔐.N := Or' (Eq' (bv 0) (cst 0)) (Ex' (Eq' (bv (L 1)) (Sc (bv (L 0)))))
  have i (t : 𝔐.N) (ct : Cd t) : Gtz.ins t 0 F = Or' (Eq' t (cst 0)) (Ex' (Eq' t (Sc (bv 0)))) := by
    have e : (0 : 𝔐.N) + 1 = L 1 := by simp [L]
    simp only [F, ins_Or, ins_Eq, ins_Ex, ins_Sc, ins_cst, ins_bv_same, e]
    rw [ins_bv_other _ _ _ (by rw [Ne, L_inj]; omega), L_zero]
  have l1 : (0 : 𝔐.N) < 1 := by have := lt_succ_self (0 : 𝔐.N); rwa [zero_add] at this
  have fF : Fm 1 F := by
    have a : (L 1 : 𝔐.N) < 1 + 1 := by rw [show (1 : 𝔐.N) + 1 = L 2 by simp [L, one_add_one_eq_two], L_lt']; omega
    have c : (L 0 : 𝔐.N) < 1 + 1 := by rw [L_zero]; exact l1.trans (lt_succ_self _)
    simp only [F, fm_Or, fm_Eq, fm_Ex, tm_bv, tm_Sc, tm_zero, a, c, l1, and_self]
  have ff (t : 𝔐.N) (ct : Cd t) : Fm 0 (Or' (Eq' t (cst 0)) (Ex' (Eq' t (Sc (bv 0))))) := by
    have a := ct.tm 1
    rw [show (L 1 : 𝔐.N) = 1 by simp [L]] at a
    simp [ct.tm0, a, l1]
  have iS (t u : 𝔐.N) (ct : Cd t) : Gtz.ins u 0 (Eq' t (Sc (bv 0))) = Eq' t (Sc u) ∧ Gtz.ins u 0 (Ne' t (Sc (bv 0))) = Ne' t (Sc u) := by
    simp only [ins_Eq, ins_Ne, ins_Sc, ct.ins, ins_bv_same, and_self]
  have main : Dv (insert (Or' (Eq' x (cst 0)) (Ex' (Eq' x (Sc (bv 0))))) (∅ : Set 𝔐.N)) := by
    rw [← i x cx]
    obtain ⟨a, n⟩ := (bd_empty.ins F).new
    refine Dv.ind (a := a) (t := x) ?_ ?_ fF hx (n F (.inl rfl)) fun X m => m.elim
    · rw [i _ cd_zero]
      exact Dv.orl (Dv.refl tm_zero (.inl rfl)) (ff _ cd_zero)
    · rw [i _ (cd_fv a).succ, i _ (cd_fv a)]
      have f := ff _ (cd_fv a).succ
      refine (Dv.orr (Γ := {ng (Or' (Eq' (fv a) (cst 0)) (Ex' (Eq' (fv a) (Sc (bv 0)))))}) ?_ f).mono (by stt)
      refine Dv.exi (t := fv a) ?_ (fm_Or.mp f).2 tm_fv
      rw [(iS _ _ (cd_fv a).succ).1]
      exact Dv.refl (by simp) (.inl rfl)
  refine Dv.cut (main.mono (by stt)) ?_ (ff x cx)
  have g := (Hil.fo_fm (ff x cx)).g
  rw [ng_Or, ng_Eq, ng_Ex, ng_Eq] at g ⊢
  refine Dv.and h (Dv.alln b (fm_An.mp g).2 fun a => ?_) g
  rw [(iS _ _ cx).2]; exact k a

section
variable {n k : ℕ} {c : Fin n → 𝔐.N}
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.ltI (hs : Cd s) (ht : Cd t) (hx : Gtz.Tm 0 x) (h : Dv (insert (Eq' (Ad s (Sc x)) t) Γ)) : Dv (insert (Ex' (Eq' (Ad s (Sc (bv 0))) t)) Γ) :=
  Dv.exi (by rwa [(ins_lt hs ht).1]) (fm_lt hs ht).1 hx
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gtz.Std.Dv.ltE (b : Bd Γ) (hs : Cd s) (ht : Cd t) (h : ∀ a, Dv (insert (Ne' (Ad s (Sc (fv a))) t) Γ)) : Dv (insert (ng (Ex' (Eq' (Ad s (Sc (bv 0))) t))) Γ) := by
  rw [ng_Ex, ng_Eq]; exact Dv.alln b (fm_lt hs ht).2 fun a => by rw [(ins_lt hs ht).2]; exact h a
/-- The closure of a formula. -/
theorem dv_clN : ∀ {n : ℕ} (φ : Fml Syn.Tm n k), (∀ c : Fin n → 𝔐.N, (∀ i, Cd (c i)) → Dv {gc c φ}) → ∀ c : Fin 0 → 𝔐.N, Dv {gc c φ.clN}
  | 0, φ, h, c => h c fun i => i.elim0
  | n+1, φ, h, c => dv_clN φ.all (fun c hc => (Dv.gen (Γ := ∅) hc bd_empty φ fun x hx => (h _ (cd_cons hc hx)).mono (by stt)).mono (by stt)) c
theorem dv_clN_inst : ∀ {n : ℕ} (φ : Fml Syn.Tm n k), Dv {gc (nil (α := 𝔐.N)) φ.clN} → ∀ c : Fin n → 𝔐.N, (∀ i, Cd (c i)) → Dv {gc c φ}
  | 0, φ, h, c, _ => by rwa [nil_eq c]
  | n+1, φ, h, c, hc => by
    have a := dv_clN_inst φ.all h (Fin.tail c) fun i => hc i.succ
    have := (Dv.inst (Γ := ∅) (fun i => hc (Fin.succ i)) φ (hc 0) (a.mono (by stt))).mono (Δ := {gc (Fin.cons (c 0) (Fin.tail c)) φ}) (by stt)
    rwa [Fin.cons_self_tail] at this
end

/-! The axioms, on codes. -/
theorem cx1 (hx : Cd x) : Dv {ng (Eq' (Ad x I1) (cst 0))} := by
  have z : Gtz.Tm 0 (cst 0 : 𝔐.N) := tm_zero
  have T : Gtz.Tm 0 (Ad x I1) := by simp [hx.tm0]
  rw [ng_Eq]
  exact Dv.ne0 T hx.tm0 (Dv.one hx.tm0) (Dv.hyp T z rfl)
theorem cx2 (hx : Cd x) (hy : Cd y) : Dv {Or' (ng (Eq' (Ad x I1) (Ad y I1))) (Eq' x y)} := by
  have T : Gtz.Tm 0 (Ad x I1) := by simp [hx.tm0]
  have U : Gtz.Tm 0 (Ad y I1) := by simp [hy.tm0]
  have V : Gtz.Tm 0 (Sc x) := by simp [hx.tm0]
  have W : Gtz.Tm 0 (Sc y) := by simp [hy.tm0]
  rw [ng_Eq]
  have q : Dv (insert (Eq' x y) {Ne' (Ad x I1) (Ad y I1)}) := (((Dv.one (Γ := {Ne' (Ad x I1) (Ad y I1)}) hx.tm0).eucl T V U (Dv.hyp T U rfl)).trans V U W (Dv.one hy.tm0)).pr hx.tm0 hy.tm0
  exact (Dv.or (Γ := ∅) (q.mono (by stt)) (by simp only [fm_Or, fm_Ne, fm_Eq, T, U, hx.tm0, hy.tm0, and_self])).mono (by stt)
theorem cx4 (hx : Cd x) (hy : Cd y) : Dv {Eq' (Ad x (Ad y I1)) (Ad (Ad x y) I1)} := by
  have a := hx.tm0; have b := hy.tm0
  have q : Dv (insert (Eq' (Ad x (Ad y I1)) (Ad (Ad x y) I1)) (∅ : Set 𝔐.N)) :=
    ((Dv.ad a a (by simp [b]) (by simp [b]) (Dv.refl a (.inl rfl)) (Dv.one b)).trans (by simp [a, b]) (by simp [a, b]) (by simp [a, b]) (Dv.adS a b)).trans (by simp [a, b]) (by simp [a, b]) (by simp [a, b])
      ((Dv.one (x := Ad x y) (by simp [a, b])).symm (by simp [a, b]) (by simp [a, b]))
  exact q.mono (by stt)
theorem cx5 (hx : Cd x) : Dv {Eq' (Mu x (cst 0)) (cst 0)} :=
  Dv.ax (s := cst 0) (t := x) (u := cst 0) (v := cst 0) 10 (by simp [Ix]) tm_zero hx.tm0 tm_zero tm_zero fun X m => by simp [axl] at m; exact m
theorem cx6 (hx : Cd x) (hy : Cd y) : Dv {Eq' (Mu x (Ad y I1)) (Ad (Mu x y) x)} := by
  have z : Gtz.Tm 0 (cst 0 : 𝔐.N) := tm_zero
  have a := hx.tm0; have b := hy.tm0
  have q : Dv (insert (Eq' (Mu x (Ad y I1)) (Ad (Mu x y) x)) (∅ : Set 𝔐.N)) :=
    (Dv.mu a a (by simp [b]) (by simp [b]) (Dv.refl a (.inl rfl)) (Dv.one b)).trans (by simp [a, b]) (by simp [a, b]) (by simp [a, b])
      (Dv.ax (s := cst 0) (t := x) (u := y) (v := cst 0) 11 (by simp [Ix]) z a b z fun X m => by simp [axl] at m ⊢; tauto)
  exact q.mono (by stt)
theorem cx7 (hx : Cd x) : Dv {ng (Ex' (Eq' (Ad x (Sc (bv 0))) (cst 0)))} := by
  have z : Gtz.Tm 0 (cst 0 : 𝔐.N) := tm_zero
  refine (Dv.ltE (Γ := ∅) bd_empty hx cd_zero fun a => ?_).mono (by stt)
  have T : Gtz.Tm 0 (Ad x (Sc (fv a))) := by simp [hx.tm0]
  exact Dv.ne0 T (x := Ad x (fv a)) (by simp [hx.tm0]) (Dv.adS hx.tm0 tm_fv) (Dv.hyp T z (.inl rfl))
theorem cx8 (hx : Cd x) (hy : Cd y) (f : Fm 0 (An (Or' (ng (Ex' (Eq' (Ad x (Sc (bv 0))) (Ad y I1)))) (Or' (Ex' (Eq' (Ad x (Sc (bv 0))) y)) (Eq' x y)))
    (Or' (ng (Or' (Ex' (Eq' (Ad x (Sc (bv 0))) y)) (Eq' x y))) (Ex' (Eq' (Ad x (Sc (bv 0))) (Ad y I1)))))) :
    Dv {An (Or' (ng (Ex' (Eq' (Ad x (Sc (bv 0))) (Ad y I1)))) (Or' (Ex' (Eq' (Ad x (Sc (bv 0))) y)) (Eq' x y)))
    (Or' (ng (Or' (Ex' (Eq' (Ad x (Sc (bv 0))) y)) (Eq' x y))) (Ex' (Eq' (Ad x (Sc (bv 0))) (Ad y I1))))} := by
  have z : Gtz.Tm 0 (cst 0 : 𝔐.N) := tm_zero
  have c1 : Cd I1 := cd_zero.succ
  have a := hx.tm0; have b := hy.tm0
  have cy : Cd (Ad y I1) := ⟨fun j => tm_Ad.mpr ⟨hy.tm j, c1.tm j⟩, fun s k => by rw [ins_Ad, hy.ins, c1.ins]⟩
  have Y := cy.tm0
  obtain ⟨f1, f2⟩ := fm_An.mp f
  refine (Dv.and (Γ := ∅) (Dv.or ?_ f1) (Dv.or ?_ f2) f).mono (by stt)
  · -- from x < y + 1
    refine Dv.ltE ((bd_empty.ins _)) hx cy fun d => ?_
    have T : Gtz.Tm 0 (Ad x (Sc (fv d))) := by simp [a]
    have U : Gtz.Tm 0 (Ad x (fv d)) := by simp [a]
    -- x + d = y
    have e : ∀ Δ : Set 𝔐.N, Ne' (Ad x (Sc (fv d))) (Ad y I1) ∈ Δ → Dv (insert (Eq' (Ad x (fv d)) y) Δ) := fun Δ m =>
      (((Dv.adS a tm_fv).eucl T (by simp [U]) Y (Dv.hyp T Y m)).trans (by simp [U]) Y (by simp [b]) (Dv.one b)).pr U b
    refine Dv.zs ((bd_empty.ins _).ins _) tm_fv (cd_fv d) ?_ fun d' => ?_
    · -- d = 0
      have q := (Dv.ad (Γ := {Ne' (fv d) (cst 0), Ne' (Ad x (Sc (fv d))) (Ad y I1)}) a a tm_fv z (Dv.refl a (.inl rfl)) (Dv.hyp tm_fv z (.inl rfl))).trans U (by simp [a]) a (Dv.ad0 a)
      exact (Dv.orr (q.eucl U a b (e _ (by simp))) (fm_Or.mp f1).2).mono (by stt)
    · have q := Dv.ad (Γ := {Ne' (fv d) (Sc (fv d')), Ne' (Ad x (Sc (fv d))) (Ad y I1)}) a a tm_fv (by simp) (Dv.refl a (.inl rfl)) (Dv.hyp tm_fv (t := Sc (fv d')) (by simp) (.inl rfl))
      exact (Dv.orl (Dv.ltI (x := fv d') hx hy tm_fv (q.eucl U (by simp [a]) b (e _ (by simp)))) (fm_Or.mp f1).2).mono (by stt)
  · rw [ng_Or] at f2 ⊢
    refine Dv.and ?_ ?_ (fm_Or.mp f2).1
    · refine Dv.ltE (bd_empty.ins _) hx hy fun d => ?_
      have T : Gtz.Tm 0 (Ad x (Sc (fv d))) := by simp [a]
      have q := (Dv.adS (Γ := {Ne' (Ad x (Sc (fv d))) y}) (y := Sc (fv d)) a (by simp)).trans (by simp [a]) (by simp [a]) (by simp [b]) (Dv.sc T b (Dv.hyp T b rfl))
      exact (Dv.ltI (x := Sc (fv d)) hx cy (by simp) (q.trans (by simp [a]) (by simp [b]) Y ((Dv.one b).symm Y (by simp [b])))).mono (by stt)
    · rw [ng_Eq]
      have q := (Dv.one (Γ := {Ne' x y}) a).trans (by simp [a]) (by simp [a]) (by simp [b]) (Dv.sc a b (Dv.hyp a b rfl))
      exact (Dv.ltI (x := cst 0) hx cy z (q.trans (by simp [a]) (by simp [b]) Y ((Dv.one b).symm Y (by simp [b])))).mono (by stt)
section
variable {n k : ℕ} {c : Fin n → 𝔐.N}
/-- The axiom of induction, on codes. -/
theorem cxi (hc : ∀ i, Cd (c i)) (φ : Fml Syn.Tm (n+1) k) : Dv {gc c (φ.at .zero ⋏ (φ ⟹ φ.next).all ⟹ φ.all)} := by
  have c1 : Cd I1 := cd_zero.succ
  have F := (fo_gd hc (φ.at .zero ⋏ (φ ⟹ φ.next).all ⟹ φ.all)).f
  have G := (fo_gd hc (φ ⟹ φ.next).all).g
  have H := (fo_gd hc φ.all).f
  rw [gc_imp, gc_and, ng_An, gc_at] at F ⊢
  change Fm 0 (Or' (Or' (ng (gc (Fin.cons (cst 0) c) φ)) _) _) at F
  change Dv {Or' (Or' (ng (gc (Fin.cons (cst 0) c) φ)) _) _}
  refine (Dv.or (Γ := ∅) (Dv.or ?_ (fm_Or.mp F).1) F).mono (by stt)
  rw [gc_all, ng_Al] at G ⊢
  rw [gc_all] at H ⊢
  have b : Bd ({ng (gc (Fin.cons (cst 0) c) φ), Ex' (ng (go c (φ ⟹ φ.next)))} : Set 𝔐.N) := by
    have := (bd_empty (𝔐 := 𝔐)).ins (Ex' (ng (go c (φ ⟹ φ.next)))) |>.ins (ng (gc (Fin.cons (cst 0) c) φ))
    simpa using this
  obtain ⟨a, na⟩ := (b.ins (go c φ)).new
  have o1 := na _ (.inl rfl)
  have o2 := fun X m => na X (.inr m)
  refine (Dv.all (a := a) ?_ H o1 o2).mono (by stt)
  refine Dv.ind (a := a) (t := fv a) ?_ ?_ (fm_go hc φ).1 tm_fv o1 o2
  · rw [(ins_go hc φ _).1]; exact Dv.idm (fo_gd (cd_cons hc cd_zero) φ) (by simp) (by simp)
  · rw [(ins_go hc φ _).1, (ins_go hc φ _).1]
    have ha := cd_cons hc (cd_fv a)
    have hS := cd_cons hc (cd_fv a).succ
    have c1a : Cd (Ad (fv a) I1) := ⟨fun j => tm_Ad.mpr ⟨tm_fv, c1.tm j⟩, fun s k => by rw [ins_Ad, ins_fv, c1.ins]⟩
    have hA := cd_cons hc c1a
    refine (Dv.exi (t := fv a) (A := ng (go c (φ ⟹ φ.next))) (Γ := {ng (gc (Fin.cons (fv a) c) φ), gc (Fin.cons (Sc (fv a)) c) φ}) ?_ G tm_fv).mono (by stt)
    rw [(ins_go hc _ _).2]
    have g := (fo_gd ha (φ ⟹ φ.next)).g
    rw [gc_imp, ng_Or, nn_gc, gc_next] at g ⊢
    refine Dv.and (Dv.idm (fo_gd ha φ) (by simp) (by simp)) ?_ g
    refine (leib (Γ := {ng (gc (Fin.cons (fv a) c) φ)}) φ hA hS ?_ fun i => Fin.cases (Dv.one tm_fv) (fun i => Dv.refl (hc i).tm0 (.inl rfl)) i).mono (by stt)
    have := (bd_empty (𝔐 := 𝔐)).ins (ng (gc (Fin.cons (fv a) c) φ)); simpa using this
end

/-- **Each axiom of `PAx` has a derivation on codes.** -/
theorem dv_ax {χ : Sentence} (h : χ ∈ PAx) (c : Fin 0 → 𝔐.N) : Dv {gc c χ} := by
  have h0 : ∀ i, Cd (c i) := fun i => i.elim0
  have ge {φ : Fml Syn.Tm 1 0} (h : ∀ x, Cd x → Dv {gc (Fin.cons x c) φ}) : Dv {gc c φ.all} := (Dv.gen (Γ := ∅) h0 bd_empty φ fun x hx => (h x hx).mono (by stt)).mono (by stt)
  have ge2 {φ : Fml Syn.Tm 2 0} (h : ∀ x y, Cd x → Cd y → Dv {gc (Fin.cons y (Fin.cons x c)) φ}) : Dv {gc c φ.all.all} :=
    ge fun x hx => (Dv.gen (Γ := ∅) (cd_cons h0 hx) bd_empty φ fun y hy => (h x y hx hy).mono (by stt)).mono (by stt)
  rcases h with h | ⟨m, φ, -, rfl⟩
  · simp only [basic, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ge fun x hx => cx1 hx
    · exact ge2 fun x y hx hy => by rw [gc_imp]; exact cx2 hx hy
    · exact ge fun x hx => (Dv.ad0 (Γ := ∅) hx.tm0).mono (by stt)
    · exact ge2 fun x y hx hy => cx4 hx hy
    · exact ge fun x hx => cx5 hx
    · exact ge2 fun x y hx hy => cx6 hx hy
    · exact ge fun x hx => by rw [gc_not, gc_lt]; exact cx7 hx
    · refine ge2 fun x y hx hy => ?_
      have f := (fo_gd (cd_cons (cd_cons h0 hx) hy) ((v1 ≺ .add v0 .one : Fml Syn.Tm 2 0) ⟺ v1 ≺ v0 ⋎ v1 ≐ v0)).f
      rw [gc_iff, gc_imp, gc_imp, gc_or, gc_lt, gc_lt] at f ⊢
      exact cx8 hx hy f
  · exact dv_clN _ (fun c hc => cxi hc φ) c

/-! ### The theorems -/

/-- **D1: what `PAx` derives, PAT derives on codes**, in every model of RCA₀. -/
theorem dv_of_prv {φ : Sentence} (p : Prv PAx φ) : Dv {(cS φ : 𝔐.N)} := by
  obtain ⟨l, m, d⟩ := p
  have key : ∀ (l : List Sentence) (Γ : Set 𝔐.N), (∀ ψ ∈ l, ψ ∈ PAx) → Dv (Γ ∪ Ng nil l) → Dv Γ := by
    intro l
    induction l with
    | nil => intro Γ _ h; exact h.mono (by rintro X (h | ⟨_, h, _⟩); exacts [h, by simp at h])
    | cons ψ l ih =>
      intro Γ m h
      refine Dv.cut (C := gc nil ψ) ((dv_ax (m ψ (by simp)) nil).mono (by rintro X rfl; exact .inl rfl)) ?_ (fm_gc (fun i => i.elim0) ψ)
      refine ih _ (fun ψ h => m ψ (by simp [h])) (h.mono ?_)
      rw [ng_cons]; rintro X (h | rfl | h); exacts [.inl (.inr h), .inl (.inl rfl), .inr h]
  exact key l _ m ((dv_of_drv d fun i => i.elim0).mono (by rintro X (rfl | h); exacts [.inl rfl, .inr h]))
end LogicUnity.CrossRepo.WeakBase.Unprov
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.dv_of_prv
